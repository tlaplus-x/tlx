#!/usr/bin/env python3
"""The in-instance half of the Tencent Cloud dead-man's switch
(scripts/cloud/cloud_tencent.py): runs ON the spot instance, never locally.

usage: cloud_tencent_selfterm.py check|terminate ROLE

The instance is launched with the CAM role ROLE (RunInstances CamRoleName);
the metadata service hands out temporary credentials of that role. The user
data installs this file and a systemd timer that runs `terminate` after
--max-minutes: TerminateInstances on the instance itself, signed (TC3-HMAC-
SHA256) with those credentials, retried until it is accepted. No long-lived
secret is ever on the instance. `check` (run over ssh right after boot)
proves that the credentials can be fetched and that a request signed with
them is authenticated: TerminateInstances of a nonexistent instance id must
come back with InvalidInstanceId.NotFound (or a permission refusal, when the
role's tag condition is evaluated first); exit status 1 otherwise (e.g.
AuthFailure.SignatureFailure, no role credentials).

Standard library only (the image's python3); no secret is printed.
"""
import datetime, hashlib, hmac, json, os, sys, time, urllib.error, urllib.parse, urllib.request

METADATA = "http://metadata.tencentyun.com/latest/meta-data/"
SERVICE, VERSION = "cvm", "2017-03-12"
HOSTS = ["cvm.tencentcloudapi.com", "cvm.internal.tencentcloudapi.com"]
# The `check` request and the answers that prove valid credentials and signature.
CHECK_ID = "ins-00000000"
CHECK_OK = ("InvalidInstanceId", "AuthFailure.UnauthorizedOperation", "UnauthorizedOperation")


def metadata(path):
    with urllib.request.urlopen(METADATA + path, timeout=5) as r:
        return r.read().decode().strip()


def credentials(role):
    c = json.loads(metadata("cam/security-credentials/" + role))
    if c.get("Code") != "Success":
        raise RuntimeError(f"metadata credentials of role {role}: Code {c.get('Code')}")
    return c["TmpSecretId"], c["TmpSecretKey"], c["Token"]


def _hmac(key, msg):
    return hmac.new(key, msg.encode(), hashlib.sha256).digest()


def sign(secret_id, secret_key, host, action, region, payload, timestamp, token=""):
    """The headers of a TC3-HMAC-SHA256 signed API 3.0 POST request (JSON body `payload`)."""
    date = datetime.datetime.fromtimestamp(timestamp, datetime.timezone.utc).strftime("%Y-%m-%d")
    ct = "application/json; charset=utf-8"
    canonical = ("POST\n/\n\n" f"content-type:{ct}\nhost:{host}\n\n" "content-type;host\n"
                 + hashlib.sha256(payload.encode()).hexdigest())
    scope = f"{date}/{SERVICE}/tc3_request"
    to_sign = f"TC3-HMAC-SHA256\n{timestamp}\n{scope}\n" + hashlib.sha256(canonical.encode()).hexdigest()
    key = _hmac(_hmac(_hmac(("TC3" + secret_key).encode(), date), SERVICE), "tc3_request")
    signature = hmac.new(key, to_sign.encode(), hashlib.sha256).hexdigest()
    h = {"Authorization": f"TC3-HMAC-SHA256 Credential={secret_id}/{scope}, SignedHeaders=content-type;host, Signature={signature}",
         "Content-Type": ct, "Host": host, "X-TC-Action": action, "X-TC-Timestamp": str(timestamp),
         "X-TC-Version": VERSION, "X-TC-Region": region}
    if token:
        h["X-TC-Token"] = token
    return h


def call(cred, action, region, body):
    """The API's Response object (with an Error member on refusal); tries
    the public endpoint, then the internal one."""
    payload = json.dumps(body, separators=(",", ":"))
    last = None
    for host in HOSTS:
        req = urllib.request.Request(f"https://{host}/", data=payload.encode(), method="POST",
                                     headers=sign(cred[0], cred[1], host, action, region, payload, int(time.time()), cred[2]))
        try:
            with urllib.request.urlopen(req, timeout=15) as r:
                return json.loads(r.read().decode())["Response"]
        except (urllib.error.URLError, OSError, ValueError, KeyError) as e:
            last = e
    raise RuntimeError(f"no API endpoint answered: {last}")



# Local launcher helpers for the Tencent dead-man's switch (never run on the
# instance; cloud.config is imported lazily so remote `main` stays stdlib-only).
SELFTERM_FILE = os.path.join(os.path.dirname(os.path.abspath(__file__)), "cloud_tencent_selfterm.py")
SELFTERM_PATH = "/usr/local/sbin/tlx-selfterm"
SELFTERM_UNIT = "tlx-selfterm"
SHUTDOWN_GRACE = 5    # minutes from self-termination to the fallback shutdown
DEADLINE_TAG = "tlx-deadline"
DEADLINE_SLACK = 5    # minutes after the fallback shutdown before reap


def user_data(max_minutes, role, ssh_ports):
    from cloud.config import deadman_user_data
    shutdown = max_minutes + SHUTDOWN_GRACE if role else max_minutes
    s = deadman_user_data(shutdown, extra_ssh_ports=[q for q in ssh_ports if q != 22])
    if role:
        with open(SELFTERM_FILE) as f:
            script = f.read()
        marker = "TLX" + "_SELFTERM_" + "EOF"
        s += ("# self-termination with the instance role's credentials (scripts/cloud/cloud_tencent_selfterm.py)\n"
              f"cat > {SELFTERM_PATH} <<'{marker}'\n{script}{marker}\n"
              f"chmod 700 {SELFTERM_PATH}\n"
              f"systemd-run --unit={SELFTERM_UNIT} --on-active={max_minutes}min /usr/bin/python3 {SELFTERM_PATH} terminate {role}\n")
    return s


def deadline(now, max_minutes, role):
    """The tlx-deadline tag value (yyyymmddTHHMMZ, UTC)."""
    minutes = max_minutes + (SHUTDOWN_GRACE if role else 0) + DEADLINE_SLACK + 1
    return (now.astimezone(datetime.timezone.utc) + datetime.timedelta(minutes=minutes)).strftime("%Y%m%dT%H%MZ")


def expired(inst, now):
    """Whether a tagged instance is stopped or past its tlx-deadline."""
    state = inst.get("InstanceState")
    if state in ("TERMINATING", "SHUTDOWN", "LAUNCH_FAILED"):
        return False
    if state in ("STOPPED", "STOPPING"):
        return True
    tags = {t.get("Key"): t.get("Value") for t in inst.get("Tags") or []}
    try:
        d = datetime.datetime.strptime(tags.get(DEADLINE_TAG, ""), "%Y%m%dT%H%MZ").replace(tzinfo=datetime.timezone.utc)
    except ValueError:
        return False
    return now > d


def role_from_info(role, info):
    if "cvm.qcloud.com" in urllib.parse.unquote((info or {}).get("PolicyDocument") or ""):
        return role, f"CAM role {role}: self-termination from the instance"
    return "", f"CAM role {role} exists but cvm.qcloud.com may not assume it"


def role_lookup_failure(role, code):
    return "", (f"no CAM role {role}" if "RoleNotExist" in code else f"cannot read CAM role {role} ({code})")


def resolve_role(role, get_role, on_risk, error_type):
    """Resolve the role; only `error_type` falls back to the shutdown, so
    transport timeouts and malformed JSON still stop the launch."""
    try:
        info = get_role(role) or {}
    except error_type as e:
        if getattr(e, "kind", None) == "risk":
            raise on_risk(e) from e
        return role_lookup_failure(role, e.code)
    return role_from_info(role, info)


def deadman_warning(role_note):
    return (f"{role_note}; the dead-man's switch is only a shutdown from the user data, and a stopped spot "
            "instance is billed until it is terminated (the next run or --cleanup terminates it; "
            "see docs/cloud-verification.md for the role); this is a warning, not a stop condition: the run continues and "
            "terminates its instance at the end")


def deadman_script(role):
    """Remote shell proving the dead-man's switch is armed (exit non-zero if not)."""
    s = ("cloud-init status --wait >/dev/null 2>&1 || true\n"
         "sudo test -e /run/systemd/shutdown/scheduled || { echo 'no shutdown scheduled'; exit 1; }\n")
    if role:
        s += (f"systemctl is-active --quiet {SELFTERM_UNIT}.timer || {{ echo 'timer {SELFTERM_UNIT} not active'; exit 1; }}\n"
              f"sudo /usr/bin/python3 {SELFTERM_PATH} check {role}\n")
    return s


def check_deadman(m):
    from cloud.config import InfraError, log
    role = getattr(m, "selfterm_role", "")
    p = m.ssh(deadman_script(role), check=False, capture=True)
    out = (p.stdout + p.stderr).strip()
    if p.returncode != 0:
        raise InfraError(f"the dead-man's switch of {m.id} is not armed: {out[-500:] or 'exit ' + str(p.returncode)}")
    log("dead-man's switch armed: shutdown scheduled" + (f"; {out.splitlines()[-1]}" if role and out else ""))


def reap(provider, regions=None, now=None):
    from cloud.config import InfraError, log
    now = now or datetime.datetime.now(datetime.timezone.utc)
    failed = []
    for region in regions or provider.all_regions:
        for inst in provider.tagged(region, owner=provider.owner):
            if not expired(inst, now):
                continue
            m = type("Leftover", (), {})()
            m.region, m.id = region, inst["InstanceId"]
            log(f"leftover {m.id} in {region} ({inst.get('InstanceState')}, past its dead-man's switch): terminating")
            if not provider.terminate(m):
                failed.append(m.id)
    if failed:
        raise InfraError(f"cannot terminate leftover instance(s) {', '.join(failed)}")


def main():
    if len(sys.argv) != 3 or sys.argv[1] not in ("check", "terminate"):
        sys.exit(__doc__)
    mode, role = sys.argv[1:]
    iid, region = metadata("instance-id"), metadata("placement/region")
    if mode == "check":
        try:
            r = call(credentials(role), "TerminateInstances", region, {"InstanceIds": [CHECK_ID]})
        except Exception as e:  # noqa: BLE001 - e.g. HTTP 404: the instance has no such role
            sys.exit(f"selfterm check failed: credentials of role {role}: {e}")
        code = (r.get("Error") or {}).get("Code", "")
        if not code.startswith(CHECK_OK):
            sys.exit(f"selfterm check failed: {code or 'no error'}: {(r.get('Error') or {}).get('Message')}")
        print(f"selfterm check ok: role {role}, {iid} in {region}, signed request authenticated ({code})")
        return
    for attempt in range(1, 61):
        try:
            # Fresh credentials each time (they rotate).
            r = call(credentials(role), "TerminateInstances", region, {"InstanceIds": [iid]})
            err = r.get("Error")
            if not err:
                print(f"selfterm: TerminateInstances {iid} accepted", flush=True)
                return
            if "NotFound" in err.get("Code", ""):
                print(f"selfterm: {iid} is gone ({err['Code']})", flush=True)
                return
            print(f"selfterm: attempt {attempt}: {err.get('Code')}: {err.get('Message')}", flush=True)
        except Exception as e:  # noqa: BLE001 - keep trying until the shutdown fallback
            print(f"selfterm: attempt {attempt}: {e}", flush=True)
        time.sleep(30)
    sys.exit(1)


if __name__ == "__main__":
    main()
