#!/usr/bin/env python3
"""Unit tests of the pure parts of scripts/cloud_verify.py (no cloud calls).

usage: python3 scripts/tests/test_cloud_verify.py [-v]
"""
import ast, base64, builtins, contextlib, datetime, functools, hashlib, io, json, os, shlex, shutil, signal, socket, subprocess, sys, tarfile, tempfile, time, types, unittest, zipfile
from unittest import mock

sys.path.insert(0, os.path.dirname(os.path.dirname(os.path.abspath(__file__))))
from cloud import cloud_aliyun
from cloud import transport
from cloud import cloud_aws
from cloud import cloud_tencent
from cloud import cloud_tencent_selfterm
import cloud_verify
import dependencies
import testkit

FakeClock = testkit.StepClock
from cloud import allowlist as cloud_allowlist, remote as cloud_remote, session as cloud_session, setup as cloud_setup
from cloud import (preflight as cloud_preflight, staging as cloud_staging, transport as cloud_transport,
                   admission as cloud_admission, config as cloud_config,
                   receipt as cloud_receipt)
from cloud.config import Offer, auto_release_time, deadman_user_data, latest_prices, rank_offers
from cloud.staging import cargo_config, rust_script

UTC = datetime.timezone.utc

FAKE_CONFIG = {
    "aws": {"account": "123456789012", "profile": "tlx-test"},
    "aliyun": {"arn": "acs:ram::1234567890123456:user/tlx", "profile": "tlx-no-such-profile-for-tests"},
    "tencent": {"arn": "qcs::cam:100000000001:uin/100000000002", "profile": "tlx-test", "selfterm_role": "tlx-verify-selfterm"},
}
_config_dir = None
_env_patch = None


def write_config(directory, cfg, name="cloud.json"):
    path = os.path.join(directory, name)
    with open(path, "w", encoding="utf-8") as f:
        f.write(cfg if isinstance(cfg, str) else json.dumps(cfg))
    return path


def setUpModule():
    global _config_dir, _env_patch
    _config_dir = tempfile.TemporaryDirectory()
    _env_patch = mock.patch.dict(os.environ, {cloud_config.CONFIG_ENV: write_config(_config_dir.name, FAKE_CONFIG)})
    _env_patch.start()


def tearDownModule():
    _env_patch.stop()
    _config_dir.cleanup()


class CliTransport(unittest.TestCase):
    def calls(self):
        return [
            (lambda: cloud_aliyun.aliyun("ecs", "DescribeInstances", "cn-hangzhou", "--PageSize", 100),
             ["aliyun", "ecs", "DescribeInstances", "--profile", FAKE_CONFIG["aliyun"]["profile"],
              "--region", "cn-hangzhou", "--RegionId", "cn-hangzhou", "--PageSize", "100"], cloud_aliyun.AliyunError),
            (lambda: cloud_tencent.tccli("cvm", "DescribeInstances", "ap-shanghai", Limit=100, Filters=[]),
             ["tccli", "cvm", "DescribeInstances", "--profile", "tlx-test", "--region", "ap-shanghai",
              "--Limit", "100", "--Filters", "[]"], cloud_tencent.TencentError),
        ]

    def test_full_argv_capture_and_environment(self):
        for call, argv, _ in self.calls():
            with self.subTest(argv=argv), mock.patch.dict(os.environ, {
                    "https_proxy": "secret", "ALIYUN_TOKEN": "secret", "ALICLOUD_KEY": "secret",
                    "ALIBABA_CLOUD_KEY": "secret", "TENCENTCLOUD_SECRET_ID": "secret", "QCLOUD_KEY": "secret"}), \
                    mock.patch.object(transport.subprocess, "run", return_value=mock.Mock(returncode=0, stdout='{"ok":true}')) as run:
                self.assertEqual(call(), {"ok": True})
                run.assert_called_once()
                args, kw = run.call_args
                self.assertEqual(args, (argv,))
                self.assertEqual({k: kw[k] for k in ("capture_output", "text", "timeout")},
                                 {"capture_output": True, "text": True, "timeout": 120})
                self.assertNotIn("https_proxy", kw["env"])
                prefixes = ("ALIYUN_", "ALICLOUD_", "ALIBABA_CLOUD_") if argv[0] == "aliyun" else ("TENCENTCLOUD_", "QCLOUD_")
                self.assertFalse(any(k.startswith(prefixes) for k in kw["env"]))
                self.assertEqual(kw["env"][cloud_config.CONFIG_ENV], os.environ[cloud_config.CONFIG_ENV])

    def test_real_cli_child_rejects_bad_json_without_cloud_access(self):
        import pathlib
        with tempfile.TemporaryDirectory() as directory:
            for call, argv, _ in self.calls():
                executable = pathlib.Path(directory, argv[0])
                receipt = pathlib.Path(directory, "receipt.json")
                executable.write_text(
                    "#!" + sys.executable + "\nimport json, os, sys\n"
                    "with open(" + repr(str(receipt)) + ", 'w') as f:\n"
                    "    json.dump({'argv': sys.argv, 'cwd': os.getcwd(), 'proxy': os.environ.get('https_proxy')}, f)\n"
                    "print('invalid JSON')\n", encoding="utf-8")
                executable.chmod(0o700)
                with mock.patch.dict(os.environ, {"PATH": directory, "https_proxy": "secret"}):
                    with self.assertRaises(json.JSONDecodeError):
                        call()
                recorded = json.loads(receipt.read_text())
                self.assertEqual(recorded, {"argv": [str(executable), *argv[1:]], "cwd": os.getcwd(), "proxy": None})
                self.assertNotEqual(recorded["argv"], [str(executable), *argv[2:]])

    def test_missing_timeout_bad_json_empty_and_provider_errors(self):
        for call, argv, error in self.calls():
            for raised, expected in [(FileNotFoundError(), cloud_config.AccountError),
                                     (transport.subprocess.TimeoutExpired(argv, 120), cloud_config.InfraError)]:
                with self.subTest(argv=argv, raised=raised), mock.patch.object(transport.subprocess, "run", side_effect=raised):
                    with self.assertRaises(expected):
                        call()
            for stdout, expected in [("", {}), ("  ", {})]:
                with mock.patch.object(transport.subprocess, "run", return_value=mock.Mock(returncode=0, stdout=stdout)):
                    self.assertEqual(call(), expected)
            with mock.patch.object(transport.subprocess, "run", return_value=mock.Mock(returncode=0, stdout="invalid")):
                with self.assertRaises(json.JSONDecodeError):
                    call()
            with mock.patch.object(transport.subprocess, "run", return_value=mock.Mock(returncode=1, stdout="bad", stderr=" request")):
                with self.assertRaises(error) as caught:
                    call()
                self.assertEqual(caught.exception.code, "CliError")
                self.assertEqual(caught.exception.message, "bad request")


class ProviderContract(unittest.TestCase):
    def test_three_provider_surface_and_arch_arguments(self):
        import inspect
        from cloud.protocol import Provider
        for cls in (cloud_aws.AwsProvider, cloud_aliyun.AliyunProvider, cloud_tencent.TencentProvider):
            with self.subTest(provider=cls.name):
                provider = cls()
                self.assertIsInstance(provider, Provider)
                for arch in ("x86_64", "arm64"):
                    self.assertTrue(provider.default_types(arch, tier="quick"))
                    inspect.signature(provider.offers).bind(types=["type"], arch=arch, regions=["region"])
                    inspect.signature(provider.describe_plan).bind(offer=Offer(1, "region", "zone", "type"), arch=arch)
                    inspect.signature(provider.launch).bind(m=object(), ips=[], fresh_key=False, max_minutes=30, arch=arch)
                inspect.signature(provider.leftovers).bind(regions=["region"], owner="branch")
                inspect.signature(provider.instance_state).bind(m=object())
                inspect.signature(provider.allow_ssh).bind(m=object(), ips=["1.2.3.4"])
                inspect.signature(provider.allow_hint).bind(m=object(), ips=["1.2.3.4"])

    def test_owner_filters_for_all_three_providers(self):
        aws = cloud_aws.AwsProvider()
        ec2 = mock.Mock()
        ec2.describe_instances.return_value = {"Reservations": []}
        with mock.patch.object(aws, "ec2", return_value=ec2):
            self.assertEqual(aws.leftovers(["r"], owner="branch"), [])
        ec2.describe_instances.assert_called_once_with(Filters=[
            {"Name": "tag:tlx-owner", "Values": ["branch"]}, {"Name": "tag:Project", "Values": ["tlx"]},
            {"Name": "instance-state-name", "Values": ["pending", "running", "stopping", "stopped"]}])
        with mock.patch.object(cloud_aliyun, "aliyun", return_value={}) as cli:
            self.assertEqual(cloud_aliyun.AliyunProvider().leftovers(["r"], owner="branch"), [])
        cli.assert_called_once_with("ecs", "DescribeInstances", "r", "--Tag.1.Key", "Project", "--Tag.1.Value", "tlx",
                                    "--Tag.2.Key", "Owner", "--Tag.2.Value", "branch", "--PageSize", 100, "--PageNumber", 1)
        with mock.patch.object(cloud_tencent, "tccli", return_value={}) as cli:
            self.assertEqual(cloud_tencent.TencentProvider().leftovers(["r"], owner="branch"), [])
        cli.assert_called_once_with("cvm", "DescribeInstances", "r", Filters=[
            {"Name": "tag:tlx-project", "Values": ["tlx"]}, {"Name": "tag:tlx-owner", "Values": ["branch"]}], Limit=100, Offset=0)


class BenchmarkPreflight(unittest.TestCase):
    def test_unknown_profile_model_is_rejected_before_cloud_access(self):
        with self.assertRaises(SystemExit):
            cloud_verify.parse_args(["--bench", "profile --models ext/ccf/MCccfraft", "--dry-run"])

    def test_profile_models_are_resolved_without_running_them(self):
        with mock.patch("benchmarking.bench_profile.resolve", return_value={}) as resolve:
            cloud_verify.parse_args(["--bench", "profile --models ext/ccf/MCccfraft_1C2N --workers 1,16 --extra=-tlc"])
        resolve.assert_called_once_with(["ext/ccf/MCccfraft_1C2N"])

    def test_an_unknown_bench_subcommand_is_refused_at_the_selector_stage(self):
        """Fail-before evidence: the prelaunch smoke refused this one.

        `benchmarking.bench_smoke.preflight` brings target/release/tlx up to date (and, for a
        census, runs a workspace Clippy) before it looks at the subcommand, so
        `--bench "repr_check --oracle"` was reported as "prelaunch bench smoke
        refused" only after minutes of local work and after a launcher had
        already been chosen (H-03 item 8). The selector stage now refuses it, and
        the refusal names the subcommands the smoke can run.
        """
        with contextlib.redirect_stderr(io.StringIO()) as err:
            with self.assertRaises(SystemExit) as raised:
                cloud_verify.parse_args(["--bench", "repr_check --oracle", "--dry-run"])
        self.assertEqual(raised.exception.code, 2)
        self.assertIn("is not a benchmark the prelaunch smoke can run", err.getvalue())
        self.assertIn("coverage", err.getvalue())

    def test_bad_options_of_a_real_subcommand_are_refused_too(self):
        """The smoke also builds before it parses the options, so a flag typo
        costs the same local work as a wrong subcommand."""
        with contextlib.redirect_stderr(io.StringIO()) as err:
            with self.assertRaises(SystemExit) as raised:
                cloud_verify.parse_args(["--bench", "run --oracle x", "--dry-run"])
        self.assertEqual(raised.exception.code, 2)
        self.assertIn("refused by bench.py's own parser", err.getvalue())

    def test_every_subcommand_the_smoke_runs_still_parses(self):
        from benchmarking import bench_smoke
        for command in ("run --tlc", "table", "ab --bin a=x --bin b=y --models M",
                        "coverage --dynamic --bin target/release/tlx", "disk --models M"):
            with self.subTest(command=command):
                self.assertIn(command.split()[0], bench_smoke.MEASURE_COMMANDS)
                with contextlib.redirect_stderr(io.StringIO()):
                    parsed = cloud_verify.parse_args(["--bench", command])
                self.assertEqual(parsed.bench, [command])

    def test_the_documented_before_after_pair_parses(self):
        argv = ["--bench-bin", "before=HEAD~1",
                "--bench", "coverage --dynamic --bin target/bench-bins/before/tlx",
                "--bench", "coverage --dynamic --bin target/release/tlx"]
        parsed = cloud_verify.parse_args(argv)
        self.assertEqual(len(parsed.bench), 2)
        self.assertEqual(len(parsed.bench_bins), 1)


class CloudConfig(unittest.TestCase):
    def with_config(self, cfg):
        d = tempfile.TemporaryDirectory()
        self.addCleanup(d.cleanup)
        return mock.patch.dict(os.environ, {cloud_config.CONFIG_ENV: write_config(d.name, cfg)})

    def refusal(self, make):
        with self.assertRaises(cloud_config.CloudStop) as cm:
            make()
        return str(cm.exception)

    def test_loads_the_configured_identity(self):
        self.assertEqual(cloud_config.cloud_identity("tencent"), FAKE_CONFIG["tencent"])
        self.assertEqual(cloud_aws.AwsProvider().account, "123456789012")

    def test_missing_file_refuses_every_provider(self):
        with mock.patch.dict(os.environ, {cloud_config.CONFIG_ENV: "/nonexistent/tlx-cloud.json"}):
            for make in (cloud_aws.AwsProvider, cloud_aliyun.AliyunProvider, cloud_tencent.TencentProvider):
                msg = self.refusal(make)
                self.assertIn("no cloud config /nonexistent/tlx-cloud.json; refusing to run", msg)
                self.assertIn("docs/cloud-verification.md", msg)

    def test_missing_entry_or_field_refuses(self):
        with self.with_config({"aws": FAKE_CONFIG["aws"]}):
            msg = self.refusal(cloud_tencent.TencentProvider)
            self.assertIn("no 'tencent' entry", msg)
            self.assertIn('"selfterm_role": "tlx-verify-selfterm"', msg)   # the example entry
        with self.with_config({"aliyun": {"profile": "tlx"}}):
            self.assertIn("lacks arn", self.refusal(cloud_aliyun.AliyunProvider))
        with self.with_config({"aws": {"account": "", "profile": "tlx"}}):
            self.assertIn("lacks account", self.refusal(cloud_aws.AwsProvider))
        with self.with_config("{not json"):
            self.assertIn("cannot read cloud config", self.refusal(cloud_aws.AwsProvider))

    def test_aws_checks_the_configured_account(self):
        p = cloud_aws.AwsProvider()
        sts = mock.Mock()
        p._sess = mock.Mock(client=mock.Mock(return_value=sts))
        sts.get_caller_identity.return_value = {"Account": "210987654321", "Arn": "arn:aws:iam::210987654321:user/x"}
        msg = self.refusal(p.check_account)
        self.assertIn("is account ***321, expected ***012", msg)   # masked: no account number in a log
        self.assertNotIn("123456789012", msg)
        sts.get_caller_identity.return_value = {"Account": "123456789012", "Arn": "arn:aws:iam::123456789012:user/tlx"}
        self.assertEqual(p.check_account(), "account 123456789012 (arn:aws:iam::123456789012:user/tlx)")


class AutoReleaseTime(unittest.TestCase):
    def test_rounds_up_to_the_minute(self):
        now = datetime.datetime(2026, 10, 4, 15, 25, 26, tzinfo=UTC)
        self.assertEqual(auto_release_time(now, 90), "2026-10-04T16:56:00Z")

    def test_whole_minute_kept(self):
        now = datetime.datetime(2026, 10, 4, 15, 25, 0, tzinfo=UTC)
        self.assertEqual(auto_release_time(now, 90), "2026-10-04T16:55:00Z")

    def test_at_least_30_minutes_plus_margin(self):
        now = datetime.datetime(2026, 10, 4, 15, 25, 0, tzinfo=UTC)
        self.assertEqual(auto_release_time(now, 5), "2026-10-04T15:57:00Z")

    def test_converts_to_utc_and_crosses_midnight(self):
        cst = datetime.timezone(datetime.timedelta(hours=8))
        now = datetime.datetime(2026, 10, 5, 7, 30, 1, tzinfo=cst)   # 23:30:01 UTC on the 4th
        self.assertEqual(auto_release_time(now, 60), "2026-10-05T00:31:00Z")


class Prices(unittest.TestCase):
    def rec(self, zone, price, hour, itype="t"):
        return {"zone": zone, "itype": itype, "price": price, "time": datetime.datetime(2026, 10, 4, hour, tzinfo=UTC)}

    def test_latest_past_record_per_zone(self):
        now = datetime.datetime(2026, 10, 4, 15, 30, tzinfo=UTC)
        recs = [self.rec("a", 0.5, 13), self.rec("a", 0.47, 15), self.rec("a", 0.9, 16),   # 16:00 is in the future
                self.rec("b", 0.6, 14), self.rec("b", 0.55, 12)]
        self.assertEqual(latest_prices(recs, now), {("a", "t"): 0.47, ("b", "t"): 0.6})

    def test_only_future_records_take_the_earliest(self):
        now = datetime.datetime(2026, 10, 4, 10, tzinfo=UTC)
        self.assertEqual(latest_prices([self.rec("a", 0.9, 13), self.rec("a", 0.8, 12)], now), {("a", "t"): 0.8})

    def test_types_are_separate(self):
        now = datetime.datetime(2026, 10, 4, 15, tzinfo=UTC)
        self.assertEqual(latest_prices([self.rec("a", 1, 14, "x"), self.rec("a", 2, 14, "y")], now),
                         {("a", "x"): 1.0, ("a", "y"): 2.0})

    def test_rank_cheapest_first_deprioritized_last(self):
        offers = [Offer(0.67, "r", "b", "g8y", 16), Offer(0.47, "r", "k", "c8y", 16), Offer(0.47, "r", "b", "c8y", 16),
                  Offer(0.10, "r", "j", "c8y", 16, deprioritized=True), Offer(0.47, "r", "a", "big", 64)]
        self.assertEqual([(o.zone, o.itype) for o in rank_offers(offers)],
                         [("b", "c8y"), ("k", "c8y"), ("a", "big"), ("b", "g8y"), ("j", "c8y")])


class LaunchCleanup(unittest.TestCase):
    def test_other_live_launch_of_the_same_owner_is_not_a_leak(self):
        rows = [("region", "own-launch", "TERMINATING"), ("region", "concurrent-launch", "RUNNING")]
        self.assertEqual(cloud_transport.active_launch_leftovers(rows, {"own-launch"}), [])

    def test_current_launch_still_running_is_a_leak(self):
        row = ("region", "own-launch", "RUNNING")
        self.assertEqual(cloud_transport.active_launch_leftovers([row], {"own-launch"}), [row])

    def test_failed_attempts_are_checked_with_the_successful_launch(self):
        rows = [("region", "failed-attempt", "STOPPED"), ("region", "successful-launch", "TERMINATED")]
        self.assertEqual(cloud_transport.active_launch_leftovers(rows, {"failed-attempt", "successful-launch"}), rows[:1])


class Planning(unittest.TestCase):
    def test_sources_auto(self):
        p = cloud_aliyun.AliyunProvider()
        self.assertEqual(cloud_verify.sources(p, "cn-hangzhou", "auto", "auto"), ("mirror", "mirror"))
        self.assertEqual(cloud_verify.sources(p, "cn-hongkong", "auto", "auto"), ("upstream", "upstream"))
        self.assertEqual(cloud_verify.sources(p, "ap-northeast-1", "upload", "vendor"), ("upload", "vendor"))

    def test_mainland(self):
        p = cloud_aliyun.AliyunProvider()
        self.assertEqual([r for r in cloud_aliyun.REGIONS if p.mainland(r)], ["cn-hangzhou", "cn-shanghai", "cn-beijing"])

    def test_third_party_from_defaults_to_remote_and_accepts_upload(self):
        self.assertEqual(cloud_verify.parse_args([]).third_party_from, "remote")
        self.assertEqual(cloud_verify.parse_args(["--third-party-from", "upload"]).third_party_from, "upload")
        with self.assertRaises(SystemExit), contextlib.redirect_stderr(io.StringIO()):
            cloud_verify.parse_args(["--third-party-from", "bogus"])

    def test_verify_args(self):
        a = cloud_verify.parse_args(["--full", "--filter", "DieHard", "--strict",
                                     "--suites", "build,corpus-compile"])
        self.assertEqual(a.provider, "aliyun")
        self.assertEqual(cloud_verify.verify_args(a, "abc", 15),
                         ["python3", "scripts/verify.py", "abc", "--full", "-j", "15",
                          "--suites", "build,corpus-compile", "--filter", "DieHard", "--strict"])
        self.assertEqual(cloud_verify.parse_args([]).tier, "quick")

    def test_disk_gb_argument(self):
        self.assertIsNone(cloud_verify.parse_args([]).disk_gb)
        self.assertEqual(cloud_verify.parse_args(["--disk-gb", "400"]).disk_gb, 400)
        with self.assertRaises(SystemExit):
            cloud_verify.parse_args(["--disk-gb", "5"])

    def test_max_account_slots_argument(self):
        self.assertIsNone(cloud_verify.parse_args([]).max_account_slots)
        self.assertEqual(cloud_verify.parse_args(["--max-account-slots", "8"]).max_account_slots, 8)
        with self.assertRaises(SystemExit):
            cloud_verify.parse_args(["--max-account-slots", "0"])

    def test_slots_and_coordinator_hub_arguments(self):
        self.assertIsNone(cloud_verify.parse_args([]).slots)
        self.assertEqual(cloud_verify.parse_args(["--slots", "4"]).slots, 4)
        self.assertEqual(cloud_verify.parse_args(["--grant", "branch", "--slots", "4", "--coordinator-hub"]).slots, 4)
        self.assertTrue(cloud_verify.parse_args(["--cleanup", "--prune-sg", "--coordinator-hub"]).coordinator_hub)
        self.assertTrue(cloud_verify.parse_args(["--budget-override", "reason", "--coordinator-hub"]).coordinator_hub)
        for bad in (["--slots", "0"], ["--slots", str(cloud_verify.MAX_SLOTS + 1)],
                    ["--cleanup", "--prune-sg", "--slots", "2"], ["--coordinator-hub"]):
            with self.subTest(argv=bad), self.assertRaises(SystemExit), contextlib.redirect_stderr(io.StringIO()):
                cloud_verify.parse_args(bad)

    def test_then_args(self):
        a = cloud_verify.parse_args(["--full", "--then", "--suites build,corpus-compile --env TLX_JIT=0",
                                     "--then", "old --suites corpus-compile --cold-cache", "--then", "--quick -j 4"])
        resolve = lambda r: "sha-" + r
        self.assertEqual(cloud_verify.then_args(a, a.then[0], "abc", resolve, 63),
                         ("abc", ["python3", "scripts/verify.py", "abc", "--full", "-j", "63",
                                  "--suites", "build,corpus-compile", "--env", "TLX_JIT=0"]))
        self.assertEqual(cloud_verify.then_args(a, a.then[1], "abc", resolve, 63),
                         ("sha-old", ["python3", "scripts/verify.py", "sha-old", "--full", "-j", "63",
                                      "--suites", "corpus-compile", "--cold-cache"]))
        self.assertEqual(cloud_verify.then_args(a, a.then[2], "abc", resolve, 63),
                         ("abc", ["python3", "scripts/verify.py", "abc", "--quick", "-j", "4"]))
        a = cloud_verify.parse_args(["--quick", "--bench", "run --tlc", "--then", "--suites build"])
        self.assertEqual(a.bench, ["run --tlc"])
        plan = cloud_setup.Plan(a=a, provider=mock.Mock(currency="CNY", min_lifetime_minutes=0,
                                                        label_suffix="fake"), owner="worker",
                                ledger=None, admitter=None, offers=[Offer(0.5, "r", "z", "fake", 2)], jobs=3,
                                sha="a" * 40, label="abc1234", bins=[], then_shas=[], resolve=lambda r: "sha-" + r,
                                vargs=cloud_setup.verify_args(a, "a" * 40, 3), rust="upstream", crates="upstream",
                                toolchain="1.90", proxy=None, local_dir="/tmp", types=["fake"], tlc=True)
        self.assertIn("[bench.py run --tlc]", plan.work())
        self.assertIn("then [scripts/verify.py " + "a" * 40 + " --quick -j 3 --suites build]", plan.work())

    def test_run_args(self):
        p = cloud_aliyun.AliyunProvider()

        class M:
            offer = Offer(0.47, "cn-hangzhou", "cn-hangzhou-j", "ecs.c8y.4xlarge", 16)
            token = "tok"
        args = [str(x) for x in p.run_args(M(), "img", "sg-1", "vsw-1", 45, now=datetime.datetime(2026, 10, 4, 15, 0, 30, tzinfo=UTC))]
        kv = dict(zip(args[::2], args[1::2]))
        self.assertEqual(kv["--SpotStrategy"], "SpotAsPriceGo")
        self.assertEqual(kv["--InstanceChargeType"], "PostPaid")
        self.assertEqual(kv["--AutoReleaseTime"], "2026-10-04T15:46:00Z")
        self.assertEqual((kv["--Tag.1.Key"], kv["--Tag.1.Value"]), ("Project", "tlx"))
        self.assertEqual((kv["--Tag.2.Key"], kv["--Tag.2.Value"]), ("tlx-run", "tok"))
        ud = base64.b64decode(kv["--UserData"]).decode()
        self.assertIn("shutdown -h +45\n", ud)
        self.assertIn("-p 443 -p 2222", ud)

    def test_parse_cli_errors(self):
        js = ('{"schemaVersion":"v1","message":"Your account does not have enough balance to order postpaid product.",'
              '"error_code":"InvalidAccountStatus.NotEnoughBalance","status_code":403,"request_id":"X"}')
        self.assertEqual(cloud_aliyun.parse_error("ERROR: " + js),
                         ("InvalidAccountStatus.NotEnoughBalance", "Your account does not have enough balance to order postpaid product."))
        self.assertEqual(cloud_aliyun.parse_error("ERROR: SDK.ServerError\nErrorCode: OperationDenied.NoStock\nMessage: sold out\n"),
                         ("OperationDenied.NoStock", "sold out"))

    def test_missing_profile_is_an_account_error(self):
        with self.assertRaises(cloud_config.AccountError):
            cloud_aliyun.AliyunProvider().check_account()


class ProviderDiskSize(unittest.TestCase):
    def test_disk_gb_reaches_aliyun_run_args_and_defaults_to_the_provider_constant(self):
        p = cloud_aliyun.AliyunProvider()
        offer = Offer(0.47, "cn-hangzhou", "cn-hangzhou-j", "ecs.c8y.4xlarge", 16)
        class M:
            pass
        m = M()
        m.offer, m.token, m.owner = offer, "tok", "owner"
        kv = lambda args: dict(zip(args[::2], args[1::2]))
        base = kv(p.run_args(m, "img", "sg", "vsw", 45, now=datetime.datetime(2026, 10, 4, 15, 0, tzinfo=UTC)))
        self.assertEqual(base["--SystemDisk.Size"], cloud_aliyun.DISK_GB)
        p.disk_gb = 400
        sized = kv(p.run_args(m, "img", "sg", "vsw", 45, now=datetime.datetime(2026, 10, 4, 15, 0, tzinfo=UTC)))
        self.assertEqual(sized["--SystemDisk.Size"], 400)

    def test_disk_gb_reaches_aws_launch_and_defaults_to_the_provider_constant(self):
        botocore = types.ModuleType("botocore")
        exceptions = types.ModuleType("botocore.exceptions")
        class ClientError(Exception):
            pass
        exceptions.ClientError = ClientError
        botocore.exceptions = exceptions
        p = cloud_aws.AwsProvider()
        p.owner = "fixture"
        offered = Offer(0.5, "ap-northeast-1", "az", "c7g.16xlarge", 16)
        class M:
            pass
        m = M(); m.offer, m.token = offered, "tok"
        seen = []
        ec2 = mock.Mock()
        ec2.run_instances.side_effect = lambda **kw: seen.append(kw) or {"Instances": [{"InstanceId": "i-1"}]}
        with mock.patch.dict(sys.modules, {"botocore": botocore, "botocore.exceptions": exceptions}), \
             mock.patch.object(p, "ec2", return_value=ec2), \
             mock.patch.object(p, "ensure_key_pair"), mock.patch.object(p, "default_vpc", return_value="vpc-1"), \
             mock.patch.object(p, "ensure_security_group", return_value="sg-1"), \
             mock.patch.object(p, "ami", return_value=("ami-1", "/dev/xvda")), \
             mock.patch.object(p, "subnet_for", return_value="subnet-1"):
            p.launch(m, ["192.0.2.1"], False, 30, "arm64")
            self.assertEqual(seen[-1]["BlockDeviceMappings"][0]["Ebs"]["VolumeSize"], cloud_aws.DISK_GB)
            p.disk_gb = 400
            p.launch(m, ["192.0.2.1"], False, 30, "arm64")
            self.assertEqual(seen[-1]["BlockDeviceMappings"][0]["Ebs"]["VolumeSize"], 400)


class AwsWaitReady(testkit.GuardedTestCase):
    def test_retries_eventual_consistency_and_fails_promptly_on_stopping(self):
        from botocore.exceptions import ClientError
        p = cloud_aws.AwsProvider()
        p.clock = testkit.FakeClock()
        m = mock.Mock(id="i-1", region="ap-northeast-1")
        ec2 = mock.Mock()
        not_found = ClientError({"Error": {"Code": "InvalidInstanceID.NotFound", "Message": "not found"}}, "DescribeInstances")
        running = {"Reservations": [{"Instances": [{"State": {"Name": "running"}, "PublicIpAddress": "192.0.2.7"}]}]}
        ec2.describe_instances.side_effect = [not_found, running]
        with mock.patch.object(p, "ec2", return_value=ec2):
            p.wait_ready(m)
        self.assertEqual((m.ip, p.clock.sleeps), ("192.0.2.7", [3.0]))
        p.clock = testkit.FakeClock()
        ec2 = mock.Mock()
        stopping = {"Reservations": [{"Instances": [{"State": {"Name": "stopping"}}]}]}
        ec2.describe_instances.return_value = stopping
        with mock.patch.object(p, "ec2", return_value=ec2), self.assertRaisesRegex(cloud_config.InfraError, "stopping"):
            p.wait_ready(m)
        self.assertEqual(p.clock.sleeps, [])


class FakeTccli:
    """Stands in for cloud.cloud_tencent.tccli: records the calls, answers from
    `responses` ({api: dict, exception or callable(params)})."""

    def __init__(self, responses):
        self.responses, self.calls = responses, []

    def __call__(self, product, api, region=None, **params):
        self.calls.append((api, region, params))
        r = self.responses.get(api, {})
        if isinstance(r, Exception):
            raise r
        return r(params) if callable(r) else r

    def apis(self):
        return [c[0] for c in self.calls]


class Tencent(unittest.TestCase):
    def setUp(self):
        self._tccli = cloud_tencent.tccli

    def tearDown(self):
        cloud_tencent.tccli = self._tccli

    def fake(self, responses):
        f = cloud_tencent.tccli = FakeTccli(responses)
        return f

    def machine(self, market="spot"):
        class M:
            offer = Offer(0.1584, "ap-shanghai", "ap-shanghai-5", "SA5.4XLARGE32", 16, market=market)
            token = "tok"
            region = "ap-shanghai"
            id = None
        return M()

    def test_parse_cli_errors(self):
        out = ("usage: tccli [options] ...\n[TencentCloudSDKException] code:ResourcesSoldOut.SpecifiedInstanceType "
               "message:The specified type is sold out. requestId:abc-123\n")
        self.assertEqual(cloud_tencent.parse_error(out), ("ResourcesSoldOut.SpecifiedInstanceType", "The specified type is sold out."))
        self.assertEqual(cloud_tencent.parse_error("boom")[0], "CliError")

    def test_fatal_errors(self):
        E = cloud_tencent.TencentError
        self.assertTrue(E("OperationDenied.RiskControl", "x", []).fatal)
        self.assertTrue(E("FailedOperation", "account under audit", []).fatal)
        self.assertTrue(E("UnauthorizedOperation.Forbidden", "x", []).fatal)
        self.assertFalse(E("ResourcesSoldOut.SpecifiedInstanceType", "sold out", []).fatal)
        self.assertEqual(E("OperationDenied.RiskControl", "x", []).kind, "risk")
        denied = E("AuthFailure.UnauthorizedOperation", "you are not authorized to perform operation (cam:PassRole)", [])
        self.assertEqual(denied.kind, "denied")
        self.assertIn("CAM policy", denied.hint)
        self.assertNotIn("blocked", denied.hint)
        self.assertEqual(E("UnauthorizedOperation.CamNoAuth", "x", []).kind, "denied")
        self.assertEqual(E("AuthFailure.SignatureFailure", "x", []).kind, "credentials")
        self.assertIn("credentials", E("AuthFailure.SecretIdNotFound", "x", []).hint)
        self.assertEqual(E("InvalidParameterCombination", "x", []).hint, "")

    def test_cli_args(self):
        self.assertEqual(cloud_tencent.cli_args({"InstanceType": "SA5.4XLARGE32", "InstanceCount": 1, "DryRun": True,
                                                 "Placement": {"Zone": "z"}}),
                         ["--InstanceType", "SA5.4XLARGE32", "--InstanceCount", "1", "--DryRun", "true", "--Placement", '{"Zone":"z"}'])

    def test_system_disk_size_is_configurable(self):
        p = cloud_tencent.TencentProvider()
        m = self.machine()
        args = (m.offer, "img", "sg", "subnet", "vpc", "key", "tok")
        self.assertEqual(p.base_params(*args)["SystemDisk"]["DiskSize"], cloud_tencent.DISK_GB)
        p.disk_gb = 400
        self.assertEqual(p.base_params(*args)["SystemDisk"]["DiskSize"], 400)
        self.assertEqual(p.base_params(*args)["SystemDisk"]["DiskType"], cloud_tencent.DISK_TYPE)

    def test_cli_env_drops_credentials_and_proxies(self):
        old = dict(os.environ)
        os.environ.update(TENCENTCLOUD_SECRET_ID="x", https_proxy="http://p:1")
        try:
            env = cloud_tencent.cli_env()
        finally:
            os.environ.clear()
            os.environ.update(old)
        self.assertNotIn("TENCENTCLOUD_SECRET_ID", env)
        self.assertNotIn("https_proxy", env)

    def test_key_name(self):
        n = cloud_tencent.key_name("ssh-ed25519 AAAA tlx-verify\n")
        self.assertRegex(n, r"^tlx_verify_[0-9a-f]{10}$")
        self.assertLessEqual(len(n), 25)
        self.assertEqual(n, cloud_tencent.key_name("ssh-ed25519 AAAA tlx-verify"))
        self.assertNotEqual(n, cloud_tencent.key_name("ssh-ed25519 BBBB tlx-verify"))

    def test_pick_image(self):
        imgs = [{"ImageId": "img-26", "ImageName": "Ubuntu Server 26.04 LTS 64位", "Architecture": "x86_64"},
                {"ImageId": "img-24", "ImageName": "Ubuntu Server 24.04 LTS 64位", "Architecture": "x86_64"},
                {"ImageId": "img-24u", "ImageName": "Ubuntu Server 24.04 LTS 64位 UEFI版", "Architecture": "x86_64"},
                {"ImageId": "img-app", "ImageName": "OpenCode on Ubuntu24.04", "Architecture": "x86_64"},
                {"ImageId": "img-22", "ImageName": "Ubuntu Server 22.04 LTS 64位", "Architecture": "x86_64"},
                {"ImageId": "img-a22", "ImageName": "Ubuntu 22.04(arm64)", "Architecture": "arm"},
                {"ImageId": "img-a20", "ImageName": "Ubuntu 20.04(arm64)", "Architecture": "arm"}]
        self.assertEqual(cloud_tencent.pick_image(imgs, "x86_64"), ("img-24", "Ubuntu Server 24.04 LTS 64位"))
        self.assertEqual(cloud_tencent.pick_image(imgs, "arm64"), ("img-a22", "Ubuntu 22.04(arm64)"))
        self.assertIsNone(cloud_tencent.pick_image(imgs[3:4], "x86_64"))

    def test_default_types(self):
        p = cloud_tencent.TencentProvider()
        self.assertEqual(p.default_types("x86_64"), ["SA5.4XLARGE32", "SA9.4XLARGE32"])
        self.assertIn("SA9.16XLARGE128", p.default_types("x86_64", "full"))
        self.assertTrue(all(t.startswith("SR1.") for t in p.default_types("arm64")))
        a = cloud_verify.parse_args(["--provider", "tencent", "--on-demand", "--full"])
        self.assertEqual((a.provider, a.on_demand, a.tier), ("tencent", True, "full"))

    def test_spot_run_params(self):
        p = cloud_tencent.TencentProvider()
        p._unit_price[("ap-shanghai-5", "SA5.4XLARGE32")] = 2.64
        r = p.run_params(self.machine(), "img-1", "sg-1", "subnet-1", "vpc-1", "skey-1", 45, "",
                         now=datetime.datetime(2026, 10, 5, 12, 0, 30, tzinfo=UTC))
        self.assertEqual(r["InstanceChargeType"], "SPOTPAID")
        self.assertEqual(r["InstanceMarketOptions"],
                         {"MarketType": "spot", "SpotOptions": {"MaxPrice": "2.6400", "SpotInstanceType": "one-time"}})
        self.assertNotIn("ActionTimer", r)   # refused for spot instances
        self.assertNotIn("CamRoleName", r)
        self.assertEqual(r["Placement"], {"Zone": "ap-shanghai-5", "ProjectId": 0})
        self.assertEqual(r["InternetAccessible"]["InternetChargeType"], "TRAFFIC_POSTPAID_BY_HOUR")
        self.assertEqual(r["LoginSettings"], {"KeyIds": ["skey-1"]})
        self.assertEqual(r["VirtualPrivateCloud"], {"VpcId": "vpc-1", "SubnetId": "subnet-1"})
        self.assertEqual(r["SecurityGroupIds"], ["sg-1"])
        self.assertEqual(r["ClientToken"], "tok")
        self.assertEqual(r["TagSpecification"], [{"ResourceType": "instance", "Tags": [
            {"Key": "tlx-project", "Value": "tlx"}, {"Key": "tlx-run", "Value": "tok"}, {"Key": "tlx-owner", "Value": p.owner},
            {"Key": "tlx-deadline", "Value": "20261005T1251Z"}]}])
        self.assertEqual(cloud_tencent.TAGS, [{"Key": "tlx-project", "Value": "tlx"}])
        ud = base64.b64decode(r["UserData"]).decode()
        self.assertIn("shutdown -h +45\n", ud)
        self.assertIn("-p 443 -p 2222", ud)
        self.assertNotIn("tlx-selfterm", ud)

    def test_spot_run_params_with_the_role(self):
        p = cloud_tencent.TencentProvider()
        r = p.run_params(self.machine(), "img-1", "sg-1", "subnet-1", "vpc-1", "skey-1", 45, "tlx-verify-selfterm",
                         now=datetime.datetime(2026, 10, 5, 12, 0, 30, tzinfo=UTC))
        self.assertEqual(r["CamRoleName"], "tlx-verify-selfterm")
        self.assertNotIn("ActionTimer", r)
        self.assertIn({"Key": "tlx-deadline", "Value": "20261005T1256Z"}, r["TagSpecification"][0]["Tags"])
        ud = base64.b64decode(r["UserData"]).decode()
        self.assertTrue(ud.startswith("#!/bin/bash\n"))
        self.assertIn("systemd-run --unit=tlx-selfterm --on-active=45min /usr/bin/python3 /usr/local/sbin/tlx-selfterm "
                      "terminate tlx-verify-selfterm\n", ud)
        self.assertIn("shutdown -h +50\n", ud)
        with open(cloud_tencent_selfterm.SELFTERM_FILE) as f:
            script = f.read()
        self.assertIn(f"cat > /usr/local/sbin/tlx-selfterm <<'TLX_SELFTERM_EOF'\n{script}TLX_SELFTERM_EOF\n", ud)
        self.assertNotIn("TLX_SELFTERM_EOF", script)
        self.assertLess(len(r["UserData"]), 16 * 1024)   # RunInstances' limit

    def test_on_demand_run_params_carry_the_timer(self):
        p = cloud_tencent.TencentProvider()
        r = p.run_params(self.machine("on-demand"), "img-1", "sg-1", "subnet-1", "vpc-1", "skey-1", 45, "",
                         now=datetime.datetime(2026, 10, 5, 12, 0, 30, tzinfo=UTC))
        self.assertEqual(r["InstanceChargeType"], "POSTPAID_BY_HOUR")
        self.assertNotIn("InstanceMarketOptions", r)
        self.assertEqual(r["ActionTimer"], {"TimerAction": "TerminateInstances", "ActionTime": "2026-10-05T12:46:00Z"})
        self.assertEqual(cloud_tencent.TencentProvider.action_timer(1, datetime.datetime(2026, 10, 5, 12, 0, 0, tzinfo=UTC)),
                         {"TimerAction": "TerminateInstances", "ActionTime": "2026-10-05T12:07:00Z"})

    def test_offers(self):
        def configs(params):
            charge = params["Filters"][0]["Values"][0]
            q = lambda zone, status, cat, disc: {"Zone": zone, "InstanceType": "SA5.4XLARGE32", "InstanceFamily": "SA5", "Cpu": 16,
                                                  "Status": status, "StatusCategory": cat,
                                                  "Price": {"UnitPrice": 2.64, "UnitPriceDiscount": disc}}
            if charge == "SPOTPAID":
                return {"InstanceTypeQuotaSet": [q("z5", "SELL", "EnoughStock", 0.1584), q("z8", "SELL", "UnderStock", 0.1584),
                                                 q("z2", "SOLD_OUT", "WithoutStock", 0.5)]}
            return {"InstanceTypeQuotaSet": [q("z5", "SELL", "EnoughStock", 2.64)]}
        f = self.fake({"DescribeZoneInstanceConfigInfos": configs})
        p = cloud_tencent.TencentProvider()
        offers = p.offers(["SA5.4XLARGE32"], "x86_64", ["ap-shanghai"])
        self.assertEqual([(o.zone, o.price, o.deprioritized, o.market) for o in offers],
                         [("z5", 0.1584, False, "spot"), ("z8", 0.1584, True, "spot")])
        self.assertEqual(f.calls[0][2]["Filters"], [{"Name": "instance-charge-type", "Values": ["SPOTPAID"]},
                                                     {"Name": "instance-type", "Values": ["SA5.4XLARGE32"]}])
        p.on_demand = True
        ranked = rank_offers(p.offers(["SA5.4XLARGE32"], "x86_64", ["ap-shanghai"]))
        self.assertEqual([(o.zone, o.market) for o in ranked], [("z5", "spot"), ("z8", "spot"), ("z5", "on-demand")])
        with self.assertRaises(cloud_config.CloudStop):
            p.offers(["SA5.4XLARGE32"], "arm64", ["ap-shanghai"])

    def test_security_group_rules(self):
        policies = {"SecurityGroupPolicySet": {
            "Ingress": [{"PolicyIndex": 0, "Protocol": "TCP", "Port": "22", "CidrBlock": "1.2.3.4/32", "Action": "ACCEPT"},
                        {"PolicyIndex": 1, "Protocol": "TCP", "Port": "22", "CidrBlock": "9.9.9.9/32", "Action": "ACCEPT"}],
            "Egress": []}}
        f = self.fake({"DescribeSecurityGroups": {"SecurityGroupSet": [{"SecurityGroupId": "sg-1"}]},
                       "DescribeSecurityGroupPolicies": policies})
        p = cloud_tencent.TencentProvider()
        p.owner = "test-owner"
        self.assertEqual(p.ensure_security_group("ap-shanghai", ["1.2.3.4"]), "sg-1")
        self.assertEqual(f.apis(), ["DescribeSecurityGroups", "DescribeSecurityGroupPolicies",
                                    "CreateSecurityGroupPolicies", "CreateSecurityGroupPolicies"])
        self.assertEqual([(r["Port"], r["CidrBlock"], r["PolicyDescription"])
                          for r in f.calls[2][2]["SecurityGroupPolicySet"]["Ingress"]],
                         [("2222", "1.2.3.4/32", "cloud_verify:test-owner"),
                          ("443", "1.2.3.4/32", "cloud_verify:test-owner")])
        self.assertEqual(f.calls[3][2]["SecurityGroupPolicySet"]["Egress"][0]["CidrBlock"], "0.0.0.0/0")

    def provider(self):
        p = cloud_tencent.TencentProvider()
        p.owner = "test-owner"
        p.ensure_key_pair = lambda region: "skey-1"
        p.ensure_vpc = lambda region: "vpc-1"
        p.ensure_subnet = lambda region, vpc, zone: "subnet-1"
        p.ensure_security_group = lambda region, ips: "sg-1"
        p.image = lambda region, arch, itype: ("img-1", "Ubuntu")
        return p

    def test_fixture_does_not_need_a_branch(self):
        f = self.fake({"GetRole": self.ROLE, "RunInstances": {"InstanceIdSet": ["ins-1"]}})
        real = cloud_tencent.current_owner

        def detached(required=True):
            if required:
                raise cloud_tencent.CloudStop("cloud ownership needs a current git branch", 25)
            return None
        cloud_tencent.current_owner = detached
        try:
            self.provider().launch(self.machine(), ["1.2.3.4"], False, 30, "x86_64")
        finally:
            cloud_tencent.current_owner = real
        self.assertIn("RunInstances", f.apis())

    ROLE = {"RoleInfo": {"RoleName": "tlx-verify-selfterm", "PolicyDocument":
                         '{"version":"2.0","statement":[{"action":"name/sts:AssumeRole","effect":"allow",'
                         '"principal":{"service":["cvm.qcloud.com"]}}]}'}}

    def test_spot_launch_with_the_role(self):
        f = self.fake({"GetRole": self.ROLE, "RunInstances": {"InstanceIdSet": ["ins-1"]}})
        m = self.machine()
        self.provider().launch(m, ["1.2.3.4"], False, 30, "x86_64")
        self.assertEqual((m.id, m.selfterm_role), ("ins-1", "tlx-verify-selfterm"))
        self.assertEqual(f.apis(), ["GetRole", "RunInstances", "RunInstances"])
        self.assertTrue(f.calls[1][2]["DryRun"])
        self.assertNotIn("DryRun", f.calls[2][2])
        self.assertEqual(f.calls[2][2]["CamRoleName"], "tlx-verify-selfterm")

    def test_spot_launch_without_the_role_falls_back_to_the_shutdown(self):
        E = cloud_tencent.TencentError
        for get_role in (E("InvalidParameter.RoleNotExist", "Role not exist.", []),
                         E("AuthFailure.UnauthorizedOperation", "(cam:GetRole)", []),
                         {"RoleInfo": {"PolicyDocument": '{"principal":{"service":["scf.qcloud.com"]}}'}}):
            f = self.fake({"GetRole": get_role, "RunInstances": {"InstanceIdSet": ["ins-1"]}})
            m = self.machine()
            p = self.provider()
            p.launch(m, ["1.2.3.4"], False, 30, "x86_64")
            self.assertEqual((m.id, m.selfterm_role), ("ins-1", ""))
            self.assertNotIn("CamRoleName", f.calls[1][2])
            self.assertIn("billed until it is terminated", p.deadman_warning())
        runs = []

        def run(params):
            if params.get("DryRun"):
                return {}
            runs.append(params)
            if "CamRoleName" in params:
                raise E("AuthFailure.CamRoleNameAuthenticateFailed", "role auth failed", [])
            return {"InstanceIdSet": ["ins-3"]}
        self.fake({"GetRole": self.ROLE, "RunInstances": run})
        m = self.machine()
        self.provider().launch(m, ["1.2.3.4"], False, 30, "x86_64")
        self.assertEqual((m.id, m.selfterm_role, len(runs)), ("ins-3", "", 2))
        self.assertNotEqual(runs[0]["ClientToken"], runs[1]["ClientToken"])

    def test_role_lookup_failures_propagate_before_launch(self):
        E = cloud_tencent.TencentError
        for failure in (cloud_config.InfraError("tccli cam GetRole timed out", cloud_config.INFRA_FAIL),
                        json.JSONDecodeError("Expecting value", "", 0)):
            with self.subTest(failure=type(failure).__name__):
                f = self.fake({"GetRole": failure, "RunInstances": {"InstanceIdSet": ["ins-1"]}})
                with self.assertRaises(type(failure)):
                    self.provider().launch(self.machine(), ["1.2.3.4"], False, 30, "x86_64")
                self.assertEqual(f.apis(), ["GetRole"])
        f = self.fake({"GetRole": E("OperationDenied.RiskControl", "blocked", []),
                       "RunInstances": {"InstanceIdSet": ["ins-1"]}})
        with self.assertRaisesRegex(cloud_config.InfraError, "risk control"):
            self.provider().launch(self.machine(), ["1.2.3.4"], False, 30, "x86_64")
        self.assertEqual(f.apis(), ["GetRole"])

    def test_launch_errors(self):
        E = cloud_tencent.TencentError
        p = self.provider()
        self.fake({"RunInstances": E("ResourcesSoldOut.SpecifiedInstanceType", "sold out", [])})
        with self.assertRaises(cloud_config.SkipOffer):
            p.launch(self.machine(), ["1.2.3.4"], False, 30, "x86_64")
        self.fake({"RunInstances": E("OperationDenied.RiskControl", "x", [])})
        with self.assertRaisesRegex(cloud_config.InfraError, "risk control"):
            p.launch(self.machine(), ["1.2.3.4"], False, 30, "x86_64")
        self.fake({"RunInstances": E("AuthFailure.UnauthorizedOperation", "not authorized (cvm:RunInstances)", [])})
        with self.assertRaisesRegex(cloud_config.InfraError, "CAM policy") as cm:
            p.launch(self.machine(), ["1.2.3.4"], False, 30, "x86_64")
        self.assertNotIn("blocked", str(cm.exception))

    def test_check_deadman(self):
        p = cloud_tencent.TencentProvider()
        s = p.deadman_script("tlx-verify-selfterm")
        self.assertIn("sudo test -e /run/systemd/shutdown/scheduled", s)
        self.assertIn("systemctl is-active --quiet tlx-selfterm.timer", s)
        self.assertIn("sudo /usr/bin/python3 /usr/local/sbin/tlx-selfterm check tlx-verify-selfterm", s)
        self.assertNotIn("tlx-selfterm", p.deadman_script(""))

        class Proc:
            def __init__(self, rc, out):
                self.returncode, self.stdout, self.stderr = rc, out, ""
        m = self.machine()
        m.id, m.selfterm_role = "ins-1", ""
        m.ssh = lambda script, check=True, capture=False: Proc(0, "")
        p.check_deadman(m)
        m.ssh = lambda script, check=True, capture=False: Proc(1, "no shutdown scheduled\n")
        with self.assertRaisesRegex(cloud_config.InfraError, "not armed: no shutdown scheduled"):
            p.check_deadman(m)

    def test_expired_and_reap(self):
        now = datetime.datetime(2026, 10, 5, 12, 0, 0, tzinfo=UTC)
        dl = lambda v: [{"Key": "tlx-project", "Value": "tlx"}, {"Key": "tlx-deadline", "Value": v}]
        ex = cloud_tencent_selfterm.expired
        self.assertTrue(ex({"InstanceState": "STOPPED"}, now))
        self.assertTrue(ex({"InstanceState": "RUNNING", "Tags": dl("20261005T1159Z")}, now))
        self.assertFalse(ex({"InstanceState": "RUNNING", "Tags": dl("20261005T1200Z")}, now))
        self.assertFalse(ex({"InstanceState": "PENDING", "Tags": dl("20261005T1300Z")}, now))
        self.assertFalse(ex({"InstanceState": "RUNNING", "Tags": []}, now))       # (no deadline: --cleanup)
        self.assertFalse(ex({"InstanceState": "TERMINATING", "Tags": dl("20261005T1000Z")}, now))
        self.assertEqual(cloud_tencent.deadline(now, 90, "r"), "20261005T1341Z")
        self.assertEqual(cloud_tencent.deadline(now, 90, ""), "20261005T1336Z")
        insts = [{"InstanceId": "ins-old", "InstanceState": "RUNNING", "Tags": dl("20261005T1100Z")},
                 {"InstanceId": "ins-stopped", "InstanceState": "STOPPED", "Tags": dl("20261005T1300Z")},
                 {"InstanceId": "ins-live", "InstanceState": "RUNNING", "Tags": dl("20261005T1300Z")}]
        f = self.fake({"DescribeInstances": lambda params: {"InstanceSet": [] if "InstanceIds" in params else insts}})
        cloud_tencent.TencentProvider().reap(["ap-shanghai"], now=now)
        self.assertEqual([c[2]["InstanceIds"] for c in f.calls if c[0] == "TerminateInstances"], [["ins-old"], ["ins-stopped"]])

    def test_leftovers_and_terminate(self):
        f = self.fake({"DescribeInstances": lambda params: {"InstanceSet": [] if "InstanceIds" in params else
                                                           [{"InstanceId": "ins-1", "InstanceState": "RUNNING"}]}})
        p = cloud_tencent.TencentProvider()
        self.assertEqual(p.leftovers(["ap-shanghai"]), [("ap-shanghai", "ins-1", "RUNNING")])
        self.assertEqual(f.calls[0][2]["Filters"], [{"Name": "tag:tlx-project", "Values": ["tlx"]}])
        m = self.machine()
        m.id = "ins-1"
        self.assertTrue(p.terminate(m))
        self.assertIn(("TerminateInstances", "ap-shanghai", {"InstanceIds": ["ins-1"]}), f.calls)

    def test_wrong_identity_aborts(self):
        self.fake({"GetCallerIdentity": {"Arn": "qcs::cam:1:uin/2", "Type": "CAMUser"}})
        with self.assertRaises(cloud_config.AccountError):
            cloud_tencent.TencentProvider().check_account()
        self.fake({"GetCallerIdentity": {"Arn": FAKE_CONFIG["tencent"]["arn"], "Type": "CAMUser"}})
        self.assertIn("100000000002", cloud_tencent.TencentProvider().check_account())

    def test_balance_denied_is_reported(self):
        self.fake({"DescribeAccountBalance": cloud_tencent.TencentError("UnauthorizedOperation.CamNoAuth", "no", [])})
        self.assertEqual(cloud_tencent.TencentProvider().balance(), "WARNING (not a stop condition): balance not readable (UnauthorizedOperation.CamNoAuth)")
        self.fake({"DescribeAccountBalance": {"RealBalance": 12345}})
        self.assertEqual(cloud_tencent.TencentProvider().balance(), "balance: 123.45 CNY")


class TencentSelfterm(unittest.TestCase):
    """scripts/cloud/cloud_tencent_selfterm.py (runs on the instance): signing and
    the check/terminate logic, with the metadata service and the API faked.
    (sign() was checked against the real API on 2026-10-05: accepted with
    valid credentials, AuthFailure.SignatureFailure with a wrong key.)"""

    S = cloud_tencent_selfterm

    def setUp(self):
        self._metadata, self._call, self._sleep, self._argv = self.S.metadata, self.S.call, self.S.time.sleep, sys.argv

    def tearDown(self):
        self.S.metadata, self.S.call, self.S.time.sleep, sys.argv = self._metadata, self._call, self._sleep, self._argv

    def test_sign(self):
        h = self.S.sign("AKIDx", "key", "cvm.tencentcloudapi.com", "TerminateInstances", "ap-shanghai", '{"InstanceIds":["ins-1"]}',
                        1759665600, "tok")
        self.assertRegex(h["Authorization"], r"^TC3-HMAC-SHA256 Credential=AKIDx/2025-10-05/cvm/tc3_request, "
                                             r"SignedHeaders=content-type;host, Signature=[0-9a-f]{64}$")
        self.assertEqual((h["X-TC-Action"], h["X-TC-Region"], h["X-TC-Version"], h["X-TC-Timestamp"], h["X-TC-Token"]),
                         ("TerminateInstances", "ap-shanghai", "2017-03-12", "1759665600", "tok"))
        h2 = self.S.sign("AKIDx", "key", "cvm.tencentcloudapi.com", "TerminateInstances", "ap-shanghai", '{"InstanceIds":["ins-2"]}',
                         1759665600)
        self.assertNotEqual(h["Authorization"], h2["Authorization"])
        self.assertNotIn("X-TC-Token", h2)

    def fake(self, responses):
        calls = []
        md = {"instance-id": "ins-1", "placement/region": "ap-shanghai",
              "cam/security-credentials/r": '{"Code":"Success","TmpSecretId":"i","TmpSecretKey":"k","Token":"t"}'}
        self.S.metadata = lambda path: md[path]
        self.S.time.sleep = lambda s: None

        def call(cred, action, region, body):
            calls.append((cred, action, region, body))
            r = responses.pop(0)
            if isinstance(r, Exception):
                raise r
            return r
        self.S.call = call
        return calls

    def run_main(self, *argv):
        sys.argv = ["cloud_tencent_selfterm.py", *argv]
        self.S.main()

    def test_check(self):
        calls = self.fake([{"Error": {"Code": "InvalidInstanceId.NotFound", "Message": "x"}}])
        self.run_main("check", "r")
        self.assertEqual(calls, [(("i", "k", "t"), "TerminateInstances", "ap-shanghai", {"InstanceIds": ["ins-00000000"]})])
        self.fake([{"Error": {"Code": "AuthFailure.UnauthorizedOperation", "Message": "x"}}])
        self.run_main("check", "r")
        for bad in ({"Error": {"Code": "AuthFailure.SignatureFailure", "Message": "x"}}, {"InstanceIdSet": []}):
            self.fake([bad])
            with self.assertRaises(SystemExit):
                self.run_main("check", "r")
        self.fake([])
        with self.assertRaisesRegex(SystemExit, "credentials of role other"):
            self.run_main("check", "other")

    def test_terminate_retries_until_accepted(self):
        calls = self.fake([RuntimeError("no API endpoint answered"), {"Error": {"Code": "InternalError", "Message": "x"}}, {}])
        self.run_main("terminate", "r")
        self.assertEqual([c[1:] for c in calls], [("TerminateInstances", "ap-shanghai", {"InstanceIds": ["ins-1"]})] * 3)
        calls = self.fake([{"Error": {"Code": "InvalidInstanceId.NotFound", "Message": "x"}}])
        self.run_main("terminate", "r")
        self.assertEqual(len(calls), 1)


class Scripts(unittest.TestCase):
    def test_user_data(self):
        self.assertEqual(deadman_user_data(90), "#!/bin/bash\n# dead-man's switch\nshutdown -h +90\n")

    def test_rust_mirror(self):
        s = rust_script("mirror", "1.93.0", "arm64")
        tencent = s.index("https://mirrors.cloud.tencent.com/rustup/rustup/rustup-init.sh")
        ustc = s.index("https://mirrors.ustc.edu.cn/rust-static/rustup/rustup-init.sh")
        rsproxy = s.index("https://rsproxy.cn/rustup-init.sh")
        upstream = s.index("https://sh.rustup.rs")
        self.assertLess(tencent, ustc)
        self.assertLess(ustc, rsproxy)
        self.assertLess(rsproxy, upstream)
        self.assertIn("--connect-timeout 15 --max-time 60", s)
        self.assertIn(f"timeout --signal=TERM --kill-after={cloud_staging.RUSTUP_KILL_GRACE_SECS} \"$limit\"", s)
        total_budget = (
            len(cloud_config.RUST_MIRRORS)
            * (cloud_staging.RUSTUP_MIRROR_ATTEMPT_SECS + cloud_staging.RUSTUP_KILL_GRACE_SECS)
            + cloud_staging.RUSTUP_UPSTREAM_ATTEMPT_SECS + cloud_staging.RUSTUP_KILL_GRACE_SECS
        )
        self.assertLessEqual(total_budget, cloud_transport.NETWORK_RETRY_SECS)
        subprocess.run(["sh", "-n"], input=s, text=True, check=True)

    def test_rust_mirror_requires_a_nonempty_file_and_falls_back_upstream(self):
        s = rust_script("mirror", "1.93.0", "arm64")
        curl = s.index('curl -sSfL --connect-timeout 15 --max-time 60 "$1" -o "$2"')
        self.assertLess(curl, s.index('[ -s "$2" ]'))
        self.assertLess(s.index('[ -s "$2" ]'), s.index('sh "$2"'))
        self.assertIn("WARNING (not a stop condition): $url failed or timed out", s)
        self.assertIn("unset RUSTUP_DIST_SERVER RUSTUP_UPDATE_ROOT", s)
        self.assertIn("cand_exports=''", s)
        self.assertIn('env_exports="$cand_exports"', s)
        self.assertNotIn("| sh -s --", s)
        self.assertIn(f"try_rustup https://sh.rustup.rs '' '' {cloud_staging.RUSTUP_UPSTREAM_ATTEMPT_SECS}", s)

    def test_rust_mirror_stall_falls_back_to_upstream_and_records_winning_env(self):
        def run_case(succeed_url):
            with tempfile.TemporaryDirectory(prefix="tlx-rust-stall-") as tmp:
                home = os.path.join(tmp, "home")
                fake_bin = os.path.join(tmp, "bin")
                seen_log = os.path.join(tmp, "seen.log")
                os.makedirs(home)
                os.makedirs(fake_bin)
                curl_path = os.path.join(fake_bin, "curl")
                with open(curl_path, "w") as out:
                    out.write(
                        "#!/bin/sh\n"
                        "url=''; dst=''\n"
                        "while [ $# -gt 0 ]; do\n"
                        "  case \"$1\" in\n"
                        "    -o) dst=\"$2\"; shift 2 ;;\n"
                        "    https://*) url=\"$1\"; shift ;;\n"
                        "    *) shift ;;\n"
                        "  esac\n"
                        "done\n"
                        f"printf '%s|%s|%s\\n' \"$url\" \"${{RUSTUP_DIST_SERVER:-}}\" \"${{RUSTUP_UPDATE_ROOT:-}}\" >> {seen_log}\n"
                        f"if [ \"$url\" = '{succeed_url}' ]; then\n"
                        "  cat > \"$dst\" <<'INSTALLER'\n"
                        "#!/bin/sh\n"
                        "mkdir -p \"$HOME/.cargo/bin\"\n"
                        "cat > \"$HOME/.cargo/bin/rustc\" <<'R'\n"
                        "#!/bin/sh\n"
                        "echo 'rustc 1.93.0 (fake)'\n"
                        "R\n"
                        "chmod +x \"$HOME/.cargo/bin/rustc\"\n"
                        "echo 'export PATH=\"$HOME/.cargo/bin:$PATH\"' > \"$HOME/.cargo/env\"\n"
                        "INSTALLER\n"
                        "  exit 0\n"
                        "fi\n"
                        "case \"$url\" in\n"
                        "  *mirrors.cloud.tencent.com*) sleep 5; exit 0 ;;\n"
                        "  *mirrors.ustc.edu.cn*) : > \"$dst\"; exit 0 ;;\n"
                        "  *) exit 22 ;;\n"
                        "esac\n"
                    )
                os.chmod(curl_path, 0o755)
                with mock.patch.object(cloud_staging, "RUSTUP_MIRROR_ATTEMPT_SECS", 1), \
                     mock.patch.object(cloud_staging, "RUSTUP_UPSTREAM_ATTEMPT_SECS", 10), \
                     mock.patch.object(cloud_staging, "RUSTUP_KILL_GRACE_SECS", 1):
                    script = rust_script("mirror", "1.93.0", "x86_64")
                env = dict(os.environ, HOME=home, PATH=f"{fake_bin}:{os.environ.get('PATH', '')}")
                p = subprocess.run(["sh"], input=script, env=env, capture_output=True, text=True, check=True)
                env_file = open(os.path.join(home, "tlx-env.sh")).read()
                seen = open(seen_log).read().splitlines()
                return p, env_file, seen

        # All 3 mirrors fail (stall, empty file, HTTP error) -> upstream succeeds with clean env.
        p, env_file, seen = run_case("https://sh.rustup.rs")
        self.assertIn("rustc 1.93.0 (fake)", p.stdout)
        self.assertEqual(len(seen), 4)
        self.assertEqual(seen[-1], "https://sh.rustup.rs||")
        self.assertNotIn("RUSTUP_DIST_SERVER", env_file)
        self.assertNotIn("RUSTUP_UPDATE_ROOT", env_file)
        self.assertIn(". ~/.cargo/env", env_file)

        # Mirror 1 stalls -> mirror 2 succeeds and only mirror 2 is recorded in tlx-env.sh.
        p2, env_file2, seen2 = run_case("https://mirrors.ustc.edu.cn/rust-static/rustup/rustup-init.sh")
        self.assertIn("rustc 1.93.0 (fake)", p2.stdout)
        self.assertEqual(len(seen2), 2)
        self.assertIn("export RUSTUP_DIST_SERVER=https://mirrors.ustc.edu.cn/rust-static "
                      "RUSTUP_UPDATE_ROOT=https://mirrors.ustc.edu.cn/rust-static/rustup", env_file2)
        self.assertNotIn("mirrors.cloud.tencent.com", env_file2)

    def test_rust_upstream_and_upload(self):
        self.assertIn("https://sh.rustup.rs", rust_script("upstream", "1.93.0", "x86_64"))
        s = rust_script("upload", "1.93.0", "arm64", "/x/rust-1.93.0-aarch64-unknown-linux-gnu.tar.xz")
        self.assertIn("./rust-1.93.0-aarch64-unknown-linux-gnu/install.sh --prefix=$HOME/rust", s)
        self.assertEqual(cloud_staging.rust_tarball_url("1.93.0", "x86_64"),
                         "https://static.rust-lang.org/dist/rust-1.93.0-x86_64-unknown-linux-gnu.tar.xz")
        with self.assertRaises(cloud_config.InfraError):
            cloud_staging.rust_tarball_url("stable", "arm64")

    def test_cargo_config(self):
        self.assertIsNone(cargo_config("upstream"))
        self.assertIn("replace-with = 'rsproxy-sparse'", cargo_config("mirror"))
        self.assertIn('directory = "/root/vendor"', cargo_config("vendor", "/root/vendor"))


class Bench(unittest.TestCase):
    def test_bench_bin(self):
        self.assertEqual(cloud_receipt.parse_bench_bin("nostats=HEAD:no-stats"), ("nostats", "HEAD", "no-stats"))
        self.assertEqual(cloud_receipt.parse_bench_bin("base=bcd7ede"), ("base", "bcd7ede", ""))
        for bad in ("base", "=HEAD", "a b=HEAD", "x="):
            with self.assertRaises(ValueError):
                cloud_receipt.parse_bench_bin(bad)

    def test_args(self):
        a = cloud_verify.parse_args(["--bench", "run --tlc", "--bench-bin", "b=HEAD~1", "--max-minutes", "150"])
        self.assertEqual((a.bench, a.bench_bins), (["run --tlc"], [("b", "HEAD~1", "")]))
        with self.assertRaises(SystemExit):
            cloud_verify.parse_args(["--bench-bin", "b=HEAD"])

    def test_script(self):
        s = cloud_staging.bench_script("/root", "clang", "aliyun ecs.c8y.4xlarge (z, spot 0.5 CNY/h)",
                                      [("nostats", "a" * 40, "no-stats")], ["table --measure-tlc", "run --tlc"])
        self.assertIn("TLX_BENCH_MACHINE='aliyun ecs.c8y.4xlarge (z, spot 0.5 CNY/h)'", s)
        self.assertIn("rm -f corpus/out/bench-tlc.json", s)
        clippy = "cargo clippy --workspace --release --all-targets -- -D warnings || exit 1"
        self.assertIn(clippy, s)
        head = "cargo build -q --release -p tlx || exit 1"
        self.assertLess(s.index(clippy), s.index(head))
        self.assertLess(s.index(clippy), s.index("python3 -u scripts/bench.py"))
        self.assertIn(f"git worktree add -q -f --detach /root/bench-src/nostats {'a' * 40}", s)
        self.assertIn("cargo build -q --release -p tlx --features no-stats", s)
        self.assertIn('cp "$CARGO_TARGET_DIR/release/tlx" target/bench-bins/nostats/tlx', s)
        self.assertLess(s.index("git worktree add"), s.index(head))
        self.assertLess(s.index(head), s.index("python3 -u scripts/bench.py"))
        self.assertLess(s.index("python3 -u scripts/bench.py table --measure-tlc || rc=1"), s.index("python3 -u scripts/bench.py run --tlc || rc=1"))
        self.assertTrue(s.endswith("exit $rc\n"))

    def test_one_target_dir_is_shared_by_the_tree_and_every_bench_worktree(self):
        s = cloud_staging.bench_script("/home/ubuntu", "clang", "m", [("v0_1_2", "b" * 40, "")],
                                      ["suite --bin target/bench-bins/v0_1_2/tlx"])
        self.assertIn("export CARGO_TARGET_DIR=/home/ubuntu/tlx/target", s)
        self.assertIn('cp "$CARGO_TARGET_DIR/release/tlx" target/bench-bins/v0_1_2/tlx', s)
        self.assertNotIn('cp "$CARGO_TARGET_DIR/release/tlx" target/release/tlx', s)
        self.assertIn("cargo build -q --release -p tlx || exit 1", s)

    def test_the_head_binary_is_built_only_for_a_command_that_runs_it(self):
        build = "cargo build -q --release -p tlx || exit 1"
        skip = cloud_staging.bench_script("/root", "clang", "m", [], ["suite --bin target/bench-bins/v/tlx"],
                                         skip_head_build=True)
        self.assertNotIn(build, skip)
        self.assertNotIn("echo '== cargo build --release'", skip)
        self.assertIn("rm -f target/release/tlx", skip)
        self.assertIn("python3 -u scripts/bench.py suite --bin target/bench-bins/v/tlx || rc=1", skip)
        keep = cloud_staging.bench_script("/root", "clang", "m", [], ["suite --bin target/release/tlx"])
        self.assertIn(build, keep)
        self.assertNotIn("rm -f target/release/tlx", keep)

    def test_the_remote_clippy_runs_only_when_the_local_preflight_did_not_cover_it(self):
        clippy = "cargo clippy --workspace --release --all-targets -- -D warnings || exit 1"
        self.assertIn(clippy, cloud_staging.bench_script("/root", "clang", "m", [], ["run"]))
        self.assertNotIn(clippy, cloud_staging.bench_script("/root", "clang", "m", [], ["run"],
                                                          skip_remote_clippy=True))

    def test_a_command_that_names_its_own_binaries_needs_no_head_binary(self):
        for cmds in (["tlcbase --missing --collect --workers 1,16"],
                     ["suite --bin target/bench-bins/v0_1_2/tlx"],
                     ["suite --bin target/bench-bins/v0_1_2/tlx --base-bin target/bench-bins/base/tlx"],
                     ["ab --bin a=target/bench-bins/a/tlx --bin b=target/bench-bins/b/tlx --models X"],
                     ["disk --bin v0_1_2=target/bench-bins/v0_1_2/tlx --models X"]):
            with self.subTest(cmds=cmds):
                self.assertFalse(cloud_receipt.head_binary_needed(cmds))
        for cmds in ([], ["run --tlc"], ["suite"], ["suite --bin /home/ubuntu/tlx/target/release/tlx"],
                     ["suite --bin target/bench-bins/v/tlx --base-bin target/release/tlx"],
                     ["ab --bin main=target/release/tlx --bin b=target/bench-bins/b/tlx"],
                     ["suite --base-bin target/bench-bins/base/tlx"],
                     ["liveness --before X --before-bin target/bench-bins/b/tlx --after-bin target/bench-bins/a/tlx"],
                     ["liveness --before-bin target/bench-bins/b/tlx --after-bin target/bench-bins/a/tlx"],
                     ["table --measure-tlc"], ["tlcbase --missing", "run --tlc"]):
            with self.subTest(cmds=cmds):
                self.assertTrue(cloud_receipt.head_binary_needed(cmds))

    def test_the_local_clippy_stands_in_for_the_instance_only_on_linux(self):
        self.assertFalse(cloud_preflight.remote_clippy_needed(True, "linux"))
        self.assertTrue(cloud_preflight.remote_clippy_needed(True, "darwin"))
        self.assertTrue(cloud_preflight.remote_clippy_needed(False, "linux"))


class Oracle(unittest.TestCase):
    def test_args(self):
        a = cloud_verify.parse_args(["--oracle", "tlc --source external --tier medium", "--suites", "corpus-ext"])
        self.assertEqual((a.oracle, a.suites), (["tlc --source external --tier medium"], "corpus-ext"))
        with self.assertRaises(SystemExit):
            cloud_verify.parse_args(["--oracle", "tlc", "--bench", "run"])

    def test_script(self):
        s = cloud_staging.oracle_script("/root", ["tlc --source external --tier medium -j 4", "tlc --source external --tier large"])
        self.assertIn("export TLX_CLOUD_HOST=1 TLX_JAVA=$(command -v java)", s)
        self.assertLess(s.index("run 1 tlc --source external --tier medium -j 4 &"),
                        s.index("run 2 tlc --source external --tier large &"))
        self.assertIn('wait "$p" || rc=1', s)
        self.assertTrue(s.endswith("exit $rc\n"))

    def test_external_corpora_are_uploaded(self):
        self.assertIn("--include=/external/***", cloud_config.THIRD_PARTY_FILTER)
        self.assertLess(cloud_config.THIRD_PARTY_FILTER.index("--include=/external/***"), cloud_config.THIRD_PARTY_FILTER.index("--exclude=*"))

    def test_the_declared_trace_inputs_reach_the_cloud_bundle(self):
        from modelcheck import manifest
        if not shutil.which('rsync'):
            self.skipTest('rsync is not installed')
        self.assertTrue(manifest.MODEL_INPUTS, "no declared model inputs to package")
        for model_id, inputs in manifest.MODEL_INPUTS.items():
            self.assertIn(model_id, manifest.ROOT_RELATIVE_MODELS)
            for name in inputs:
                with tempfile.TemporaryDirectory() as base:
                    src, dst = os.path.join(base, 'src'), os.path.join(base, 'dst')
                    staged = os.path.join(src, 'Examples', *name.split('/'))
                    os.makedirs(os.path.dirname(staged))
                    with open(staged, 'w') as stream:
                        stream.write('{"N": 1}\n')
                    with open(os.path.join(src, 'tla2tools.jar'), 'w') as stream:
                        stream.write('x')
                    p = subprocess.run(['rsync', '-ni', '-a', *cloud_config.THIRD_PARTY_FILTER, src + '/', dst + '/'],
                                       capture_output=True, text=True)
                    self.assertEqual(p.returncode, 0, p.stderr)
                    self.assertIn(os.path.join('Examples', *name.split('/')), p.stdout)
                    self.assertNotIn('tla2tools.jar', p.stdout)


class FakeMachine:
    """A machine double for the result transfers: records every invocation's
    complete argv, executable included (HARNESS-22), and answers with the exit
    codes or exceptions in `answers` (the last entry repeats)."""

    dead_at = None          # a copy's retry budget counts down to the dead-man's switch

    def __init__(self, *answers):
        self.answers, self.calls = list(answers), []

    def ssh_transport(self):
        return "ssh -i /key"

    def remote(self, path):
        return "root@192.0.2.1:" + path

    def run(self, cmd, **kw):
        self.calls.append((list(cmd), kw))
        answer = self.answers.pop(0) if len(self.answers) > 1 else self.answers[0]
        if isinstance(answer, BaseException):
            raise answer
        return mock.Mock(returncode=answer, stdout=b"", stderr=b"")

    def args(self, i):
        return self.calls[i][0]


class FakeProvider:
    """A provider double for the terminate path: `terminate` answers from
    `outcomes` (the last entry repeats), raising an outcome that is an
    exception."""

    def __init__(self, *outcomes, hint="tccli cvm TerminateInstances ..."):
        self.outcomes, self.calls, self.hint = list(outcomes), 0, hint

    def terminate_hint(self, m):
        return self.hint

    def terminate(self, m):
        self.calls += 1
        out = self.outcomes.pop(0) if len(self.outcomes) > 1 else self.outcomes[0]
        if isinstance(out, BaseException):
            raise out
        return out


class StopAfter:
    """A `threading.Event`-shaped stop flag: reports "not stopped" N times,
    then stopped."""

    def __init__(self, n):
        self.n, self.calls = n, 0

    def wait(self, secs):
        self.calls += 1
        return self.calls > self.n


class CopyingMachine(FakeMachine):
    """A FakeMachine that leaves a file in the rsync destination on success, so
    a test can see what a (partial) local copy holds."""

    def run(self, cmd, **kw):
        p = super().run(cmd, **kw)
        if p.returncode == 0:
            dest = cmd[-1]
            d = dest if dest.endswith("/") else os.path.dirname(dest)
            os.makedirs(d, exist_ok=True)
            with open(os.path.join(d, "arrived"), "w", encoding="utf-8") as f:
                f.write("x")
        return p


class ResultTransferReceipt(unittest.TestCase):
    """HARNESS-06: a run's final, required copy of a result must fail loud -
    bounded retries, then an infra error - so a transfer that never completed
    cannot yield a success receipt. The periodic best-effort copies and the
    optional TLC -workers N cache stay quiet (CODE-23 keeps the repair in the
    transfer helper, not mixed into the callers' control flow).

    The retry delay is patched as a decorator (never `patch(...).start()`,
    which returns the replacement mock: keeping that instead of the patcher
    left the global `time.sleep` mocked for every later test module)."""

    @mock.patch.object(time, "sleep")
    def test_required_transfer_recovers_on_a_later_attempt(self, sleep):
        m = FakeMachine(23, 0, 0, 0)
        with tempfile.TemporaryDirectory() as d:
            cloud_staging.fetch_bench_results(m, d)
            self.assertEqual(m.args(0), ["rsync", "-az", "-e", "ssh -i /key",
                                         "root@192.0.2.1:tlx/bench/", os.path.join(d, "bench") + "/"])
        self.assertEqual(len(m.calls), 4)  # bench/ twice, the cache, bench.out
        self.assertEqual(sleep.call_count, 1)

    def test_the_argv_double_keeps_the_executable_and_every_argument(self):
        # HARNESS-22: the production assertion below is only meaningful because
        # the double records argv[0] and the arguments in order.
        m = FakeMachine(0)
        m.run(["rsync", "-az"], check=False)
        self.assertEqual(m.calls[0], (["rsync", "-az"], {"check": False}))

    @mock.patch.object(time, "sleep")
    def test_required_transfer_exhaustion_is_an_infra_error(self, sleep):
        m = FakeMachine(23)
        with tempfile.TemporaryDirectory() as d:
            with mock.patch.object(time, "monotonic", FakeClock(100.0)):
                with self.assertRaises(cloud_config.InfraError) as raised:
                    cloud_staging.fetch_bench_results(m, d)
        self.assertEqual(raised.exception.code, cloud_config.INFRA_FAIL)
        self.assertNotEqual(raised.exception.code, 0)
        self.assertIn("still failing after", str(raised.exception))
        self.assertIn("required transfer failed:", str(raised.exception))
        self.assertIn("rsync exit 23", str(raised.exception))
        self.assertEqual(len(m.calls), sleep.call_count + 1)
        self.assertGreaterEqual(len(m.calls), 3)
        self.assertLessEqual(len(m.calls), cloud_transport.RESULT_TRANSFER_RETRY_SECS // 100 + 4)
        self.assertEqual(m.args(0)[0], "rsync")

    def test_optional_bench_tlc_cache_missing_is_not_a_failure(self):
        m = FakeMachine(0, 23, 0)
        with tempfile.TemporaryDirectory() as d:
            cloud_staging.fetch_bench_results(m, d)
        self.assertEqual(len(m.calls), 3)
        self.assertTrue(m.args(1)[-2].endswith("corpus/out/bench-tlc.json"))
        self.assertIs(m.calls[1][1].get("check"), False)  # optional: never checked

    def test_best_effort_periodic_copies_never_raise(self):
        m = FakeMachine(23)
        with tempfile.TemporaryDirectory() as d:
            cloud_staging.fetch_bench_results(m, d, quiet=True)
            cloud_staging.fetch_oracle_results(m, os.path.join(d, "oracle"), quiet=True)
        self.assertEqual(len(m.calls), 5)  # bench/ + cache + bench.out + oracle files + oracle.out
        self.assertTrue(all(c[1].get("check") is False for c in m.calls))

    @mock.patch.object(time, "sleep")
    def test_oracle_required_transfers_are_strict(self, sleep):
        m = FakeMachine(0, 23)  # tlc*.json ok, verify.out -> oracle.out always fails
        with tempfile.TemporaryDirectory() as d:
            with mock.patch.object(time, "monotonic", FakeClock(100.0)):
                with self.assertRaises(cloud_config.InfraError):
                    cloud_staging.fetch_oracle_results(m, os.path.join(d, "oracle"))
        self.assertIn("--include=" + cloud_config.ORACLE_FILES, m.args(0))
        self.assertEqual(len(m.calls), 1 + sleep.call_count + 1)  # + the failed oracle-files copy

    def test_an_interrupted_required_transfer_is_not_retried(self):
        for interrupt in (KeyboardInterrupt(), cloud_config.Interrupted("signal 15")):
            with self.subTest(interrupt=type(interrupt).__name__):
                m = FakeMachine(interrupt)
                with tempfile.TemporaryDirectory() as d:
                    with self.assertRaises(type(interrupt)):
                        cloud_staging.fetch_bench_results(m, d)
                self.assertEqual(len(m.calls), 1)

    def test_a_failed_required_receipt_cannot_exit_zero(self):
        # The required fetch raises inside cloud_verify.run; main()'s CloudStop
        # handler turns it into the infra exit code, never 0 (HARNESS-06).
        failure = cloud_config.InfraError("required transfer failed after 3 attempts: bench results (rsync exit 23)")
        with mock.patch.object(cloud_verify, "run", side_effect=failure), \
             mock.patch.object(sys, "argv", ["cloud_verify.py", "--quick"]), \
             mock.patch.object(cloud_verify, "log"):
            rc = cloud_verify.main()
        self.assertEqual(rc, cloud_config.INFRA_FAIL)
        self.assertNotEqual(rc, 0)


class BenchCombinationRefusal(unittest.TestCase):
    """bench mode runs bench.py instead of verify.py, so a verify.py option in
    the same call was silently dropped (2026-10-08: a requested build suite
    never ran). Refused before the launch, with a passing control each."""

    def test_suites_with_bench_is_refused_in_either_order(self):
        for argv in (["--suites", "build,corpus-compile", "--bench", "run --tlc"],
                     ["--bench", "run --tlc", "--suites", "build,corpus-compile"]):
            with self.subTest(argv=argv):
                with self.assertRaises(SystemExit) as raised:
                    cloud_verify.parse_args(argv)
                self.assertEqual(raised.exception.code, 2)  # argparse refusal

    def test_each_option_alone_still_parses(self):
        self.assertEqual(cloud_verify.parse_args(["--suites", "build"]).suites, "build")
        self.assertEqual(cloud_verify.parse_args(["--bench", "run --tlc"]).bench, ["run --tlc"])
        for argv in (["--oracle", "tlc", "--bench", "run"],):
            with self.subTest(argv=argv):
                with self.assertRaises(SystemExit):
                    cloud_verify.parse_args(argv)
        self.assertEqual(cloud_verify.parse_args(["--then", "--suites x", "--bench", "run"]).then, ["--suites x"])


class FullGateMarker(unittest.TestCase):
    """Only a full-scope merge_gate marker over exactly this checked-out tree
    may stand in for the local Clippy the preflight would otherwise run: the
    full gate ran release Clippy with warnings denied, a narrower one did not."""

    def setUp(self):
        self.dir = tempfile.TemporaryDirectory()
        self.addCleanup(self.dir.cleanup)

    def fake_git(self, **values):
        def git(*args, **kw):
            key = " ".join(args)
            if key not in values:
                raise AssertionError(f"unexpected git call {key!r}")
            return values[key]
        return git

    def write_marker(self, **over):
        marker = {"version": 1, "tree": "t" * 12, "head": "h" * 12, "scope": "full", "quick": False}
        marker.update(over)
        with open(os.path.join(self.dir.name, "tlx-merge-gate"), "w", encoding="utf-8") as f:
            json.dump(marker, f)
        return marker

    def read_marker(self, **over):
        self.write_marker(**over)
        with mock.patch.object(cloud_preflight, "git", side_effect=self.fake_git(**{
                "rev-parse --git-path tlx-merge-gate": "tlx-merge-gate",
                "write-tree": "t" * 12, "rev-parse HEAD": "h" * 12})), \
             mock.patch.object(cloud_preflight, "clean_worktree", return_value=True):
            return cloud_preflight.full_gate_marker(self.dir.name)

    def test_a_full_scope_marker_of_this_tree_is_accepted(self):
        marker = self.write_marker()
        self.assertEqual(self.read_marker(), marker)

    def test_a_narrower_scope_says_nothing_about_clippy(self):
        self.assertIsNone(self.read_marker(scope="scripts"))
        self.assertIsNone(self.read_marker(scope="docs"))

    def test_a_stale_tree_head_or_dirty_worktree_is_refused(self):
        self.assertIsNone(self.read_marker(tree="x" * 12))
        self.assertIsNone(self.read_marker(head="x" * 12))
        self.assertIsNone(self.read_marker(version=2))
        self.write_marker()
        with mock.patch.object(cloud_preflight, "clean_worktree", return_value=False):
            with mock.patch.object(cloud_preflight, "git", side_effect=self.fake_git(**{
                    "rev-parse --git-path tlx-merge-gate": "tlx-merge-gate",
                    "write-tree": "t" * 12, "rev-parse HEAD": "h" * 12})):
                self.assertIsNone(cloud_preflight.full_gate_marker(self.dir.name))

    def test_no_marker_at_all_is_not_a_crash(self):
        with mock.patch.object(cloud_preflight, "clean_worktree", return_value=True):
            self.assertIsNone(cloud_preflight.full_gate_marker(self.dir.name))


class ClippyPreflight(unittest.TestCase):
    """A launch the remote build suite would reject on Clippy is refused here,
    before an instance is paid for (2026-10-08: items_after_test_module was
    rejected on the instance only). A check that cannot run locally is skipped,
    never turned into a false refusal (HARNESS-08)."""

    def setUp(self):
        self.dir = tempfile.TemporaryDirectory()
        self.addCleanup(self.dir.cleanup)
        self.root = self.dir.name

    def manifest(self, text="[workspace]\nmembers = []\n\n[workspace.lints.clippy]\n"):
        with open(os.path.join(self.root, "Cargo.toml"), "w", encoding="utf-8") as f:
            f.write(text)

    @staticmethod
    def fail_if_run(argv, **kw):  # a runner double that proves the command was not run
        raise AssertionError(f"the local Clippy must not run here: {argv}")

    def test_this_repository_declares_workspace_lints(self):
        self.assertTrue(cloud_preflight.workspace_lints())

    def test_a_failing_command_refuses_with_its_whole_argv(self):
        self.manifest()
        seen = []

        def runner(argv, **kw):
            seen.append((argv, kw))
            return 101

        with mock.patch.object(shutil, "which", return_value="/usr/bin/cargo"):
            ok, note, ran = cloud_preflight.clippy_preflight(self.root, runner=runner, marker={})
        self.assertFalse(ok)
        self.assertFalse(ran)
        self.assertIn("prelaunch clippy failed (exit 101)", note)
        self.assertIn("would refuse this tree", note)
        self.assertEqual(seen, [(["/usr/bin/cargo", "clippy", "--workspace", "--release", "--all-targets",
                                  "-j", "3", "--", "-D", "warnings"], {"cwd": self.root})])

    def test_a_clean_command_is_the_passing_control(self):
        self.manifest()
        with mock.patch.object(shutil, "which", return_value="/usr/bin/cargo"):
            ok, note, ran = cloud_preflight.clippy_preflight(self.root, runner=lambda argv, **kw: 0, marker={})
        self.assertTrue(ok)
        self.assertTrue(ran)
        self.assertEqual(note, "prelaunch clippy passed")

    def test_a_full_scope_marker_skips_the_command(self):
        self.manifest()
        marker = {"version": 1, "scope": "full", "tree": "t" * 12, "head": "h" * 12}
        ok, note, ran = cloud_preflight.clippy_preflight(self.root, marker=marker, runner=self.fail_if_run)
        self.assertTrue(ok)
        self.assertTrue(ran)          # the marker records that this exact tree was linted
        self.assertIn("merge_gate marker covers tree", note)

    def test_a_revision_without_workspace_lints_is_skipped(self):
        self.manifest("[workspace]\nmembers = []\n")
        ok, note, ran = cloud_preflight.clippy_preflight(self.root, runner=self.fail_if_run)
        self.assertTrue(ok)
        self.assertFalse(ran)
        self.assertIn("no [workspace.lints]", note)

    def test_a_machine_without_local_cargo_is_skipped_not_refused(self):
        self.manifest()
        with mock.patch.object(shutil, "which", return_value=None):
            ok, note, ran = cloud_preflight.clippy_preflight(self.root)
        self.assertTrue(ok)
        self.assertFalse(ran)
        self.assertIn("no local cargo", note)

    def test_a_launch_of_another_revision_is_skipped(self):
        self.manifest()
        with mock.patch.object(cloud_preflight, "git", return_value="h" * 12):
            ok, note, ran = cloud_preflight.clippy_preflight(self.root, rev="a" * 12, runner=self.fail_if_run)
        self.assertTrue(ok)
        self.assertFalse(ran)
        self.assertIn("is not this worktree's HEAD", note)

    def test_a_dry_run_skips_the_expensive_check(self):
        self.manifest()
        ok, note, ran = cloud_preflight.clippy_preflight(self.root, dry_run=True, runner=self.fail_if_run)
        self.assertTrue(ok)
        self.assertFalse(ran)
        self.assertIn("dry run provisions nothing", note)


class ReleasePreflight(unittest.TestCase):
    """The one release build a bench launch pays for locally, before anything is
    provisioned (2026-10-10: the bench smoke's own freshness guard builds but
    ignores the build's exit status, so a failed build after a crates-touching
    merge read as "still older than crates/..." and the attempt was wasted)."""

    BIN = "/nonexistent/target/release/tlx"

    def test_a_missing_binary_is_built_instead_of_refused(self):
        state, seen = {"missing": True}, []

        def build(argv):
            seen.append(argv)
            state["missing"] = False        # the build produced the binary
            return 0

        ok, note = cloud_preflight.release_preflight(build=build, binary=self.BIN,
                                                  stale=lambda b: b if state["missing"] else None)
        self.assertTrue(ok)
        self.assertEqual(note, "prelaunch build ok")
        self.assertEqual([1 for argv in seen], [1])
        self.assertTrue(seen[0][0].endswith("cargo"))
        self.assertEqual(seen[0][1:], ["build", "--release", "-p", "tlx"])

    def test_a_failing_build_refuses_naming_the_build_not_the_stale_file(self):
        ok, note = cloud_preflight.release_preflight(build=lambda argv: 101, binary=self.BIN,
                                                  stale=lambda b: "crates/tlx-eval/src/lib.rs")
        self.assertFalse(ok)
        self.assertIn("the release build failed (exit 101)", note)
        self.assertIn("nothing was provisioned", note)
        self.assertNotIn("still older than", note)

    def test_a_build_that_does_not_cover_the_file_refuses_with_that_file(self):
        ok, note = cloud_preflight.release_preflight(build=lambda argv: 0, binary=self.BIN,
                                                  stale=lambda b: "crates/tlx-native/src/tlx_abi.h")
        self.assertFalse(ok)
        self.assertIn("still older than crates/tlx-native/src/tlx_abi.h", note)
        self.assertIn("cargo does not track that file", note)

    def test_an_up_to_date_binary_is_not_built(self):
        def fail_if_run(argv):
            raise AssertionError(f"no build may run here: {argv}")
        ok, note = cloud_preflight.release_preflight(build=fail_if_run, binary=self.BIN, stale=lambda b: None)
        self.assertTrue(ok)
        self.assertIn("up to date", note)

    def test_a_dry_run_builds_nothing(self):
        def fail_if_run(argv):
            raise AssertionError(f"a dry run must not build: {argv}")
        ok, note = cloud_preflight.release_preflight(build=fail_if_run, dry_run=True, binary=self.BIN,
                                                  stale=lambda b: "crates/x.rs")
        self.assertTrue(ok)
        self.assertIn("dry run provisions nothing", note)


class ReleasePreflightLaunchRefusal(unittest.TestCase):
    """A tree that cannot build is refused before the provider is asked for
    offers, so nothing is provisioned and no quota is spent."""

    def test_a_failing_release_build_refuses_the_launch_before_the_provider(self):
        a = cloud_verify.parse_args(["--quick", "--provider", "tencent", "--bench", "run --tlc"])
        provider = mock.MagicMock()
        with mock.patch.object(cloud_verify, "current_owner", return_value="c-h02"), \
             mock.patch.object(cloud_verify, "LaunchLedger") as ledger, \
             mock.patch.object(cloud_verify, "clippy_preflight", return_value=(True, "ok", True)), \
             mock.patch.object(cloud_verify, "release_preflight",
                               return_value=(False, "the release build failed (exit 101)")) as preflight, \
             mock.patch.object(cloud_verify, "make_provider", return_value=provider):
            with self.assertRaises(cloud_config.CloudStop) as raised:
                cloud_verify.run_checked(a, cloud_verify.Cancel())
        self.assertEqual(raised.exception.code, 23)
        self.assertIn("the release build failed (exit 101)", str(raised.exception))
        preflight.assert_called_once()
        provider.offers.assert_not_called()          # no API call, no offer, no quota


class ClippyLaunchRefusal(unittest.TestCase):
    """The refusal happens before the provider is asked for offers or an
    instance, so a lint error costs no API call and no quota."""

    def test_a_failing_preflight_refuses_the_launch(self):
        a = cloud_verify.parse_args(["--quick", "--provider", "tencent"])
        provider = mock.MagicMock()
        with mock.patch.object(cloud_verify, "current_owner", return_value="c-d20"), \
             mock.patch.object(cloud_verify, "LaunchLedger") as ledger, \
             mock.patch.object(cloud_verify, "clippy_preflight",
                               return_value=(False, "clippy: items_after_test_module", False)) as preflight, \
             mock.patch.object(cloud_verify, "make_provider", return_value=provider), \
             mock.patch.object(cloud_verify, "log"):
            ledger.return_value.locked.return_value.__enter__.return_value = []
            ledger.return_value.launch_report.return_value = "owner c-d20: 0 launch(es) in 12 h"
            with self.assertRaises(cloud_verify.CloudStop) as raised:
                cloud_verify.run(a)
        self.assertEqual(raised.exception.code, 23)
        self.assertIn("prelaunch clippy refused: clippy: items_after_test_module", str(raised.exception))
        preflight.assert_called_once()
        self.assertEqual(preflight.call_args.kwargs["rev"], cloud_verify.git("rev-parse", "HEAD"))
        self.assertFalse(preflight.call_args.kwargs["dry_run"])
        provider.launch.assert_not_called()
        provider.offers.assert_not_called()


class NetworkRetry(unittest.TestCase):
    """A transient network failure (the 2026-10-08 DNS outage) is retried with
    bounded backoff, then reported as an infra error, instead of discarding a
    finished run or leaving a billed instance (HARNESS-06, HARNESS-09)."""

    def test_transient_failures_are_recognised_by_type_and_by_text(self):
        self.assertTrue(cloud_transport.is_network_error(socket.gaierror("Name or service not known")))
        self.assertTrue(cloud_transport.is_network_error(ConnectionRefusedError("refused")))
        self.assertTrue(cloud_transport.is_network_error(TimeoutError("read timed out")))
        self.assertTrue(cloud_transport.is_network_error(
            Exception("code:CliError message:Name resolution error ... cvm.tencentcloudapi.com")))
        self.assertFalse(cloud_transport.is_network_error(ValueError("invalid parameter")))
        self.assertFalse(cloud_transport.is_network_error(cloud_config.InfraError("terminate refused")))

    @mock.patch.object(time, "sleep")
    def test_it_recovers_after_transient_failures(self, sleep):
        calls = []

        def fn():
            calls.append(1)
            if len(calls) < 3:
                raise socket.gaierror("Temporary failure in name resolution")
            return "listed"

        self.assertEqual(cloud_transport.retry_network(fn, "list instances", monotonic=FakeClock(1.0)), "listed")
        self.assertEqual(len(calls), 3)
        self.assertEqual(sleep.call_count, 2)

    @mock.patch.object(time, "sleep")
    def test_exhaustion_is_a_bounded_infra_error(self, sleep):
        def fn():
            raise socket.gaierror("Name resolution error")

        with self.assertRaises(cloud_config.InfraError) as raised:
            cloud_transport.retry_network(fn, "fetch results", monotonic=FakeClock(50.0))
        self.assertIn("still failing after", str(raised.exception))
        self.assertIn("Name resolution error", str(raised.exception))
        self.assertGreaterEqual(sleep.call_count, 3)
        self.assertLessEqual(sleep.call_count, 12)  # bounded, not endless

    def test_a_non_network_error_is_not_retried(self):
        calls = []

        def fn():
            calls.append(1)
            raise ValueError("invalid parameter")

        with self.assertRaises(ValueError):
            cloud_transport.retry_network(fn, "x")
        self.assertEqual(len(calls), 1)

    def test_an_interrupt_is_not_retried_and_is_not_wrapped(self):
        def fn():
            raise cloud_config.Interrupted("signal 15")

        with self.assertRaises(cloud_config.Interrupted):
            cloud_transport.retry_network(fn, "x")

    def test_the_deadline_reserves_time_to_terminate_before_the_switch(self):
        clock = FakeClock(0.0)  # a stopped clock, so only the offsets differ
        self.assertEqual(cloud_transport.network_deadline(300.0, reserve=120, budget=600,
                                                       now=lambda: 0.0, monotonic=clock), 180.0)
        self.assertEqual(cloud_transport.network_deadline(100000.0, budget=600,
                                                       now=lambda: 0.0, monotonic=clock), 600.0)
        self.assertEqual(cloud_transport.network_deadline(100.0, reserve=120, budget=600,
                                                       now=lambda: 0.0, monotonic=clock), 0.0)


class BoundedRetry(testkit.GuardedTestCase):
    """``retry_bounded`` is the one shared bounded-retry loop: it takes an
    injectable clock and sleep (through ``RetryClock``), so every loop migrated
    onto it runs to completion in a test without waiting for real time. One
    harness test once backed off for about ten minutes and had to be killed
    (2026-10-08 step-back); the injection above makes that impossible."""

    def test_a_passing_attempt_returns_without_sleeping(self):
        clock = testkit.FakeClock()
        result = cloud_transport.retry_bounded(lambda: "ok", "unit", retry=lambda r: False,
                                            clock=cloud_transport.RetryClock(clock, clock.sleep))
        self.assertEqual(result, "ok")
        self.assertEqual(clock.sleeps, [])

    def test_tries_bounds_the_attempts_and_sleeps_between_them_only(self):
        clock = testkit.FakeClock()
        attempts = []

        def attempt():
            attempts.append(clock())
            return "still failing"

        result = cloud_transport.retry_bounded(attempt, "unit", retry=lambda r: True, tries=3,
                                            gap=5, clock=cloud_transport.RetryClock(clock, clock.sleep))
        self.assertEqual(result, "still failing")
        self.assertEqual(len(attempts), 3)  # not a fourth attempt after the bound
        self.assertEqual(clock.sleeps, [5, 5])  # slept between attempts, never after the last

    def test_until_releases_the_loop_once_the_clock_passes_it(self):
        clock = testkit.FakeClock()
        cloud_transport.retry_bounded(lambda: "x", "unit", retry=lambda r: True, until=12.0,
                                   gap=5, clock=cloud_transport.RetryClock(clock, clock.sleep))
        self.assertEqual(clock.sleeps, [5, 5, 5])

    def test_an_already_expired_until_runs_no_attempt(self):
        clock = testkit.FakeClock(100.0)
        calls = []
        result = cloud_transport.retry_bounded(lambda: calls.append(1), "unit", retry=lambda r: True,
                                            until=50.0, clock=cloud_transport.RetryClock(clock, clock.sleep))
        self.assertIsNone(result)
        self.assertEqual(calls, [])

    def test_a_callable_gap_gets_the_attempt_number(self):
        clock = testkit.FakeClock()
        cloud_transport.retry_bounded(lambda: "x", "unit", retry=lambda r: True, tries=3,
                                   gap=lambda attempt_no: attempt_no,
                                   clock=cloud_transport.RetryClock(clock, clock.sleep))
        self.assertEqual(clock.sleeps, [1, 2])

    def test_on_retry_reports_each_repeat(self):
        seen = []
        clock = testkit.FakeClock()
        cloud_transport.retry_bounded(lambda: "x", "unit", retry=lambda r: True, tries=3, gap=1,
                                   clock=cloud_transport.RetryClock(clock, clock.sleep),
                                   on_retry=lambda attempt_no, result: seen.append((attempt_no, result)))
        self.assertEqual(seen, [(1, "x"), (2, "x")])

    def test_the_clock_is_built_from_the_sleep_and_monotonic_keywords(self):
        result, clock = testkit.with_fake_time(cloud_transport.retry_bounded, lambda: "x", "unit",
                                               retry=lambda r: True, tries=2, gap=4)
        self.assertEqual(result, "x")
        self.assertEqual(clock.sleeps, [4])


class MigratedRetryLoops(testkit.GuardedTestCase):
    """The loops moved onto ``retry_bounded`` take an injectable clock, so their
    backoff is asserted instead of waited for. Before the fix each read
    ``time.time``/``time.sleep`` (or ``time.monotonic``) directly and this
    injection failed with ``TypeError: unexpected keyword argument``."""

    def test_wait_ssh_polls_the_provider_ports_without_real_waiting(self):
        provider = mock.Mock(ssh_ports=[22, 2222])
        m = cloud_transport.Machine(provider, Offer(1, "region", "zone", "type", 16))
        m.ip = "203.0.113.7"
        down = mock.Mock(returncode=255, stdout="")
        up = mock.Mock(returncode=0, stdout="203.0.113.7 55555 22\n")
        m.run = mock.Mock(side_effect=[down, down, up])
        clock = testkit.FakeClock()
        with mock.patch.object(cloud_transport, "log"):
            m.wait_ssh(timeout=100, monotonic=clock, sleep=clock.sleep)
        self.assertEqual(m.port, 22)
        self.assertEqual(m.run.call_count, 3)
        self.assertEqual(clock.sleeps, [3])  # one gap between the two probe rounds

    def test_run_remote_verify_reconnects_without_real_waiting(self):
        m = mock.Mock(dead_at=5000.0, env={})
        m.ssh_cmd.return_value = ["ssh", "host"]
        m.ssh.side_effect = [mock.Mock(), mock.Mock(returncode=0, stdout=""), mock.Mock(returncode=0, stdout="0\n")]
        clock = testkit.FakeClock()
        with mock.patch.object(cloud_staging, "subprocess") as subprocess_mod, \
             mock.patch.object(cloud_staging, "log"), mock.patch.object(cloud_staging, "warning"):
            subprocess_mod.PIPE = object()
            subprocess_mod.Popen.return_value.stdout = iter([])
            code, logdir = cloud_staging.run_remote_verify(m, ["python3", "verify.py", "--release"],
                                                          now=clock, sleep=clock.sleep)
        self.assertEqual((code, logdir), (0, None))
        self.assertEqual(m.ssh_cmd.call_count, 2)  # two streaming attempts
        self.assertEqual(clock.sleeps, [5])  # the reconnect gap, never slept for real

    def test_a_dropped_stream_that_carried_the_job_forward_never_abandons_the_lane(self):
        m = mock.Mock(dead_at=200_000.0, env={})
        m.ssh_cmd.return_value = ["ssh", "host"]
        m.ssh.side_effect = [mock.Mock()] + [mock.Mock(returncode=0, stdout="")] * 25 + \
            [mock.Mock(returncode=0, stdout="0\n")]
        clock = testkit.FakeClock()
        def stream():
            clock.advance(300)  # the stream lived five minutes before it dropped
            yield "  | still working\n"
        with mock.patch.object(cloud_staging, "subprocess") as subprocess_mod, \
             mock.patch.object(cloud_staging, "log"), mock.patch.object(cloud_staging, "warning"):
            subprocess_mod.PIPE = object()
            subprocess_mod.Popen.side_effect = lambda *a, **k: mock.Mock(stdout=stream())
            code, logdir = cloud_staging.run_remote_verify(m, ["python3", "verify.py", "--release"],
                                                          now=clock, sleep=clock.sleep)
        self.assertEqual((code, logdir), (0, None))
        self.assertEqual(len(clock.sleeps), 25)  # every reconnect happened, none aborted

    def test_a_stream_without_progress_stops_at_the_fetch_reserve(self):
        m = mock.Mock(dead_at=500.0, env={}, access=None, id="fixture-instance")
        m.ssh_cmd.return_value = ["ssh", "host"]
        m.ssh.return_value = mock.Mock(returncode=0, stdout="")
        clock = testkit.FakeClock()
        with mock.patch.object(cloud_staging, "subprocess") as subprocess_mod, \
             mock.patch.object(cloud_staging, "log"), mock.patch.object(cloud_staging, "warning"):
            subprocess_mod.PIPE = object()
            subprocess_mod.Popen.return_value.stdout = iter([])
            with self.assertRaises(cloud_config.InfraError) as raised:
                cloud_staging.run_remote_verify(m, ["python3", "verify.py", "--release"],
                                               now=clock, sleep=clock.sleep)
        self.assertIn("final result fetch", str(raised.exception))
        self.assertEqual(clock(), m.dead_at - cloud_staging.FETCH_MARGIN_SECS)
        self.assertGreater(len(clock.sleeps), 20)


class TerminateUntilGone(unittest.TestCase):
    """Cleanup keeps retrying list+terminate through a local outage and prints
    an explicit LEFTOVER line instead of leaving a billed instance silently
    (HARNESS-09)."""

    @mock.patch.object(time, "sleep")
    def test_a_network_failure_is_retried_until_the_instance_is_gone(self, sleep):
        p = FakeProvider(ConnectionError("Name resolution error"), True)
        m = mock.Mock(id="ins-1", region="ap-guangzhou")
        self.assertTrue(cloud_transport.terminate_until_gone(p, m, monotonic=FakeClock(1.0)))
        self.assertEqual(p.calls, 2)

    @mock.patch.object(time, "sleep")
    def test_a_persistent_network_failure_prints_a_leftover_line(self, sleep):
        p = FakeProvider(socket.gaierror("no such host"), hint="tccli cvm TerminateInstances --region ap-beijing")
        m = mock.Mock(id="ins-2", region="ap-beijing")
        out = io.StringIO()
        with contextlib.redirect_stdout(out):
            self.assertFalse(cloud_transport.terminate_until_gone(p, m, monotonic=FakeClock(100.0)))
        self.assertIn("LEFTOVER INSTANCE ins-2 ap-beijing: terminate with", out.getvalue())
        self.assertIn("tccli cvm TerminateInstances", out.getvalue())
        self.assertGreaterEqual(p.calls, 2)

    @mock.patch.object(time, "sleep")
    def test_a_refusal_that_cannot_terminate_is_left_over(self, sleep):
        p = FakeProvider(False)
        m = mock.Mock(id="ins-3", region="ap-shanghai")
        out = io.StringIO()
        with contextlib.redirect_stdout(out):
            self.assertFalse(cloud_transport.terminate_until_gone(p, m, monotonic=FakeClock(100.0)))
        self.assertIn("LEFTOVER INSTANCE ins-3", out.getvalue())

    def test_a_non_network_error_is_raised(self):
        p = FakeProvider(cloud_config.InfraError("TerminateInstances refused: fatal"))
        m = mock.Mock(id="ins-4", region="ap-guangzhou")
        with self.assertRaises(cloud_config.InfraError):
            cloud_transport.terminate_until_gone(p, m)


class PeriodicFetch(unittest.TestCase):
    """While a pass runs, a periodic best-effort copy lands the completed
    artifacts in the same local target directory, so an outage that kills the
    final fetch still leaves what already arrived (2026-10-08)."""

    def test_the_copy_cadence_survives_a_network_outage(self):
        with tempfile.TemporaryDirectory() as d:
            m = CopyingMachine(0, ConnectionError("Name resolution error"), 0)
            stop = StopAfter(3)
            cloud_remote.periodic_fetch(stop, lambda: cloud_staging.fetch_results(m, "remote-logs", d, quiet=True))
            self.assertEqual(stop.calls, 4)     # three copies, then stopped
            self.assertEqual(len(m.calls), 6)   # 3 copies x (log directory + run output)
            self.assertTrue(os.path.exists(os.path.join(d, "arrived")))

    def test_a_periodic_copy_never_raises_on_a_failed_transfer(self):
        m = FakeMachine(23)
        with tempfile.TemporaryDirectory() as d:
            cloud_staging.fetch_results(m, "remote-logs", d, quiet=True)  # nonzero rsync exit: ignored
            cloud_staging.fetch_oracle_results(m, os.path.join(d, "oracle"), quiet=True)
        self.assertEqual(len(m.calls), 4)  # logdir + output + oracle files + oracle.out
        self.assertTrue(all(c[1].get("check") is False for c in m.calls))

class FetchReceipt(unittest.TestCase):
    """The receipt records the wall-clock cutoff of the last successful result
    transfer, so a partial local copy says up to when it is complete
    (HARNESS-06)."""

    def test_the_stamp_is_utc_and_none_without_a_fetch(self):
        self.assertIsNone(cloud_receipt.fetch_stamp(None))
        self.assertIsNone(cloud_receipt.fetch_stamp(0))
        self.assertEqual(cloud_receipt.fetch_stamp(1.0), "1970-01-01T00:00:01Z")


class CloudReceipt(unittest.TestCase):
    """HARNESS-06: a launch leaves the receipt its results are bound to, whether
    or not a machine came up and whether the run succeeded, so a consumer of the
    results never has to guess which invocation produced them."""

    def args(self, **over):
        a = mock.Mock(provider="tencent", arch="arm64", env={}, then=[], oracle=None,
                      bench=["suite --sizes small"])
        for k, v in over.items():
            setattr(a, k, v)
        return a

    def machine(self):
        m = mock.Mock(id="ins-1")
        m.wall.return_value, m.cost.return_value = 100.0, 1.5
        m.offer = Offer(price=0.5, region="ap-shanghai", zone="ap-shanghai-2", itype="SA5.MEDIUM4", vcpus=2, market="spot")
        return m

    def test_a_launched_receipt_binds_the_revision_the_bins_and_the_exit(self):
        r = cloud_receipt.cloud_receipt(self.args(), "a" * 40, 0, phases={"boot": 1.0, "bench": 2.0},
                                       rust="1.90", crates="/c", machine=self.machine(),
                                       bins=[("base", "b" * 40, "")], then_results=[], fetched_at=1.0, currency="CNY")
        self.assertEqual(r["rev"], "a" * 40)
        self.assertEqual(r["verify_exit"], 0)
        self.assertEqual(r["instance"], "ins-1")
        self.assertEqual(r["wall_s"], 100)
        self.assertEqual(r["bench"], ["suite --sizes small"])
        self.assertEqual(r["bench_bins"], [{"name": "base", "rev": "b" * 40, "features": ""}])
        self.assertEqual(r["fetched_at"], "1970-01-01T00:00:01Z")
        self.assertEqual(r["phases_s"], {"boot": 1, "bench": 2})

    def test_a_run_without_a_machine_still_leaves_its_evidence(self):
        r = cloud_receipt.cloud_receipt(self.args(), "a" * 40, cloud_config.INFRA_FAIL, phases={}, rust="1.90",
                                       crates="/c", machine=None, bins=[], then_results=[], fetched_at=None, currency="CNY")
        self.assertEqual(r["verify_exit"], cloud_config.INFRA_FAIL)
        self.assertNotIn("instance", r)
        self.assertNotIn("wall_s", r)
        self.assertEqual(r["phases_s"], {})
        self.assertIsNone(r["fetched_at"])


class RemoteDeadline(unittest.TestCase):
    """Remote jobs end before the dead-man's switch, so their results can be copied back."""

    def test_no_deadline_without_a_launch_time(self):
        m = mock.Mock(spec=[])
        self.assertIsNone(cloud_staging.remote_deadline(m, 1000.0))

    def test_deadline_boundaries_before_at_and_after_the_fetch_margin(self):
        # HARNESS-08: no floor below the fetch margin. A positive budget this
        # close to the dead-man's switch started a job whose results could not
        # be copied back before the shutdown (2026-10-07).
        m = mock.Mock(dead_at=10_000.0)
        self.assertEqual(cloud_staging.remote_deadline(m, 10_000.0 - 3600), 3600 - cloud_staging.FETCH_MARGIN_SECS)  # before
        self.assertEqual(cloud_staging.remote_deadline(m, 10_000.0 - cloud_staging.FETCH_MARGIN_SECS), 0)  # at the cutoff
        self.assertLess(cloud_staging.remote_deadline(m, 10_000.0 - 100), 0)  # inside the margin

    def test_the_pre_fix_floor_is_the_known_bad_state(self):
        # HARNESS-11 fail-repair-pass on one fixture: the known bad state is the
        # pre-fix floor at an instant with no time left, and the repair is the
        # plain remaining time (negative there).
        m = mock.Mock(dead_at=10_000.0)
        now = 10_000.0 - 100
        self.assertEqual(max(60, int(m.dead_at - cloud_staging.FETCH_MARGIN_SECS - now)), 60)  # pre-fix: started a doomed job
        self.assertEqual(cloud_staging.remote_deadline(m, now), 100 - cloud_staging.FETCH_MARGIN_SECS)  # repaired: refused

    def test_expired_deadline_starts_no_remote_job(self):
        # HARNESS-08: at or past the cutoff nothing is started, so the instance
        # is released with the time left to fetch what earlier passes produced.
        with mock.patch.object(cloud_staging, 'log'):
            for when, dead_at in (('at the cutoff', 1000.0 + cloud_staging.FETCH_MARGIN_SECS),
                                  ('past the cutoff', 1100.0)):
                with self.subTest(when=when):
                    m = mock.Mock(dead_at=dead_at)
                    with mock.patch.object(time, 'time', return_value=1000.0):
                        with self.assertRaises(cloud_config.InfraError) as raised:
                            cloud_staging.run_remote_verify(m, ["python3", "verify.py", "--release"])
                    self.assertIn('no time left to start a remote job', str(raised.exception))
                    m.ssh.assert_not_called()

    def test_time_left_still_starts_the_remote_job(self):
        m = mock.Mock(dead_at=5000.0, env={})
        m.ssh_cmd.return_value = ['ssh', 'host']
        m.ssh.return_value = mock.Mock(returncode=0, stdout='0\n')
        with mock.patch.object(time, 'time', return_value=1000.0), \
             mock.patch.object(cloud_staging, 'subprocess') as subprocess_mod, \
             mock.patch.object(cloud_staging, 'log'):
            subprocess_mod.PIPE = object()
            subprocess_mod.Popen.return_value.stdout = iter([])
            code, logdir = cloud_staging.run_remote_verify(m, ["python3", "verify.py", "--release"])
        self.assertEqual((code, logdir), (0, None))
        start = next(c.args[0] for c in m.ssh.call_args_list if 'nohup sh -c' in c.args[0])
        self.assertIn('deadline_at = 4700.0', start)  # converted remotely at the actual start

# ------------------------------------------ a session's phases and its cleanup
# The phases of a run live in cloud/remote.py (boot, remote setup, the passes)
# and the single cleanup in cloud/session.py. These drive them with a provider,
# a machine and a ledger double, so what a launch depends on -- the order of the
# ssh wait and the allowlist hook, the dead-man's deadline, the release after a
# failed phase, the receipt and the argv a pass runs -- is observed rather than
# asserted on the text of the file that happens to hold it (HARNESS-11: a
# text-presence test proves neither an order nor a refusal).

BOOT_OFFER = Offer(0.5, "ap-shanghai", "ap-shanghai-2", "SA5.MEDIUM4", 2)
SECOND_OFFER = Offer(0.6, "ap-shanghai", "ap-shanghai-3", "SA5.MEDIUM4", 2)
THIRD_OFFER = Offer(0.7, "ap-shanghai", "ap-shanghai-4", "SA5.MEDIUM4", 2)


class BootMachine(cloud_transport.Machine):
    """A Machine whose ssh wait answers without a connection and records the
    allowlist state as it is at that moment."""

    def __init__(self, provider, offer, proxy=None, *, order):
        super().__init__(provider, offer, proxy)
        self.order = order

    def wait_ssh(self, timeout=300, **kw):
        self.order.append(("wait_ssh", self.access))
        self.ip = "192.0.2.1"


class BootProvider:
    """A provider double for the boot phase: it records every call in `order`,
    launches by handing the machine an id and a launch time, and answers
    `wait_ready`/`terminate` from what the test asked for."""

    home, currency, label_suffix, ssh_user = "/home/tlx", "CNY", "fake", "ubuntu"
    min_lifetime_minutes, ssh_ports = 7, [22]

    def __init__(self, order, fail=None, terminate=True):
        self.order, self.fail, self.terminate_answer = order, fail, terminate
        self.terminated = []

    def public_ips(self, proxy):
        self.order.append("public_ips")
        return ["192.0.2.1"]

    def launch(self, m, ips, fresh, minutes, arch):
        self.order.append(("launch", list(ips), fresh, minutes, arch))
        m.id, m.t_launch = "ins-1", 1000.0

    def find_launched(self, m):
        return m.id

    def wait_ready(self, m):
        self.order.append("wait_ready")
        if self.fail == "wait_ready":
            raise cloud_config.InfraError("boot failed")

    def check_deadman(self, m):
        self.order.append("check_deadman")

    def terminate(self, m):
        self.terminated.append(m.id)
        return self.terminate_answer

    def terminate_hint(self, m):
        return "tccli cvm TerminateInstances --InstanceIds ins-1"

    def leftovers(self, regions, owner=None):
        return []


def dead_first_provider(order, dead=("ins-1",)):
    """A provider whose `dead` instances reach RUNNING but never answer ssh,
    as when a spot boot's cloud-init hangs; the others come up normally."""
    provider = BootProvider(order)
    launched = []

    def launch(m, ips, fresh, minutes, arch):
        order.append(("launch", list(ips), fresh, minutes, arch))
        launched.append(m)
        m.id, m.t_launch = f"ins-{len(launched)}", 1000.0

    def wait_ready(m):
        order.append("wait_ready")
        if m.id in dead:
            raise cloud_config.InfraError("ssh did not come up (ports 22, 443, 2222)")

    provider.launch, provider.wait_ready = launch, wait_ready
    return provider


class SessionCase(testkit.GuardedTestCase):
    """Builds a session whose boot phase runs against the doubles above."""

    extra_args = []

    def setUp(self):
        for sig in cloud_session.HANDLED_SIGNALS:
            self.addCleanup(signal.signal, sig, signal.getsignal(sig))
        d = tempfile.TemporaryDirectory()
        self.addCleanup(d.cleanup)
        self.dir = d.name
        self.order = []
        self.provider = BootProvider(self.order)
        self.args = self.args_for(*self.extra_args)

    def args_for(self, *argv):
        a = cloud_verify.parse_args(["--quick", "--provider", "tencent", "--max-minutes", "30", "--cc", "clang", *argv])
        a.arch = "x86_64"
        return a

    def session(self, provider=None, machine=None, a=None, **over):
        provider = provider or self.provider
        a = a or self.args
        fields = dict(a=a, provider=provider, owner="worker", ledger=mock.Mock(), admitter=mock.Mock(market="spot"),
                      offers=[BOOT_OFFER], jobs=3, sha="a" * 40, label="abc1234", bins=[], then_shas=[],
                      resolve=lambda r: "sha-" + r, vargs=cloud_setup.verify_args(a, "a" * 40, 3), rust="upstream",
                      crates="upstream", toolchain="1.90", proxy=None, local_dir=self.dir, types=["SA5.MEDIUM4"],
                      tlc=False, third_party_from=a.third_party_from)
        fields.update(over)
        hooks = cloud_session.Hooks(launch=self.launcher(provider), key=lambda: False)
        session = cloud_session.Session(a=a, plan=cloud_setup.Plan(**fields), cancel=None, hooks=hooks)
        session.machine = machine
        return session

    def launcher(self, provider):
        """The entrypoint's launch adapter: reserve through the ledger, launch,
        and publish the instance this run created."""
        def launch(prov, m, ips, fresh, a, ledger, owner, launched_ids, admitter, cancel):
            self.order.append("launch")
            provider.launch(m, ips, fresh, a.max_minutes, a.arch)
            m.ledger_time = 1000.0
            launched_ids.add(m.id)
        return launch

    def boot(self, session, provider=None):
        provider = provider or self.provider
        with mock.patch.object(cloud_remote, "Machine", functools.partial(BootMachine, order=self.order)):
            cloud_remote.boot(session)


class BootPhase(SessionCase):
    """The launch, the ssh wait and the operator-IP allowlist hook."""

    def test_the_allowlist_hook_is_attached_only_after_ssh_answers(self):
        session = self.session()
        self.boot(session)
        self.assertIn(("wait_ssh", None), self.order)
        self.assertEqual(self.order[self.order.index(("wait_ssh", None)) + 1], "check_deadman")
        self.assertIsInstance(session.machine.access, cloud_allowlist.SshAccess)
        self.assertEqual(session.machine.access.written, ["192.0.2.1"])
        self.assertEqual(session.machine.id, "ins-1")

    def test_the_dead_mans_deadline_counts_from_the_launch_time(self):
        session = self.session()
        self.boot(session)
        self.assertEqual(session.machine.dead_at, 1000.0 + 30 * 60)
        self.assertEqual(session.phases["boot"] >= 0, True)

    def test_a_failed_boot_releases_the_instance_before_the_run_fails(self):
        # A boot that never answers ssh cannot become the current machine of
        # the run, so it is terminated and its ledger reservation released
        # before the failure is reported (HARNESS-09, HARNESS-10).
        self.provider.fail = "wait_ready"
        ledger = mock.Mock()
        session = self.session(ledger=ledger)
        rc = session.run()
        self.assertEqual(rc, cloud_config.INFRA_FAIL)
        self.assertEqual(self.provider.terminated, ["ins-1"])
        self.assertFalse(session.launched_ids)         # nothing of this launch is left
        ledger.release_dead_boot.assert_called_once_with("worker", 1000.0, "ins-1")
        self.assertNotIn("setup", session.phases)      # the failure ended the boot phase

    def test_a_dead_boot_is_replaced_by_the_next_offer_once(self):
        provider = dead_first_provider(self.order, dead=("ins-1",))
        ledger = mock.Mock()
        session = self.session(provider=provider, ledger=ledger, offers=[BOOT_OFFER, SECOND_OFFER])
        self.boot(session)
        self.assertEqual(provider.terminated, ["ins-1"])
        self.assertEqual(session.machine.id, "ins-2")
        self.assertEqual(session.launched_ids, {"ins-2"})
        ledger.release_dead_boot.assert_called_once_with("worker", 1000.0, "ins-1")
        self.assertEqual(self.order.count("wait_ready"), 2)
        self.assertIn(("wait_ssh", None), self.order)
        self.assertIsInstance(session.machine.access, cloud_allowlist.SshAccess)

    def test_a_second_dead_boot_stops_instead_of_paying_for_a_third_offer(self):
        provider = dead_first_provider(self.order, dead=("ins-1", "ins-2"))
        session = self.session(provider=provider, offers=[BOOT_OFFER, SECOND_OFFER, THIRD_OFFER])
        with self.assertRaises(cloud_config.InfraError) as raised:
            self.boot(session)
        self.assertIn("no offer left to retry", str(raised.exception))
        self.assertEqual(provider.terminated, ["ins-1", "ins-2"])
        self.assertEqual(self.order.count("wait_ready"), 2)
        self.assertNotIn("ins-3", provider.terminated)

    def test_an_interrupt_stops_the_session_without_a_traceback(self):
        provider = BootProvider(self.order, fail="wait_ready")
        provider.wait_ready = lambda m: (_ for _ in ()).throw(cloud_config.Interrupted("signal 15"))
        session = self.session(provider=provider)
        with mock.patch.object(cloud_session, "terminate_until_gone", return_value=True) as release:
            rc = session.run()
        self.assertEqual(rc, cloud_config.INFRA_FAIL)
        self.assertEqual(release.call_args.args[1].id, "ins-1")

    def test_a_boot_release_that_fails_is_reported_not_raised(self):
        # The release inside boot is not confirmed: the machine stays current
        # and in launched_ids, so the cleanup tries again and the run fails
        # instead of looking clean over a live instance (HARNESS-09).
        provider = BootProvider(self.order, fail="wait_ready")
        session = self.session(provider=provider)
        with mock.patch.object(cloud_remote, "terminate_until_gone", return_value=False), \
             mock.patch.object(cloud_session, "terminate_until_gone", return_value=False), \
             mock.patch("builtins.print") as printed:
            rc = session.run()
        self.assertEqual(rc, cloud_config.INFRA_FAIL)   # never 0 over a live instance
        self.assertIn("COULD NOT RELEASE ins-1",
                      "\n".join(c.args[0] for c in printed.call_args_list if c.args))

    def test_a_terminate_exception_does_not_escape_the_release_or_the_cleanup(self):
        provider = BootProvider(self.order, fail="wait_ready")
        session = self.session(provider=provider)
        with mock.patch.object(cloud_remote, "terminate_until_gone", side_effect=RuntimeError("api down")), \
             mock.patch.object(cloud_session, "terminate_until_gone", side_effect=RuntimeError("api down")), \
             mock.patch.object(cloud_session, "warning") as warned:
            rc = session.run()
        self.assertEqual(rc, cloud_config.INFRA_FAIL)
        self.assertIn("terminate ins-1 failed", warned.call_args.args[0])


class SessionReceipt(SessionCase):
    """Every invocation that produced a result directory leaves its receipt."""

    def receipt(self):
        return cloud_receipt.read_receipt(self.dir)

    def boot_failed_session(self):
        """A session whose launch never produced an instance (the provider's
        listing does not know it), so the receipt has only the fields of a
        launch that did not come up."""
        provider = BootProvider(self.order, fail="wait_ready")
        provider.find_launched = lambda m: None
        return self.session(provider=provider)

    def test_a_run_that_never_launched_still_leaves_its_evidence(self):
        rc = self.boot_failed_session().run()
        self.assertEqual(rc, cloud_config.INFRA_FAIL)
        receipt = self.receipt()
        self.assertEqual(receipt["verify_exit"], cloud_config.INFRA_FAIL)
        self.assertEqual(receipt["rev"], "a" * 40)
        self.assertNotIn("instance", receipt)          # no machine ever came up
        self.assertNotIn("setup", receipt["phases_s"])   # the boot never finished

    def test_the_receipt_carries_the_fetch_cutoff_of_the_last_copy(self):
        session = self.session()
        session.fetched_at = 1.0
        with mock.patch.object(cloud_remote, "setup_remote", side_effect=cloud_config.InfraError("no toolchain")), \
             mock.patch.object(cloud_remote, "Machine", functools.partial(BootMachine, order=self.order)), \
             mock.patch.object(cloud_session, "terminate_until_gone", return_value=True):
            rc = session.run()
        self.assertEqual(rc, cloud_config.INFRA_FAIL)
        receipt = self.receipt()
        self.assertEqual(receipt["fetched_at"], "1970-01-01T00:00:01Z")
        self.assertEqual(receipt["instance"], "ins-1")


class PassCopies(SessionCase):
    """What a pass runs and how its results come back."""

    extra_args = ["--suites", "build"]

    def run_passes(self, machine, remote_verify, period=0.01):
        session = self.session(machine=machine)
        with mock.patch.object(cloud_remote, "run_remote_verify", remote_verify), \
             mock.patch.object(cloud_remote, "PERIODIC_FETCH_SECS", period):
            cloud_remote.passes(session)
        return session

    def test_the_periodic_and_final_copies_share_one_target(self):
        machine = CopyingMachine(0)

        def remote_verify(m, argv, on_logdir=None):
            if on_logdir:
                on_logdir("remote-logs")
            time.sleep(0.05)               # long enough for a few periodic copies
            return 0, "remote-logs"

        session = self.run_passes(machine, remote_verify)
        destinations = {dest.rstrip("/") if dest.endswith("/") else os.path.dirname(dest)
                        for dest in (c[0][-1] for c in machine.calls)}
        self.assertEqual(destinations, {self.dir})         # one destination for both copies
        self.assertGreaterEqual(len(machine.calls), 4)     # at least two copies: logdir + output
        self.assertTrue(os.path.exists(os.path.join(self.dir, "arrived")))
        self.assertIsInstance(session.fetched_at, float)
        self.assertIn("verify", session.phases)
        self.assertIn("fetch", session.phases)

    def test_a_failed_pass_still_fetches_what_arrived(self):
        machine = CopyingMachine(0)
        session = self.run_passes(machine, lambda m, argv, on_logdir=None: (1, "remote-logs"))
        self.assertEqual(session.rc, 1)                    # the pass's own exit, not a blanket 0
        self.assertTrue(os.path.exists(os.path.join(self.dir, "arrived")))

    def test_the_pass_runs_the_plans_argv_verbatim(self):
        a = cloud_verify.parse_args(["--quick", "--suites", "build",
                                     "--then", "--suites corpus-compile --env 'PAYLOAD=a b; rm -rf /'"])
        a.arch = "x86_64"
        seen = []
        session = self.session(machine=FakeMachine(0),
                               vargs=cloud_setup.verify_args(a, "a" * 40, 3))
        session.a = a

        def remote_verify(m, argv, on_logdir=None):
            seen.append(list(argv))
            return 0, None

        with mock.patch.object(cloud_remote, "run_remote_verify", remote_verify):
            cloud_remote.passes(session)
        self.assertEqual(seen[0], ["env", "CC=clang", "python3", "scripts/verify.py", "a" * 40,
                                   "--quick", "-j", "3", "--suites", "build"])
        self.assertEqual(seen[1], ["env", "CC=clang", "python3", "scripts/verify.py", "a" * 40,
                                   "--quick", "-j", "3", "--suites", "corpus-compile",
                                   "--env", "PAYLOAD=a b; rm -rf /"])
        self.assertEqual(session.then_results, [{"args": seen[1][4:], "exit": 0}])

    def test_the_worst_pass_exit_is_the_runs(self):
        a = cloud_verify.parse_args(["--quick", "--suites", "build", "--then", "--suites corpus-compile"])
        a.arch = "x86_64"
        codes = iter([0, 3])
        session = self.session(machine=FakeMachine(0), vargs=cloud_setup.verify_args(a, "a" * 40, 3))
        session.a = a
        with mock.patch.object(cloud_remote, "run_remote_verify", lambda m, argv, on_logdir=None: (next(codes), None)):
            cloud_remote.passes(session)
        self.assertEqual(session.rc, 3)


class ScriptMachine(CopyingMachine):
    """A machine double that also records the driver script written over ssh."""

    dead_at = None
    offer = BOOT_OFFER

    def __init__(self, *answers):
        super().__init__(*answers)
        self.scripts = []

    def ssh(self, script, check=True, capture=False):
        self.scripts.append(script)
        return mock.Mock(returncode=0, stdout="", stderr="")


class PreparePhase(SessionCase):
    """What the instance is set up to run: one driver script per mode, written
    once, then run as one pass whose results come back."""

    def test_prepare_passes_third_party_from_to_setup_remote(self):
        machine = ScriptMachine(0)
        session = self.session(a=self.args_for("--third-party-from", "upload"), machine=machine)
        with mock.patch.object(cloud_remote, "setup_remote") as setup:
            cloud_remote.prepare(session)
        self.assertEqual(setup.call_args.kwargs["third_party_from"], "upload")

    def test_bench_mode_writes_the_driver_and_brings_the_bench_results_back(self):
        machine = ScriptMachine(0)
        session = self.session(a=self.args_for("--bench", "run --models KeyValueStore/MCKVSSafetySmall"),
                               machine=machine)
        with mock.patch.object(cloud_remote, "setup_remote"), \
             mock.patch.object(cloud_remote, "run_remote_verify", lambda m, argv, on_logdir=None: (0, None)):
            cloud_remote.prepare(session)
            cloud_remote.passes(session)
        self.assertIn("TLX_BENCH_EOF", machine.scripts[0])
        self.assertIn("scripts/bench.py run --models KeyValueStore/MCKVSSafetySmall", machine.scripts[0])
        self.assertTrue(os.path.exists(os.path.join(self.dir, "arrived")))   # the bench results came back
        self.assertIn("bench", session.phases)

    def test_a_bench_run_with_then_runs_the_benchmarks_then_the_verify_passes(self):
        machine = ScriptMachine(0)
        session = self.session(a=self.args_for("--bench", "run --models Keymobile/MCKeySafe",
                                               "--then", "--suites corpus-compile"), machine=machine)
        seen = []

        def remote_verify(m, argv, on_logdir=None):
            seen.append(list(argv))
            return 0, None

        with mock.patch.object(cloud_remote, "setup_remote"), \
             mock.patch.object(cloud_remote, "run_remote_verify", remote_verify):
            cloud_remote.prepare(session)
            cloud_remote.passes(session)
        home = self.provider.home
        self.assertEqual(seen[0], ["bash", f"{home}/bench-driver.sh"])
        self.assertEqual(seen[1][:4], ["env", "CC=clang", "python3", "scripts/verify.py"])
        self.assertIn("--suites", seen[1])
        self.assertEqual(session.then_results, [{"args": seen[1][4:], "exit": 0}])
        self.assertIn("then-1", session.phases)          # the then pass's own runtime is timed
        self.assertIsNotNone(session.fetched_at)

    def test_oracle_mode_writes_the_oracle_driver_and_brings_the_tlc_results_back(self):
        machine = ScriptMachine(0)
        session = self.session(a=self.args_for("--oracle", "tlc --source external --tier medium"), machine=machine)
        with mock.patch.object(cloud_remote, "setup_remote"), \
             mock.patch.object(cloud_remote, "run_remote_verify", lambda m, argv, on_logdir=None: (2, None)):
            cloud_remote.prepare(session)
            cloud_remote.passes(session)
        self.assertIn("TLX_ORACLE_EOF", machine.scripts[0])
        self.assertIn("scripts/corpus.py tlc --source external --tier medium", machine.scripts[0])
        self.assertEqual(session.rc, 2)
        self.assertTrue(os.path.exists(os.path.join(self.dir, "oracle", "arrived")))


class SetupMachine:
    """A machine double for setup_remote: records every ssh command/rsync."""

    def __init__(self, fail_remote=False, fail_fallback=False):
        self.provider = mock.Mock(home="/home/ubuntu")
        self.provider.packages_script.return_value = "echo packages\n"
        self.provider.java_script.return_value = "echo java\n"
        self.calls, self.ssh_scripts = [], []
        self.fail_remote, self.fail_fallback = fail_remote, fail_fallback
        self.ip, self.user, self.env = "192.0.2.1", "ubuntu", {}

    def ssh_transport(self):
        return "ssh -i key"

    def ssh_cmd(self, *extra):
        return ["ssh", "-i", "key", *extra, f"{self.user}@{self.ip}"]

    def remote(self, path):
        return f"{self.user}@{self.ip}:{path}"

    def ssh(self, script, check=True, capture=False, step=None, deadline=None):
        self.ssh_scripts.append(script)
        return mock.Mock(returncode=0, stdout="", stderr="")

    def run(self, cmd, **kw):
        self.calls.append((list(cmd), kw))
        text = "\n".join(map(str, cmd))
        if self.fail_remote and "bash scripts/fetch-deps.sh" in text:
            return mock.Mock(returncode=1, stdout="", stderr="remote fetch failed")
        if (self.fail_fallback and cmd[0] == "rsync"
                and cmd[-1].endswith("tlx/third_party/")):
            return mock.Mock(returncode=1, stdout="", stderr="upload denied")
        return mock.Mock(returncode=0, stdout="ok\n", stderr="")


SYNTH_VERIFY_REV = "a1b2c3d4" * 5


def synthetic_jar(revision=SYNTH_VERIFY_REV, version="2.0 synthetic"):
    buf = io.BytesIO()
    with zipfile.ZipFile(buf, "w") as jar:
        jar.writestr("META-INF/MANIFEST.MF",
                     "Manifest-Version: 1.0\r\n"
                     f"X-Git-Revision: {revision}\r\n"
                     f"X-Git-ShortRevision: {revision[:7]}\r\n"
                     f"Implementation-Version: {version}\r\n")
    return buf.getvalue()


class ThirdPartyProvisioning(unittest.TestCase):
    """--third-party-from remote provisions the pinned store on the instance; a
    failed remote fetch falls back only to a validated local store."""

    @classmethod
    def setUpClass(cls):
        cls.template = tempfile.mkdtemp(prefix="tlx-cloud-store-")
        root = cls.template
        manifest_path = os.path.join(cloud_staging.ROOT, "corpus", "external.json")
        os.makedirs(os.path.join(root, "corpus"))
        shutil.copy(manifest_path, os.path.join(root, "corpus", "external.json"))
        with open(manifest_path, encoding="utf-8") as source:
            manifest = json.load(source)
        cls.manifest = manifest
        cls.repos = sorted(manifest["repos"])
        tp = os.path.join(root, "third_party")
        apalache = os.path.join(tp, "apalache")
        os.makedirs(apalache)
        for name in ("Apalache.tla", "Variants.tla", "Option.tla"):
            with open(os.path.join(apalache, name), "w") as out:
                out.write("EXTENDS Naturals\n")
        community = os.path.join(tp, "community")
        os.makedirs(community)
        with open(os.path.join(community, "CommunityModules.tla"), "w") as out:
            out.write("module CommunityModules\n")
        library = os.path.join(tp, "tlapm", "library")
        os.makedirs(library)
        with open(os.path.join(library, "Bags.tla"), "w") as out:
            out.write("module Bags\n")
        for name, spec in manifest["repos"].items():
            dest = os.path.join(tp, "external", name)
            os.makedirs(dest)
            with open(os.path.join(dest, ".fetched"), "w") as out:
                out.write(f"{spec['commit']} {'0' * 16}\n")
        for model in manifest["models"]:
            for key in ("tla", "cfg"):
                path = os.path.join(tp, "external", model["repo"], model[key])
                os.makedirs(os.path.dirname(path), exist_ok=True)
                if not os.path.isfile(path):
                    with open(path, "w") as out:
                        out.write("required corpus fixture\n")
        tla_blob = synthetic_jar()
        community_blob = synthetic_jar("c" * 40, "CommunityModules synthetic")
        with open(os.path.join(tp, "tla2tools.jar"), "wb") as out:
            out.write(tla_blob)
        with open(os.path.join(community, "modules.jar"), "wb") as out:
            out.write(community_blob)
        examples = os.path.join(tp, "Examples")
        os.makedirs(examples)
        cls.git(examples, "init", "-q")
        with open(os.path.join(examples, "marker.tla"), "w") as out:
            out.write("pinned\n")
        cls.git(examples, "-C", examples, "add", ".")
        cls.git(examples, "-C", examples, "commit", "-q", "-m", "pinned")
        cls.commit = cls.git(examples, "-C", examples, "rev-parse", "HEAD").stdout.strip()
        with open(os.path.join(examples, "marker.tla"), "w") as out:
            out.write("drifted\n")
        cls.git(examples, "-C", examples, "add", ".")
        cls.git(examples, "-C", examples, "commit", "-q", "-m", "drifted")
        cls.drift = cls.git(examples, "-C", examples, "rev-parse", "HEAD").stdout.strip()
        cls.git(examples, "-C", examples, "checkout", "-q", "--detach", cls.commit)
        cls.pin_env = {
            dependencies.EXAMPLES_PIN_OVERRIDE_ENV: json.dumps({
                "url": "https://example.invalid/Examples.git",
                "commit": cls.commit,
                "submodules": {},
            }),
            dependencies.PIN_OVERRIDE_ENV: json.dumps({
                "sha256": hashlib.sha256(tla_blob).hexdigest(),
                "revision": SYNTH_VERIFY_REV,
                "short": SYNTH_VERIFY_REV[:7],
                "version": "2.0 synthetic",
            }),
            dependencies.COMMUNITY_PIN_OVERRIDE_ENV: json.dumps({
                "sha256": hashlib.sha256(community_blob).hexdigest(),
            }),
        }

    @staticmethod
    def git(cwd, *args):
        p = subprocess.run(["git", "-c", "user.name=Tlx Test", "-c", "user.email=test@example.com", *args],
                           cwd=cwd, check=True, capture_output=True, text=True)
        return p

    @classmethod
    def tearDownClass(cls):
        shutil.rmtree(cls.template, ignore_errors=True)

    def root(self, valid=True):
        d = tempfile.mkdtemp(prefix="tlx-cloud-fallback-")
        self.addCleanup(shutil.rmtree, d, True)
        os.makedirs(os.path.join(d, "corpus", "out"))
        shutil.copy(os.path.join(self.template, "corpus", "external.json"),
                    os.path.join(d, "corpus", "external.json"))
        if valid:
            shutil.copytree(os.path.join(self.template, "third_party"),
                            os.path.join(d, "third_party"))
        return d

    def provision(self, machine, root, bench=False, third_party_from="remote", pins=True):
        timings = {}
        env_patch = mock.patch.dict(os.environ, self.pin_env) if pins else contextlib.nullcontext()
        with env_patch, \
             mock.patch.object(cloud_staging, "ROOT", root), \
             mock.patch.object(cloud_staging, "log"), \
             mock.patch.object(cloud_staging, "warning") as warning:
            cloud_staging.setup_remote(machine, "a" * 40, "1.90", "x86_64", "upstream", "upstream",
                                       timings, bench_refs={} if bench else None,
                                       third_party_from=third_party_from)
        return timings, warning

    def command_index(self, machine, predicate):
        for i, (cmd, _) in enumerate(machine.calls):
            if predicate(cmd):
                return i
        self.fail(f"no matching command in {machine.calls!r}")

    def test_remote_is_the_default_and_fetches_after_push_harness_upload(self):
        machine = SetupMachine()
        timings, warning = self.provision(machine, self.root(valid=False), pins=False)
        self.assertIn("third_party (remote)", timings)
        self.assertNotIn("third_party upload", timings)
        self.assertIn("tla2tools seed", timings,
                      "a checkout without tests/deps gets the verified pinned jar seeded")
        self.assertFalse(any(cmd[0] == "rsync" and cmd and cmd[-1].endswith("tlx/third_party/")
                             for cmd, _ in machine.calls),
                         "remote mode must not upload the whole third_party/ store")
        seed = next(cmd for cmd, _ in machine.calls
                    if cmd[0] == "rsync" and cmd[-1].endswith("tlx/tests/deps/tla2tools.jar"))
        self.assertIn("tla2tools.jar", seed[-2])
        push = self.command_index(machine, lambda cmd: cmd[:2] == ["git", "push"])
        harness = self.command_index(machine, lambda cmd: cmd[0] == "rsync" and "-aR" in cmd)
        remote = self.command_index(machine, lambda cmd: any("bash scripts/fetch-deps.sh" in str(a)
                                                             for a in cmd))
        self.assertLess(push, remote)
        self.assertLess(harness, remote)
        remote_cmd = machine.calls[remote][0]
        self.assertTrue(any("python3 scripts/fetch-external.py" in str(a) for a in remote_cmd))
        self.assertTrue(any("scripts/fetch-deps.sh" in src for src in
                            next(cmd for cmd, _ in machine.calls
                                 if cmd[0] == "rsync" and "-aR" in cmd)))
        self.assertFalse(any("--overlay-only" in script for script in machine.ssh_scripts),
                         "fetch-external.py already applied the branch overlay remotely")
        warning.assert_not_called()

    def test_a_failed_remote_fetch_falls_back_to_the_validated_local_upload_and_overlay(self):
        machine = SetupMachine(fail_remote=True)
        timings, warning = self.provision(machine, self.root(), bench=True)
        self.assertIn("third_party (remote)", timings)
        self.assertIn("third_party upload", timings)
        warning.assert_called_once()
        self.assertIn("remote third_party provisioning failed", warning.call_args.args[0])
        self.assertIn("falling back", warning.call_args.args[0])
        fallback = next(cmd for cmd, _ in machine.calls
                        if cmd[0] == "rsync" and cmd[-1].endswith("tlx/third_party/"))
        self.assertIn("--include=/tla2tools.jar", fallback)
        self.assertIn("--include=/Examples/***", fallback)
        self.assertTrue(any("--overlay-only" in script for script in machine.ssh_scripts))

    def test_remote_fetch_rejects_an_incomplete_local_store(self):
        machine = SetupMachine(fail_remote=True)
        root = self.root()
        tp = os.path.join(root, "third_party")
        shutil.rmtree(os.path.join(tp, "Examples"))
        os.unlink(os.path.join(tp, "tla2tools.jar"))
        shutil.rmtree(os.path.join(tp, "community"))
        os.unlink(os.path.join(tp, "apalache", "Apalache.tla"))
        shutil.rmtree(os.path.join(tp, "external", self.repos[0]))
        other = next(name for name in self.repos if name != self.repos[0])
        model = next(m for m in self.manifest["models"] if m["repo"] == other)
        os.unlink(os.path.join(tp, "external", other, model["tla"]))
        with self.assertRaises(cloud_config.InfraError) as raised:
            self.provision(machine, root)
        message = str(raised.exception)
        self.assertIn("remote fetch failed", message)
        self.assertIn("invalid local third_party/ store", message)
        self.assertIn("no Examples checkout", message)
        self.assertIn("no tla2tools.jar", message)
        self.assertIn("missing required corpus modules under community/", message)
        self.assertIn("missing required corpus module apalache/Apalache.tla", message)
        self.assertIn(f"missing external corpus {self.repos[0]}", message)
        self.assertIn(f"external corpus {other} missing required model file {model['tla']}", message)
        self.assertFalse(any(cmd[0] == "rsync" and cmd[-1].endswith("tlx/third_party/")
                             for cmd, _ in machine.calls),
                         "an invalid store must not be copied")

    def test_remote_fetch_rejects_a_drifted_local_store(self):
        machine = SetupMachine(fail_remote=True)
        root = self.root()
        tp = os.path.join(root, "third_party")
        subprocess.run(["git", "-C", os.path.join(tp, "Examples"), "checkout", "-q", "--detach",
                        self.drift], check=True, capture_output=True, text=True)
        with open(os.path.join(tp, "tla2tools.jar"), "wb") as out:
            out.write(b"stale jar bytes")
        receipt = os.path.join(tp, "external", self.repos[0], ".fetched")
        with open(receipt, "w") as out:
            out.write(f"{'f' * 40} {'0' * 16}\n")
        with self.assertRaises(cloud_config.InfraError) as raised:
            self.provision(machine, root)
        message = str(raised.exception)
        self.assertIn("remote fetch failed", message)
        self.assertIn("Examples HEAD", message)
        self.assertIn("not the declared TLC baseline", message)
        self.assertIn(f"external corpus {self.repos[0]}", message)
        self.assertIn("manifest pins", message)
        self.assertFalse(any(cmd[0] == "rsync" and cmd[-1].endswith("tlx/third_party/")
                             for cmd, _ in machine.calls),
                         "a drifted store must not be copied")

    def test_remote_fetch_and_missing_local_fallback_raise_with_both_diagnostics(self):
        machine = SetupMachine(fail_remote=True)
        with self.assertRaises(cloud_config.InfraError) as raised:
            self.provision(machine, self.root(valid=False), pins=False)
        message = str(raised.exception)
        self.assertIn("remote third_party provisioning failed", message)
        self.assertIn("no local third_party directory", message)
        self.assertIn("remote fetch failed", message)

    def test_remote_failure_and_failed_local_upload_raise_with_both_diagnostics(self):
        machine = SetupMachine(fail_remote=True, fail_fallback=True)
        with self.assertRaises(cloud_config.InfraError) as raised:
            self.provision(machine, self.root())
        message = str(raised.exception)
        self.assertIn("remote third_party provisioning failed", message)
        self.assertIn("local upload fallback failed", message)
        self.assertIn("upload denied", message)
        self.assertIn("remote fetch failed", message)

    def test_upload_mode_keeps_the_direct_rsync_upload(self):
        machine = SetupMachine()
        timings, warning = self.provision(machine, self.root(valid=False), third_party_from="upload",
                                          pins=False)
        self.assertIn("third_party upload", timings)
        self.assertNotIn("third_party (remote)", timings)
        upload = next(cmd for cmd, _ in machine.calls
                      if cmd[0] == "rsync" and cmd[-1].endswith("tlx/third_party/"))
        self.assertIn("--include=/Examples/***", upload)
        self.assertFalse(any(any("bash scripts/fetch-deps.sh" in str(a) for a in cmd)
                             for cmd, _ in machine.calls))
        warning.assert_not_called()

    def test_seed_tla2tools_uses_the_verified_local_baseline_when_missing(self):
        machine = SetupMachine()
        timings = {}
        self.assertTrue(cloud_staging.seed_tla2tools(machine, "b" * 40, timings,
                                                     root=cloud_staging.ROOT))
        self.assertIn("tla2tools seed", timings)
        cmd = machine.calls[0][0]
        self.assertEqual(cmd[0], "rsync")
        self.assertEqual(cmd[-1], "ubuntu@192.0.2.1:tlx/tests/deps/tla2tools.jar")
        self.assertTrue(cmd[-2].endswith("tests/deps/tla2tools.jar"))
        with tempfile.TemporaryDirectory() as root:
            self.assertIsNone(cloud_staging.tla2tools_seed(root))

    def test_checked_handles_none_stdout_on_timeout(self):
        machine = mock.Mock()
        machine.run.return_value = mock.Mock(returncode=255, stdout=None,
                                             stderr="ssh transport operation timed out")
        with self.assertRaises(cloud_config.InfraError) as raised:
            cloud_staging.checked(machine, ["ssh", "host", "cmd"], "rustup")
        self.assertIn("ssh transport operation timed out", str(raised.exception))

    def test_setup_remote_skips_missing_corpus_out_and_compresses_harness(self):
        machine = SetupMachine()
        root = self.root(valid=False)
        shutil.rmtree(os.path.join(root, "corpus", "out"))
        self.provision(machine, root, pins=False)
        self.assertFalse(any(cmd[0] == "rsync" and cmd[-1].endswith("tlx/corpus/out/")
                             for cmd, _ in machine.calls))
        harness = next(cmd for cmd, _ in machine.calls if cmd[0] == "rsync" and "-aR" in cmd)
        self.assertIn("-z", harness)

    def test_third_party_tests_only_selects_lightweight_remote_fetch(self):
        self.assertTrue(cloud_setup.third_party_tests_only(
            cloud_verify.parse_args(["--suites", "build,fuzz-campaign"])))
        self.assertTrue(cloud_setup.third_party_tests_only(
            cloud_verify.parse_args(["--suites", "build,spectest", "--then", "--suites fuzz"])))
        self.assertFalse(cloud_setup.third_party_tests_only(
            cloud_verify.parse_args(["--quick"])))
        self.assertFalse(cloud_setup.third_party_tests_only(
            cloud_verify.parse_args(["--suites", "build,cargo-test"])))
        self.assertFalse(cloud_setup.third_party_tests_only(
            cloud_verify.parse_args(["--suites", "build,cargo-test-jit"])))
        self.assertFalse(cloud_setup.third_party_tests_only(
            cloud_verify.parse_args(["--suites", "build,fuzz", "--then", "--suites cargo-test"])))
        self.assertFalse(cloud_setup.third_party_tests_only(
            cloud_verify.parse_args(["--suites", "build,tlcsuite"])))
        self.assertFalse(cloud_setup.third_party_tests_only(
            cloud_verify.parse_args(["--suites", "build,fuzz", "--then", "--suites tlcsuite"])))
        self.assertFalse(cloud_setup.third_party_tests_only(
            cloud_verify.parse_args(["--suites", "build,corpus-compile"])))
        self.assertFalse(cloud_setup.third_party_tests_only(
            cloud_verify.parse_args(["--suites", "build", "--then", "--suites corpus-default"])))
        self.assertFalse(cloud_setup.third_party_tests_only(
            cloud_verify.parse_args(["--bench", "run"])))
        self.assertFalse(cloud_setup.third_party_tests_only(
            cloud_verify.parse_args(["--oracle", "tlc"])))
        machine = SetupMachine()
        timings = {}
        with mock.patch.object(cloud_staging, "ROOT", self.root(valid=False)), \
             mock.patch.object(cloud_staging, "log"), \
             mock.patch.object(cloud_staging, "warning") as warn:
            cloud_staging.setup_remote(machine, "a" * 40, "1.90", "x86_64", "upstream", "upstream",
                                       timings, third_party_from="remote", third_party_tests_only=True)
        remote_cmd = next(cmd for cmd, _ in machine.calls
                          if any("bash scripts/fetch-deps.sh" in str(a) for a in cmd))
        self.assertTrue(any("--tests-only" in str(a) for a in remote_cmd))
        self.assertFalse(any("fetch-external.py" in str(a) for a in remote_cmd))
        warn.assert_not_called()


class RemoteGitSeeding(unittest.TestCase):
    """Shallow git seeding avoids pushing full history over slow SSH links."""

    def make_repo(self, origin_url="https://github.com/example/tlx.git"):
        d = tempfile.mkdtemp(prefix="tlx-git-seed-")
        self.addCleanup(shutil.rmtree, d, True)
        env = dict(os.environ, GIT_AUTHOR_NAME="t", GIT_AUTHOR_EMAIL="t@e",
                   GIT_COMMITTER_NAME="t", GIT_COMMITTER_EMAIL="t@e")
        git = lambda *a: subprocess.run(["git", *a], cwd=d, env=env, check=True,
                                        capture_output=True, text=True).stdout.strip()
        git("init", "-q", "-b", "main")
        with open(os.path.join(d, "f"), "w") as out:
            out.write("base\n")
        git("add", "f")
        git("commit", "-q", "-m", "base")
        base_sha = git("rev-parse", "HEAD")
        git("remote", "add", "origin", origin_url)
        git("update-ref", "refs/remotes/origin/main", base_sha)
        return d, base_sha, git

    def test_remote_origin_url_rejects_non_https_and_credentials(self):
        for bad in ("git@example.com:owner/tlx.git",
                    "ssh://git@example.com/owner/tlx.git",
                    "https://user:secret@example.com/owner/tlx.git",
                    "/tmp/local-repo"):
            d, _, _ = self.make_repo(bad)
            self.assertIsNone(cloud_staging.remote_origin_url(d), bad)
        d, _, _ = self.make_repo("https://github.com/example/tlx.git")
        self.assertEqual(cloud_staging.remote_origin_url(d), "https://github.com/example/tlx.git")

    def test_exact_origin_commit_skips_git_push(self):
        d, base_sha, _ = self.make_repo()
        machine = SetupMachine()
        machine.run = mock.Mock(return_value=mock.Mock(returncode=0, stdout=f"SEEDED {base_sha}\n", stderr=""))
        timings = {}
        with mock.patch.object(cloud_staging, "log"), mock.patch.object(cloud_staging, "warning") as warn:
            rem = cloud_staging.seed_remote_git(machine, [f"{base_sha}:refs/heads/verify"], timings, root=d)
        self.assertEqual(rem, [])
        self.assertIn("git seed", timings)
        warn.assert_not_called()
        script = machine.run.call_args.args[0][-1]
        self.assertIn("fetch -q --no-tags --depth=1 https://github.com/example/tlx.git", script)
        self.assertIn('rev-parse FETCH_HEAD)" = "$sha"', script)
        self.assertIn(f"seed_one {base_sha} refs/heads/verify", script)
        subprocess.run(["sh", "-n"], input=script, text=True, check=True)

    def test_unpushed_local_commit_seeds_merge_base_and_keeps_delta_push(self):
        d, base_sha, git = self.make_repo()
        with open(os.path.join(d, "f"), "w") as out:
            out.write("local\n")
        git("commit", "-q", "-am", "local")
        local_sha = git("rev-parse", "HEAD")
        machine = SetupMachine()
        machine.run = mock.Mock(return_value=mock.Mock(returncode=0, stdout=f"SEEDED {base_sha}\n", stderr=""))
        timings = {}
        with mock.patch.object(cloud_staging, "log"), mock.patch.object(cloud_staging, "warning") as warn:
            rem = cloud_staging.seed_remote_git(machine, [f"{local_sha}:refs/heads/verify"], timings, root=d)
        self.assertEqual(rem, [f"{local_sha}:refs/heads/verify"])
        self.assertIn("git seed", timings)
        warn.assert_not_called()
        script = machine.run.call_args.args[0][-1]
        self.assertIn(base_sha, script)
        self.assertIn(f"refs/remotes/seed/{base_sha[:12]}", script)
        self.assertNotIn(local_sha, script)

    def test_failed_seed_warns_and_falls_back_to_full_push(self):
        d, base_sha, _ = self.make_repo()
        machine = SetupMachine()
        machine.run = mock.Mock(return_value=mock.Mock(returncode=0, stdout="", stderr="fetch failed"))
        timings = {}
        with mock.patch.object(cloud_staging, "log"), mock.patch.object(cloud_staging, "warning") as warn:
            rem = cloud_staging.seed_remote_git(machine, [f"{base_sha}:refs/heads/verify"], timings, root=d)
        self.assertEqual(rem, [f"{base_sha}:refs/heads/verify"])
        self.assertNotIn("git seed", timings)
        warn.assert_called_once()

    def test_upload_shallow_git_chunks_retries_and_verifies_sha256(self):
        d, base_sha, _ = self.make_repo()
        machine = SetupMachine()
        received = {}
        flaked = set()

        def fake_run(cmd, **kw):
            remote = cmd[-1]
            part = remote.rsplit("/", 1)[-1]
            if part == "0001.part" and part not in flaked:
                flaked.add(part)
                return mock.Mock(returncode=255, stdout=b"", stderr=b"transient drop")
            received[part] = kw["input"]
            return mock.Mock(returncode=0, stdout=b"", stderr=b"")

        machine.run = fake_run
        timings = {}
        with mock.patch.object(cloud_staging, "GIT_CHUNK_BYTES", 2048), \
             mock.patch.object(cloud_staging, "log"):
            cloud_staging.upload_shallow_git(machine, [f"{base_sha}:refs/heads/verify"], timings, root=d)
        self.assertIn("git upload", timings)
        self.assertGreater(len(received), 1)
        reassembled = b"".join(received[k] for k in sorted(received))
        digest = hashlib.sha256(reassembled).hexdigest()
        verify_script = machine.ssh_scripts[-2]
        unpack_script = machine.ssh_scripts[-1]
        self.assertIn(digest, verify_script)
        self.assertIn(base_sha, unpack_script)
        subprocess.run(["sh", "-n"], input=verify_script, text=True, check=True)
        subprocess.run(["sh", "-n"], input=unpack_script, text=True, check=True)

    def _stage_tests_only_checkout(self, root, *, include_option=True):
        scripts_src = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
        scripts_dst = os.path.join(root, "scripts")
        os.makedirs(scripts_dst)
        for name in ("fetch-deps.sh", "dependencies.py", "tlxlib.py", "tempdirs.py", "rust_lex.py"):
            shutil.copy(os.path.join(scripts_src, name), os.path.join(scripts_dst, name))
        for sub in ("harness", "modelcheck"):
            shutil.copytree(os.path.join(scripts_src, sub), os.path.join(scripts_dst, sub),
                            ignore=shutil.ignore_patterns("__pycache__"))
        rev = "a1b2c3d4" * 5
        tla_path = os.path.join(root, "tests", "deps", "tla2tools.jar")
        os.makedirs(os.path.dirname(tla_path))
        with zipfile.ZipFile(tla_path, "w") as zf:
            zf.writestr("META-INF/MANIFEST.MF",
                        f"Manifest-Version: 1.0\r\nX-Git-Revision: {rev}\r\n"
                        f"X-Git-ShortRevision: {rev[:7]}\r\nImplementation-Version: 2.0 test\r\n"
                        "Build-TimeStamp: 2026-10-08T00:00:00.0Z\r\n\r\n")
        with open(tla_path, "rb") as f:
            tla_sha = hashlib.sha256(f.read()).hexdigest()
        tp = os.path.join(root, "third_party")
        os.makedirs(os.path.join(tp, "community"))
        os.makedirs(os.path.join(tp, "tlapm", "library"))
        os.makedirs(os.path.join(tp, "apalache"))
        jar_path = os.path.join(tp, "community", "modules.jar")
        with zipfile.ZipFile(jar_path, "w") as zf:
            zf.writestr("FiniteSetsExt.tla", "---- MODULE FiniteSetsExt ----\n====\n")
        with open(jar_path, "rb") as f:
            jar_sha = hashlib.sha256(f.read()).hexdigest()
        with open(os.path.join(tp, "tlapm", "library", "TLAPS.tla"), "w") as out:
            out.write("---- MODULE TLAPS ----\n====\n")
        mods = ("Apalache.tla", "Variants.tla", "Option.tla") if include_option else ("Apalache.tla", "Variants.tla")
        for mod in mods:
            with open(os.path.join(tp, "apalache", mod), "w") as out:
                out.write(f"---- MODULE {mod[:-4]} ----\n====\n")
        return {
            dependencies.PIN_OVERRIDE_ENV: json.dumps({
                "sha256": tla_sha, "revision": rev, "short": rev[:7], "version": "2.0 test",
                "url": "https://example.invalid/tla2tools.jar",
            }),
            dependencies.COMMUNITY_PIN_OVERRIDE_ENV: json.dumps({
                "sha256": jar_sha, "release": "test", "url": "https://example.invalid/m.jar",
            }),
        }

    def _write_fake_curl(self, bin_dir, body):
        os.makedirs(bin_dir, exist_ok=True)
        path = os.path.join(bin_dir, "curl")
        with open(path, "w") as out:
            out.write("#!/bin/sh\n" + body)
        os.chmod(path, 0o755)
        return bin_dir + os.pathsep + os.environ["PATH"]

    def test_build_tests_only_third_party_tar_from_local_verified_store(self):
        with tempfile.TemporaryDirectory(prefix="tlx-tp-test-") as root, \
             tempfile.TemporaryDirectory(prefix="tlx-tp-cache-") as cache, \
             tempfile.TemporaryDirectory(prefix="tlx-tp-bin-") as bin_dir:
            env = self._stage_tests_only_checkout(root, include_option=True)
            env["PATH"] = self._write_fake_curl(bin_dir, "echo unexpected curl >&2; exit 99\n")
            with mock.patch.dict(os.environ, env):
                data = cloud_staging.build_tests_only_third_party_tar(root=root, cache_dir=cache)
            self.assertGreater(len(data), 0)
            with tarfile.open(fileobj=io.BytesIO(data), mode="r:") as tf:
                names = set(tf.getnames())
            self.assertIn("community/modules.jar", names)
            self.assertIn("community/FiniteSetsExt.tla", names)
            self.assertIn("tlapm/library/TLAPS.tla", names)
            self.assertIn("apalache/Apalache.tla", names)
            self.assertIn("apalache/Option.tla", names)
            # Read-only seed store must not be mutated or locked (HARNESS-15).
            self.assertFalse(os.path.exists(os.path.join(root, "third_party", "community", "FiniteSetsExt.tla")))
            self.assertFalse(os.path.exists(os.path.join(root, "third_party", dependencies.LOCK_NAME)))

    def test_build_tests_only_third_party_tar_fetches_missing_module_and_rejects_empty_download(self):
        with tempfile.TemporaryDirectory(prefix="tlx-tp-test-") as root, \
             tempfile.TemporaryDirectory(prefix="tlx-tp-cache-") as cache, \
             tempfile.TemporaryDirectory(prefix="tlx-tp-bin-") as bin_dir:
            env = self._stage_tests_only_checkout(root, include_option=False)
            curl_log = os.path.join(bin_dir, "curl.log")
            # 1) Empty download for missing Option.tla must fail and publish nothing in cache.
            env_empty = {**env, "PATH": self._write_fake_curl(
                bin_dir,
                'out=""; while [ $# -gt 0 ]; do case "$1" in -o) out="$2"; shift 2 ;; *) shift ;; esac; done\n'
                ': > "$out"\n',
            )}
            with mock.patch.dict(os.environ, env_empty):
                with self.assertRaises(cloud_config.InfraError) as raised:
                    cloud_staging.build_tests_only_third_party_tar(root=root, cache_dir=cache)
            self.assertIn("failed or empty download", str(raised.exception))
            self.assertEqual(os.listdir(cache), [])
            # 2) Valid download for missing Option.tla succeeds via shared fetch-deps.sh without mutating seed.
            env_ok = {**env, "FAKE_CURL_LOG": curl_log, "PATH": self._write_fake_curl(
                bin_dir,
                'out=""; url=""; while [ $# -gt 0 ]; do case "$1" in -o) out="$2"; shift 2 ;; *) url="$1"; shift ;; esac; done\n'
                'printf "%s\\n" "$url" >> "$FAKE_CURL_LOG"\n'
                'printf -- "---- MODULE Option ----\\n====\\n" > "$out"\n',
            )}
            with mock.patch.dict(os.environ, env_ok):
                data = cloud_staging.build_tests_only_third_party_tar(root=root, cache_dir=cache)
            with tarfile.open(fileobj=io.BytesIO(data), mode="r:") as tf:
                names = set(tf.getnames())
                option_bytes = tf.extractfile("apalache/Option.tla").read()
            self.assertIn("apalache/Option.tla", names)
            self.assertIn(b"MODULE Option", option_bytes)
            with open(curl_log) as f:
                urls = f.read().splitlines()
            self.assertEqual(len(urls), 1)
            self.assertTrue(urls[0].endswith("/Option.tla"), urls)
            self.assertFalse(os.path.exists(os.path.join(root, "third_party", "apalache", "Option.tla")))

    def test_tests_only_cache_key_invalidates_when_fetch_deps_changes(self):
        with tempfile.TemporaryDirectory(prefix="tlx-tp-test-") as root:
            env = self._stage_tests_only_checkout(root)
            with mock.patch.dict(os.environ, env):
                before = cloud_staging._tests_only_cache_key(root=root)
                with open(os.path.join(root, "scripts", "fetch-deps.sh"), "a") as out:
                    out.write("\n# extra module recipe update\n")
                after = cloud_staging._tests_only_cache_key(root=root)
            self.assertNotEqual(before, after)

    def test_upload_tests_only_third_party_refuses_expired_and_kills_stalled_download(self):
        with tempfile.TemporaryDirectory(prefix="tlx-tp-test-") as root, \
             tempfile.TemporaryDirectory(prefix="tlx-tp-cache-") as cache, \
             tempfile.TemporaryDirectory(prefix="tlx-tp-bin-") as bin_dir:
            env = self._stage_tests_only_checkout(root, include_option=False)
            curl_pid_file = os.path.join(bin_dir, "curl.pid")
            child_pid_file = os.path.join(bin_dir, "child.pid")
            env["PATH"] = self._write_fake_curl(
                bin_dir,
                f'echo "$$" > {shlex.quote(curl_pid_file)}\n'
                f'sleep 30 &\n'
                f'echo "$!" > {shlex.quote(child_pid_file)}\n'
                'wait\n',
            )
            # 1) Already inside the terminate reserve: refuse immediately without starting installer or upload.
            expired_machine = SetupMachine()
            expired_machine.dead_at = time.time() + cloud_transport.TERMINATE_RESERVE_SECS - 1.0
            with mock.patch.dict(os.environ, env), \
                 mock.patch.object(cloud_staging, "seed_tla2tools", return_value=False), \
                 mock.patch.object(cloud_staging, "checkout_has_tla2tools", return_value=True):
                with self.assertRaises(cloud_config.InfraError) as raised:
                    cloud_staging.upload_tests_only_third_party(
                        expired_machine, "a" * 40, {}, root=root, cache_dir=cache)
            self.assertIn("deadline expired", str(raised.exception))
            self.assertFalse(os.path.exists(curl_pid_file))
            self.assertEqual(os.listdir(cache), [])
            self.assertEqual(expired_machine.calls, [])
            self.assertEqual(expired_machine.ssh_scripts, [])

            # 2) Stalled download past network_deadline(dead_at): kill installer + child group, no cache or upload.
            stalled_machine = SetupMachine()
            stalled_machine.dead_at = time.time() + cloud_transport.TERMINATE_RESERVE_SECS + 1.5
            t0 = time.monotonic()
            with mock.patch.dict(os.environ, env), \
                 mock.patch.object(cloud_staging, "seed_tla2tools", return_value=False), \
                 mock.patch.object(cloud_staging, "checkout_has_tla2tools", return_value=True):
                with self.assertRaises(cloud_config.InfraError) as raised:
                    cloud_staging.upload_tests_only_third_party(
                        stalled_machine, "a" * 40, {}, root=root, cache_dir=cache)
            elapsed = time.monotonic() - t0
            self.assertIn("timed out", str(raised.exception))
            self.assertLess(elapsed, 10.0)
            self.assertTrue(os.path.exists(curl_pid_file), "fake curl must have started")
            self.assertTrue(os.path.exists(child_pid_file), "grandchild sleep must have started")
            pids = []
            for p in (curl_pid_file, child_pid_file):
                with open(p) as f:
                    pids.append(int(f.read().strip()))
            wait_until = time.monotonic() + 2.0
            for pid in pids:
                alive = True
                while time.monotonic() < wait_until:
                    try:
                        os.kill(pid, 0)
                    except ProcessLookupError:
                        alive = False
                        break
                    time.sleep(0.05)
                if alive:
                    with contextlib.suppress(ProcessLookupError):
                        os.kill(pid, signal.SIGKILL)
                self.assertFalse(alive, f"stalled download process {pid} survived deadline expiry")
            self.assertEqual(os.listdir(cache), [])
            self.assertEqual(stalled_machine.calls, [])
            self.assertEqual(stalled_machine.ssh_scripts, [])

    def test_setup_remote_mainland_uses_chunked_git_and_tests_only_third_party(self):
        machine = SetupMachine()
        machine.region = "ap-shanghai"
        machine.provider.mainland = lambda r: r == "ap-shanghai"
        timings = {}
        with mock.patch.object(cloud_staging, "upload_shallow_git") as git_up, \
             mock.patch.object(cloud_staging, "upload_tests_only_third_party") as tp_up, \
             mock.patch.object(cloud_staging, "log"), \
             mock.patch.object(cloud_staging, "warning") as warn:
            cloud_staging.setup_remote(machine, "a" * 40, "1.93.0", "x86_64", "mirror", "mirror",
                                       timings, third_party_from="remote", third_party_tests_only=True)
        git_up.assert_called_once()
        tp_up.assert_called_once()
        self.assertFalse(any(cmd[:2] == ["git", "push"] for cmd, _ in machine.calls))
        warn.assert_not_called()

    def test_mainland_drifted_community_jar_raises_infra_error_not_system_exit(self):
        machine = SetupMachine()
        machine.region = "ap-shanghai"
        machine.provider.mainland = lambda r: r == "ap-shanghai"
        timings = {}
        with mock.patch.object(cloud_staging, "upload_shallow_git"), \
             mock.patch.object(cloud_staging, "upload_tests_only_third_party",
                               side_effect=dependencies.InstallError("drifted modules.jar")), \
             mock.patch.object(cloud_staging, "log"):
            with self.assertRaises(cloud_config.InfraError) as raised:
                cloud_staging.setup_remote(machine, "a" * 40, "1.93.0", "x86_64", "mirror", "mirror",
                                           timings, third_party_from="remote", third_party_tests_only=True)
        self.assertIn("drifted modules.jar", str(raised.exception))


class EntrypointAdapters(testkit.GuardedTestCase):
    """`run_checked` hands the session the two adapters the phase modules must
    not import (HARNESS-03: a library never imports the CLI). The lookup happens
    when the run starts and not at import, which is why a test that patches the
    live adapter still patches what the boot phase calls."""

    def plan_of(self, ssh_proxy="none"):
        """The (plan, hooks, patched names) `run_checked` builds for one launch.

        Every provider call, the ledger, the two preflights and the session are
        doubles: only the entrypoint's own resolution runs.
        """
        a = cloud_verify.parse_args(["--quick", "--provider", "tencent"])
        provider = mock.MagicMock(min_lifetime_minutes=0, currency="CNY", default_arch="x86_64",
                                  default_regions=["r"], default_ssh_proxy=ssh_proxy, label_suffix="fake")
        provider.offers.return_value = [Offer(0.5, "r", "z", "fake", 2)]
        provider.check_account.return_value = "fake"
        provider.default_types.return_value = ["fake"]
        with mock.patch.object(cloud_verify, "current_owner", return_value="worker"), \
             mock.patch.object(cloud_verify, "git", return_value="a" * 40), \
             mock.patch.object(cloud_verify, "local_toolchain", return_value="1.90"), \
             mock.patch.object(cloud_verify, "clippy_preflight", return_value=(True, "ok", True)), \
             mock.patch.object(cloud_verify, "make_provider", return_value=provider), \
             mock.patch.object(cloud_verify, "LaunchLedger", return_value=mock.MagicMock()), \
             mock.patch.object(cloud_verify, "ensure_local_key", return_value=False) as key, \
             mock.patch.object(cloud_admission, "launch_with_quota_wait") as launch, \
             mock.patch.object(cloud_verify, "Session") as session_cls:
            cloud_verify.run_checked(a, cloud_verify.Cancel())
        return session_cls.call_args.args[1], session_cls.call_args.args[3], session_cls, launch, key

    def test_the_environment_proxy_is_resolved_for_a_provider_that_defaults_to_it(self):
        with mock.patch.dict(os.environ, {"https_proxy": "", "http_proxy": "", "HTTP_PROXY": "",
                                          "HTTPS_PROXY": "http://proxy.test:3128"}):
            plan, _, _, _, _ = self.plan_of(ssh_proxy="auto")
        self.assertEqual(plan.proxy, "proxy.test:3128")
        plan, _, _, _, _ = self.plan_of(ssh_proxy="none")
        self.assertIsNone(plan.proxy)

    def test_run_checked_hands_the_session_its_own_adapters(self):
        plan, hooks, session_cls, launch, key = self.plan_of()
        self.assertIs(hooks.launch, launch)           # the boot phase launches through the live adapter
        self.assertIs(hooks.key, key)
        self.assertEqual((plan.sha, plan.owner), ("a" * 40, "worker"))
        self.assertEqual([o.price for o in plan.offers], [0.5])
        session_cls.return_value.run.assert_called_once()


class DryRun(unittest.TestCase):
    """--dry-run prints the plan and creates nothing (a dry run that called the
    provider's create path would cost a launch to answer a question)."""

    def test_it_plans_renders_both_decisions_and_launches_nothing(self):
        offers = [Offer(0.5, "ap-shanghai", "ap-shanghai-2", "SA5.MEDIUM4", 2, deprioritized=True),
                  Offer(0.4, "ap-shanghai", "ap-shanghai-3", "SA5.SMALL2", 2)]
        self.assertEqual(cloud_setup.offer_lines(cloud_config.rank_offers(offers), "CNY"),
                         ["  spot SA5.SMALL2 (2 vCPUs) ap-shanghai-3: 0.4000 CNY/h",
                          "  spot SA5.MEDIUM4 (2 vCPUs) ap-shanghai-2: 0.5000 CNY/h (tried last)"])
        provider = mock.Mock(min_lifetime_minutes=7, currency="CNY")
        provider.describe_plan.return_value = ["DryRun: would succeed"]
        decision = mock.Mock(ok=True, reason="")
        decision.by_owner.return_value = "worker 1"
        admitter = mock.Mock(market="spot", view_fn=lambda: ([], 0.0), decide=lambda view, rows: decision)
        lines = []
        with mock.patch.object(cloud_setup, "log", side_effect=lines.append):
            cloud_setup.dry_run(cloud_verify.parse_args(["--quick", "--provider", "tencent"]),
                                offers[0], provider, admitter, mock.MagicMock())
        self.assertIn("dry run: DryRun: would succeed", lines)
        self.assertIn("dry run: slots by owner: worker 1", lines)
        self.assertIn("dry run: a launch now would be admitted", lines)
        self.assertEqual(lines[-1], "dry run: nothing launched")
        provider.launch.assert_not_called()


SSH_IP_MOVED = ("ssh: connect to host 1.2.3.4 port 22: Operation timed out\n"
                "rsync: connection unexpectedly closed (0 bytes received so far) [sender]\n"
                "rsync error: unexplained error (code 255) at io.c(228) [sender=3.2.7]\n")
SSH_REACHED = "ubuntu@1.2.3.4: Permission denied (publickey).\n"
RSYNC_VANISHED = "rsync: some files vanished before they could be transferred (code 24) at main.c(1338)\n"

OLD_IP, NEW_IP = "1.202.18.10", "61.149.241.75"
AllowlistProvider = functools.partial(testkit.AccessProvider, ips=(NEW_IP,))


def process(returncode, stderr=""):
    """A completed-child double as subprocess.run returns it (bytes, as the
    transports read them)."""
    return mock.Mock(returncode=returncode, stdout=b"", stderr=stderr.encode())


class OperatorAllowlist(testkit.GuardedTestCase):
    """The ssh transport of a running run depends on a security-group rule that
    is written once, at launch, and never re-checked. These are the two lost
    waves of 2026-10-08/09 as tests: the trigger is this machine's egress
    address moving, the instance and its remote job staying healthy."""

    def setUp(self):
        quiet = mock.patch.object(cloud_allowlist, "log")
        quiet.start()
        self.addCleanup(quiet.stop)
        warn = mock.patch.object(cloud_allowlist, "warning")
        self.warn = warn.start()
        self.addCleanup(warn.stop)
        run = mock.patch.object(subprocess, "run")
        self.child = run.start()
        self.addCleanup(run.stop)

    def machine(self, provider, ips=(OLD_IP,), attach=True):
        m = cloud_transport.Machine(provider, Offer(0.16, "ap-shanghai", "ap-shanghai-5", "SA5.4XLARGE32", 16))
        m.id, m.ip, m.proxy = "ins-1", "1.2.3.4", None
        if attach:
            m.access = cloud_allowlist.SshAccess(provider, m, list(ips), sleep=lambda secs: None)
        return m

    def answers(self, *codes):
        """subprocess.run answers with these exit codes in order (and then the
        last one for ever), with the moved-address stderr on every failure."""
        pending = list(codes)

        def answer(cmd, **kw):
            code = pending.pop(0) if len(pending) > 1 else pending[0]
            return process(code, SSH_IP_MOVED if code else "")
        self.child.side_effect = answer

    def warnings(self):
        return " ".join(str(c.args[0]) for c in self.warn.call_args_list)

    def test_without_the_hook_a_moved_address_is_a_bare_transport_failure(self):
        provider = AllowlistProvider()
        m = self.machine(provider, attach=False)
        self.answers(255)
        self.assertEqual(m.run(["ssh", "-i", "k", "ubuntu@1.2.3.4", "true"]).returncode, 255)
        self.answers(255)
        self.assertEqual(m.run(["rsync", "-az", "-e", "ssh -i k", "src", "ubuntu@1.2.3.4:dst"]).returncode, 255)
        self.answers(128)
        self.assertEqual(m.run(["git", "push", "ssh://ubuntu@1.2.3.4/home/tlx", "rev"]).returncode, 128)
        self.assertEqual((provider.states, provider.writes), ([], []))

    def test_a_changed_operator_ip_recovers_on_the_retry(self):
        provider = AllowlistProvider()
        m = self.machine(provider)
        self.answers(255, 0)
        p = m.run(["rsync", "-az", "-e", "ssh -i k", "src", "ubuntu@1.2.3.4:dst"])
        self.assertEqual(p.returncode, 0)                      # the run continues
        self.assertEqual(provider.writes, [[NEW_IP]])          # once, for the current address
        self.assertEqual(provider.states, ["ins-1"])
        self.assertEqual(self.child.call_count, 2)
        self.assertIn("may be the operator-IP allowlist or a network outage", self.warnings())
        self.assertIn(NEW_IP, self.warnings())
        self.assertIn(OLD_IP, self.warnings())
        self.assertIn("tccli vpc CreateSecurityGroupPolicies", self.warnings())

    def test_the_same_repair_covers_ssh_and_git_over_ssh(self):
        for cmd in (["ssh", "-i", "k", "ubuntu@1.2.3.4", "true"],
                    ["git", "push", "ssh://ubuntu@1.2.3.4/home/tlx", "rev"]):
            with self.subTest(command=cmd[0]):
                provider = AllowlistProvider()
                m = self.machine(provider)
                self.answers(255, 0)
                self.assertEqual(m.run(cmd).returncode, 0)
                self.assertEqual(provider.writes, [[NEW_IP]])

    def test_a_healthy_instance_with_an_unchanged_address_still_gets_the_rule_re_applied(self):
        provider = AllowlistProvider(ips=(OLD_IP,))
        m = self.machine(provider)
        self.answers(255, 0)
        self.assertEqual(m.run(["ssh", "-i", "k", "ubuntu@1.2.3.4", "true"]).returncode, 0)
        self.assertEqual(provider.writes, [[OLD_IP]])

    def test_a_dead_instance_is_not_an_allowlist_problem(self):
        for state in ("gone", "stopped"):
            with self.subTest(state=state):
                self.child.reset_mock()
                provider = AllowlistProvider(state=state)
                m = self.machine(provider)
                self.answers(255)
                self.assertEqual(m.run(["ssh", "-i", "k", "ubuntu@1.2.3.4", "true"]).returncode, 255)
                self.assertEqual(provider.writes, [])
                self.assertEqual(self.child.call_count, 1)     # no retry against a dead host
                self.assertIn(f"reports it {state}", self.warnings())
                self.assertIn("the instance, not the ssh allowlist, is the problem", self.warnings())

    def test_an_unreadable_state_does_not_change_the_group_on_a_guess(self):
        provider = AllowlistProvider(state=None)
        m = self.machine(provider)
        self.answers(255)
        self.assertEqual(m.run(["ssh", "-i", "k", "ubuntu@1.2.3.4", "true"]).returncode, 255)
        self.assertEqual(provider.writes, [])
        self.assertIn("not changing the ssh allowlist on a guess", self.warnings())
        self.assertIn("tccli vpc CreateSecurityGroupPolicies", self.warnings())

    def test_the_provider_budget_is_bounded(self):
        provider = AllowlistProvider()
        m = self.machine(provider)
        self.answers(255)
        for _ in range(20):
            self.assertEqual(m.run(["ssh", "-i", "k", "ubuntu@1.2.3.4", "true"]).returncode, 255)
        self.assertEqual(len(provider.states), cloud_allowlist.MAX_ROUNDS)
        self.assertEqual(len(provider.writes), cloud_allowlist.MAX_ROUNDS)
        self.assertIn("already diagnosed", self.warnings())

    def test_a_retry_loop_gets_one_diagnosis_not_one_per_attempt(self):
        provider = AllowlistProvider(state="gone")
        m = self.machine(provider)
        self.answers(255)
        for _ in range(20):
            m.run(["ssh", "-i", "k", "ubuntu@1.2.3.4", "true"])
        self.assertLessEqual(self.warn.call_count, 2)   # the diagnosis and the budget note, once each
        self.assertEqual(len(provider.states), cloud_allowlist.MAX_ROUNDS)

    def test_a_provider_that_cannot_write_names_the_command_by_hand(self):
        provider = AllowlistProvider(write_error=RuntimeError("UnauthorizedOperation"))
        m = self.machine(provider)
        self.answers(255)
        self.assertEqual(m.run(["ssh", "-i", "k", "ubuntu@1.2.3.4", "true"]).returncode, 255)
        self.assertEqual(self.child.call_count, 1)
        self.assertIn("UnauthorizedOperation", self.warnings())
        self.assertIn("add it by hand", self.warnings())
        self.assertIn("tccli vpc CreateSecurityGroupPolicies", self.warnings())

    def test_a_failure_that_reached_the_host_is_not_an_allowlist_problem(self):
        provider = AllowlistProvider()
        m = self.machine(provider)
        self.child.side_effect = [process(255, SSH_REACHED)]
        self.assertEqual(m.run(["ssh", "-i", "k", "ubuntu@1.2.3.4", "true"]).returncode, 255)
        self.assertEqual((provider.states, provider.writes), ([], []))

    def test_a_transfer_that_failed_for_another_reason_is_left_alone(self):
        provider = AllowlistProvider()
        m = self.machine(provider)
        self.child.side_effect = [process(24, RSYNC_VANISHED)]
        self.assertEqual(m.run(["rsync", "-az", "-e", "ssh -i k", "src", "ubuntu@1.2.3.4:dst"]).returncode, 24)
        self.assertEqual((provider.states, provider.writes), ([], []))

    def test_a_local_command_is_never_an_ssh_allowlist_problem(self):
        provider = AllowlistProvider()
        m = self.machine(provider)
        self.child.side_effect = [process(1, "test_connect ... Connection timed out\n")]
        self.assertEqual(m.run(["target/release/tlx", "check", "spec"]).returncode, 1)
        self.assertEqual((provider.states, provider.writes), ([], []))

    def test_the_transport_shapes_are_recognised(self):
        self.assertTrue(cloud_allowlist.over_ssh(["ssh", "-i", "k", "host", "true"]))
        self.assertTrue(cloud_allowlist.over_ssh(["rsync", "-az", "-e", "ssh -i k", "a", "b"]))
        self.assertTrue(cloud_allowlist.over_ssh(["git", "push", "ssh://ubuntu@h/tlx", "rev"]))
        self.assertFalse(cloud_allowlist.over_ssh(["rsync", "-az", "a", "b"]))       # local copy
        self.assertFalse(cloud_allowlist.over_ssh(["git", "push", "origin", "rev"]))
        self.assertFalse(cloud_allowlist.over_ssh(["python3", "verify.py"]))


class ProviderFixtures:
    """The three provider doubles shared by the provider-side cases."""

    def _with_tccli(self, fake):
        patcher = mock.patch.object(cloud_tencent, "tccli", fake)
        patcher.start()
        self.addCleanup(patcher.stop)
        return fake

    def _with_aliyun(self, responses):
        cli = mock.Mock()
        cli.calls = []
        cli.side_effect = lambda product, api, region=None, *a, **kw: (
            cli.calls.append((product, api, list(a))), responses.get(api, {}))[1]
        patcher = mock.patch.object(cloud_aliyun, "aliyun", cli)
        patcher.start()
        self.addCleanup(patcher.stop)
        return cli

    def _aws(self, ec2):
        aws = cloud_aws.AwsProvider()
        patcher = mock.patch.object(aws, "ec2", return_value=ec2)
        patcher.start()
        self.addCleanup(patcher.stop)
        return aws


class AllowlistProviders(ProviderFixtures, testkit.GuardedTestCase):
    """The provider side of the recovery: the security-group change must only
    ever ADD this machine's current address to this project's own group. No
    rule is revoked, no group is created, nothing is opened to 0.0.0.0/0 and
    another owner's group is never touched."""

    def test_tencent_adds_the_current_address_and_revokes_nothing(self):
        policies = {"SecurityGroupPolicySet": {"Ingress": [
            {"PolicyIndex": 0, "Protocol": "TCP", "Port": "22", "CidrBlock": f"{OLD_IP}/32", "Action": "ACCEPT"},
            {"PolicyIndex": 1, "Protocol": "TCP", "Port": "443", "CidrBlock": f"{OLD_IP}/32", "Action": "ACCEPT"},
            {"PolicyIndex": 2, "Protocol": "TCP", "Port": "2222", "CidrBlock": f"{OLD_IP}/32", "Action": "ACCEPT"}]}}
        f = FakeTccli({"DescribeSecurityGroups": {"SecurityGroupSet": [{"SecurityGroupId": "sg-1"}]},
                       "DescribeSecurityGroupPolicies": policies})
        self._with_tccli(f)
        p = cloud_tencent.TencentProvider()
        m = mock.Mock(region="ap-shanghai", id="ins-1")
        note = p.allow_ssh(m, [NEW_IP])
        self.assertIn("sg-1", note)
        self.assertIn(NEW_IP, note)
        self.assertEqual(f.apis(), ["DescribeSecurityGroups", "DescribeSecurityGroupPolicies", "CreateSecurityGroupPolicies"])
        added = f.calls[2][2]["SecurityGroupPolicySet"]["Ingress"]
        self.assertEqual({(r["Port"], r["CidrBlock"]) for r in added},
                         {(port, f"{NEW_IP}/32") for port in ("22", "443", "2222")})
        self.assertNotIn("0.0.0.0/0", json.dumps(added))
        self.assertNotIn("DeleteSecurityGroupPolicies", f.apis())

    def test_tencent_allow_ssh_is_idempotent(self):
        policies = {"SecurityGroupPolicySet": {"Ingress": [
            {"Protocol": "TCP", "Port": port, "CidrBlock": f"{NEW_IP}/32", "Action": "ACCEPT"}
            for port in ("22", "443", "2222")]}}
        f = FakeTccli({"DescribeSecurityGroups": {"SecurityGroupSet": [{"SecurityGroupId": "sg-1"}]},
                       "DescribeSecurityGroupPolicies": policies})
        self._with_tccli(f)
        m = mock.Mock(region="ap-shanghai", id="ins-1")
        note = cloud_tencent.TencentProvider().allow_ssh(m, [NEW_IP])
        self.assertEqual(f.apis(), ["DescribeSecurityGroups", "DescribeSecurityGroupPolicies"])
        self.assertIn("already present", note)

    def test_tencent_allow_hint_names_the_call_and_never_raises(self):
        f = FakeTccli({"DescribeSecurityGroups": {"SecurityGroupSet": [{"SecurityGroupId": "sg-1"}]}})
        self._with_tccli(f)
        m = mock.Mock(region="ap-shanghai", id="ins-1")
        hint = cloud_tencent.TencentProvider().allow_hint(m, [NEW_IP])
        self.assertIn("tccli vpc CreateSecurityGroupPolicies", hint)
        self.assertIn("--SecurityGroupId sg-1", hint)
        self.assertIn(f"{NEW_IP}/32", hint)
        self._with_tccli(FakeTccli({"DescribeSecurityGroups": cloud_tencent.TencentError("Unauthorized", "no", [])}))
        self.assertIn("CreateSecurityGroupPolicies", cloud_tencent.TencentProvider().allow_hint(m, [NEW_IP]))

    def test_tencent_missing_group_is_an_infra_error_not_a_new_group(self):
        f = self._with_tccli(FakeTccli({"DescribeSecurityGroups": {"SecurityGroupSet": []}}))
        with self.assertRaises(cloud_config.InfraError):
            cloud_tencent.TencentProvider().allow_ssh(mock.Mock(region="ap-shanghai", id="ins-1"), [NEW_IP])
        self.assertEqual(f.apis(), ["DescribeSecurityGroups"])   # nothing was created

    def test_tencent_instance_state(self):
        p = cloud_tencent.TencentProvider()
        m = mock.Mock(region="ap-shanghai", id="ins-1")
        for instance_state, want in ((None, "gone"), ("RUNNING", "running"), ("STOPPED", "stopped"),
                                     ("TERMINATED", "gone"), ("SHUTDOWN", "stopped"), ("PENDING", "running")):
            with self.subTest(state=instance_state):
                inst = [] if instance_state is None else [{"InstanceId": "ins-1", "InstanceState": instance_state}]
                self._with_tccli(FakeTccli({"DescribeInstances": {"InstanceSet": inst}}))
                self.assertEqual(p.instance_state(m), want)

    def test_aliyun_adds_the_current_address_and_revokes_nothing(self):
        perms = {"Permissions": {"Permission": [
            {"IpProtocol": "tcp", "PortRange": port, "SourceCidrIp": f"{OLD_IP}/32"} for port in ("22/22", "443/443", "2222/2222")]}}
        cli = self._with_aliyun({"DescribeVpcs": {"Vpcs": {"Vpc": [{"VpcId": "vpc-1"}]}},
                                 "DescribeSecurityGroups": {"SecurityGroups": {"SecurityGroup": [{"SecurityGroupId": "sg-1"}]}},
                                 "DescribeSecurityGroupAttribute": perms})
        m = mock.Mock(region="cn-hangzhou", id="i-1")
        note = cloud_aliyun.AliyunProvider().allow_ssh(m, [NEW_IP])
        self.assertIn("sg-1", note)
        self.assertEqual([c[1] for c in cli.calls], ["DescribeVpcs", "DescribeSecurityGroups", "DescribeSecurityGroupAttribute",
                                                     "DescribeSecurityGroupAttribute",
                                                     "AuthorizeSecurityGroup", "AuthorizeSecurityGroup", "AuthorizeSecurityGroup"])
        self.assertEqual([c[2][c[2].index("--Direction") + 1] for c in cli.calls if c[1] == "DescribeSecurityGroupAttribute"],
                         ["ingress", "egress"])
        for call in cli.calls[4:]:
            self.assertEqual(call[2][call[2].index("--SourceCidrIp") + 1], f"{NEW_IP}/32")
            self.assertNotIn("Revoke", call[1])

    def test_aliyun_instance_state(self):
        p = cloud_aliyun.AliyunProvider()
        m = mock.Mock(region="cn-hangzhou", id="i-1")
        for status, want in ((None, "gone"), ("Running", "running"), ("Stopped", "stopped"),
                             ("Deleted", "gone"), ("Pending", "running")):
            with self.subTest(status=status):
                inst = [] if status is None else [{"InstanceId": "i-1", "Status": status}]
                self._with_aliyun({"DescribeInstances": {"Instances": {"Instance": inst}}})
                self.assertEqual(p.instance_state(m), want)

    def test_aws_adds_the_current_address_and_revokes_nothing(self):
        sg = {"GroupId": "sg-1", "IpPermissions": [
            {"IpProtocol": "tcp", "FromPort": 22, "ToPort": 22, "IpRanges": [{"CidrIp": f"{OLD_IP}/32"}]}]}
        ec2 = mock.Mock()
        ec2.describe_security_groups.return_value = {"SecurityGroups": [sg]}
        ec2.describe_vpcs.return_value = {"Vpcs": [{"VpcId": "vpc-1"}]}
        aws = self._aws(ec2)
        aws.owner = "test-owner"
        m = mock.Mock(region="ap-northeast-1", id="i-1")
        note = aws.allow_ssh(m, [NEW_IP])
        self.assertIn("sg-1", note)
        ec2.authorize_security_group_ingress.assert_called_once_with(GroupId="sg-1", IpPermissions=[
            {"IpProtocol": "tcp", "FromPort": 22, "ToPort": 22,
             "IpRanges": [{"CidrIp": f"{NEW_IP}/32", "Description": "cloud_verify:test-owner"}]}])
        ec2.revoke_security_group_ingress.assert_not_called()

    def test_aws_instance_state(self):
        patch_botocore = contextlib.nullcontext()
        try:
            from botocore.exceptions import ClientError
        except ModuleNotFoundError:

            class ClientError(Exception):
                def __init__(self, response, operation_name):
                    super().__init__(operation_name)
                    self.response = response

            botocore = types.ModuleType("botocore")
            exceptions = types.ModuleType("botocore.exceptions")
            exceptions.ClientError = ClientError
            botocore.exceptions = exceptions
            patch_botocore = mock.patch.dict(sys.modules, {"botocore": botocore, "botocore.exceptions": exceptions})
        with patch_botocore:
            aws = cloud_aws.AwsProvider()
            m = mock.Mock(region="ap-northeast-1", id="i-1")
            for state, want in (("running", "running"), ("stopped", "stopped"), ("terminated", "gone"),
                                ("shutting-down", "gone"), ("pending", "running")):
                with self.subTest(state=state):
                    ec2 = mock.Mock()
                    ec2.describe_instances.return_value = {"Reservations": [{"Instances": [{"State": {"Name": state}}]}]}
                    with mock.patch.object(aws, "ec2", return_value=ec2):
                        self.assertEqual(aws.instance_state(m), want)
            ec2 = mock.Mock()
            ec2.describe_instances.side_effect = ClientError({"Error": {"Code": "InvalidInstanceID.NotFound"}}, "DescribeInstances")
            with mock.patch.object(aws, "ec2", return_value=ec2):
                self.assertEqual(aws.instance_state(m), "gone")

class AliyunCapacity(testkit.GuardedTestCase):
    """The 200-rule Aliyun limit counts ingress and egress together; only
    ingress rules enter the planner, and capacity refusal happens before any
    authorization write."""

    class CLI:
        def __init__(self, ingress, egress):
            self.ingress, self.egress, self.calls = ingress, egress, []

        def __call__(self, product, api, region=None, *args):
            self.calls.append((api, list(args)))
            if api == "DescribeSecurityGroupAttribute":
                direction = args[list(args).index("--Direction") + 1]
                count = self.ingress if direction == "ingress" else self.egress
                return {"Permissions": {"Permission": [
                    {"IpProtocol": "tcp", "PortRange": "22/22",
                     "SourceCidrIp": f"10.0.{i // 256}.{i % 256}/32",
                     "Description": "cloud_verify:other", "SecurityGroupRuleId": f"sgr-{i}"}
                    for i in range(count)]}}
            if api == "AuthorizeSecurityGroup":
                return {}
            raise AssertionError(f"unexpected Aliyun API {api}")

    def provider(self):
        p = cloud_aliyun.AliyunProvider()
        p.owner = "owner-a"
        p.find_vpc = lambda region: "vpc-1"
        p.find_security_group = lambda region, vpc: "sg-1"
        return p

    def run_case(self, ingress, egress, action):
        cli = self.CLI(ingress, egress)
        p = self.provider()
        with mock.patch.object(cloud_aliyun, "aliyun", cli), \
             mock.patch.object(cloud_aliyun, "log"), mock.patch.object(cloud_aliyun, "warning"), \
             contextlib.redirect_stdout(io.StringIO()):
            if ingress == 197:
                with self.assertRaises(cloud_config.InfraError) as raised:
                    action(p)
                self.assertIn("limit 200", str(raised.exception))
            else:
                action(p)
        writes = [c for c in cli.calls if c[0] == "AuthorizeSecurityGroup"]
        self.assertEqual(len(writes), 0 if ingress == 197 else 3)
        directions = [c[1][c[1].index("--Direction") + 1] for c in cli.calls
                      if c[0] == "DescribeSecurityGroupAttribute"]
        self.assertEqual(directions, ["ingress", "egress"])

    def test_launch_and_recovery_count_outbound_rules_and_refuse_before_writing(self):
        actions = (("launch", lambda p: p.ensure_security_group("cn-hangzhou", "vpc-1", [NEW_IP])),
                   ("recovery", lambda p: p.allow_ssh(mock.Mock(region="cn-hangzhou", id="i-1"), [NEW_IP])))
        for name, action in actions:
            for ingress, egress in ((197, 1), (196, 1)):
                with self.subTest(path=name, ingress=ingress, egress=egress):
                    self.run_case(ingress, egress, action)


class SharedSecurityGroup(ProviderFixtures, testkit.GuardedTestCase):
    """The reconcile a *launch* runs on the shared ssh group.

    `tlx-verify-ssh` is one group per region, used by every owner on this
    machine at the same time. The launch reconcile used to narrow it: it
    computed the rules the launching machine's address needs and revoked every
    other ingress rule as stale. On a shared group that is destructive - a
    launch by one owner took away the operator-IP rule another owner's running
    lane reached its instance with (and, when this machine's egress address
    flaps between three addresses, the launching owner's own earlier one), so
    a healthy lane lost ssh and rsync while its remote job kept running.
    These are that incident and its controls: the reconcile adds what this
    launch needs and revokes only the rules this owner's own launches wrote.
    """

    THIRD_IP = "150.158.149.193"
    A, B = "cloud_verify:owner-a", "cloud_verify:owner-b"

    def egress(self):
        return [{"PolicyIndex": 0, "Protocol": "ALL", "CidrBlock": "0.0.0.0/0", "Action": "ACCEPT"}]

    def revokes(self, f):
        return [c[2]["SecurityGroupPolicySet"]["Ingress"] for c in f.calls if c[0] == "DeleteSecurityGroupPolicies"]

    def added(self, f):
        return [r for c in f.calls if c[0] == "CreateSecurityGroupPolicies"
                for r in c[2]["SecurityGroupPolicySet"].get("Ingress", [])]

    def capture_warnings(self, module):
        """Collect what a provider warns about; returns the messages read so
        far, so a case can assert on what it reported."""
        patched = mock.patch.object(module, "warning")
        fake = patched.start()
        self.addCleanup(patched.stop)
        return lambda: " ".join(str(c.args[0]) for c in fake.call_args_list)


    def tencent(self, ingress):
        return self._with_tccli(FakeTccli({
            "DescribeSecurityGroups": {"SecurityGroupSet": [{"SecurityGroupId": "sg-1"}]},
            "DescribeSecurityGroupPolicies": {"SecurityGroupPolicySet": {"Ingress": ingress, "Egress": self.egress()}}}))

    def tencent_launch(self, f, ips, owner="owner-a"):
        p = cloud_tencent.TencentProvider()
        p.owner = owner
        return p.ensure_security_group("ap-shanghai", ips)

    def test_tencent_a_launch_leaves_the_other_owners_rule_alone(self):
        f = self.tencent([
            {"PolicyIndex": 0, "Protocol": "TCP", "Port": "22", "CidrBlock": f"{OLD_IP}/32",
             "Action": "ACCEPT", "PolicyDescription": self.B},
            {"PolicyIndex": 1, "Protocol": "TCP", "Port": "22", "CidrBlock": f"{NEW_IP}/32",
             "Action": "ACCEPT", "PolicyDescription": self.A}])
        self.assertEqual(self.tencent_launch(f, [NEW_IP]), "sg-1")
        self.assertEqual(self.revokes(f), [])
        self.assertEqual({r["Port"] for r in self.added(f)}, {"443", "2222"})   # 22 already allows NEW_IP

    def test_tencent_a_launch_keeps_its_own_previous_address(self):
        f = self.tencent([
            {"PolicyIndex": 0, "Protocol": "TCP", "Port": "22", "CidrBlock": f"{self.THIRD_IP}/32",
             "Action": "ACCEPT", "PolicyDescription": self.A},
            {"PolicyIndex": 1, "Protocol": "TCP", "Port": "443", "CidrBlock": f"{NEW_IP}/32",
             "Action": "ACCEPT", "PolicyDescription": self.A}])
        self.tencent_launch(f, [NEW_IP])
        self.assertEqual(self.revokes(f), [])
        self.assertEqual({(r["Port"], r["CidrBlock"], r["PolicyDescription"]) for r in self.added(f)},
                         {("22", f"{NEW_IP}/32", self.A), ("2222", f"{NEW_IP}/32", self.A)})

    def test_tencent_a_rule_with_no_owner_is_never_revoked(self):
        f = self.tencent([
            {"PolicyIndex": 0, "Protocol": "TCP", "Port": "22", "CidrBlock": f"{OLD_IP}/32", "Action": "ACCEPT"},
            {"PolicyIndex": 1, "Protocol": "TCP", "Port": "22", "CidrBlock": f"{OLD_IP}/32",
             "Action": "ACCEPT", "PolicyDescription": "cloud_verify"}])
        self.tencent_launch(f, [NEW_IP])
        self.assertEqual(self.revokes(f), [])

    def test_tencent_never_writes_a_world_open_rule(self):
        f = self.tencent([])
        self.tencent_launch(f, ["0.0.0.0"])
        self.assertEqual({r["CidrBlock"] for r in self.added(f)}, {"0.0.0.0/32"})
        said = self.capture_warnings(cloud_tencent)
        f = self.tencent([{"PolicyIndex": 0, "Protocol": "TCP", "Port": "22", "CidrBlock": "0.0.0.0/0",
                           "Action": "ACCEPT"}])
        self.tencent_launch(f, [NEW_IP])
        self.assertEqual(self.revokes(f), [])            # not ours to revoke
        self.assertNotIn("0.0.0.0/0", json.dumps(self.added(f)))
        self.assertIn("0.0.0.0/0", said())
        self.assertIn("open to the world", said())

    def test_tencent_a_detached_checkout_revokes_nothing(self):
        f = self.tencent([{"PolicyIndex": 0, "Protocol": "TCP", "Port": "22", "CidrBlock": f"{self.THIRD_IP}/32",
                           "Action": "ACCEPT", "PolicyDescription": "cloud_verify"}])
        p = cloud_tencent.TencentProvider()
        p.owner = None
        real = cloud_tencent.current_owner
        cloud_tencent.current_owner = lambda required=True: None
        try:
            p.ensure_security_group("ap-shanghai", [NEW_IP])
        finally:
            cloud_tencent.current_owner = real
        self.assertEqual(self.revokes(f), [])


    def aliyun(self, perms):
        return self._with_aliyun({"DescribeVpcs": {"Vpcs": {"Vpc": [{"VpcId": "vpc-1"}]}},
                                  "DescribeSecurityGroups": {"SecurityGroups": {"SecurityGroup": [{"SecurityGroupId": "sg-1"}]}},
                                  "DescribeSecurityGroupAttribute": {"Permissions": {"Permission": perms}}})

    def aliyun_launch(self, cli, ips, owner="owner-a"):
        p = cloud_aliyun.AliyunProvider()
        p.owner = owner
        return p.ensure_security_group("cn-hangzhou", "vpc-1", ips)

    def test_aliyun_a_launch_leaves_the_other_owners_rule_alone(self):
        cli = self.aliyun([
            {"IpProtocol": "tcp", "PortRange": "22/22", "SourceCidrIp": f"{OLD_IP}/32",
             "Description": self.B, "SecurityGroupRuleId": "sgr-b"},
            {"IpProtocol": "tcp", "PortRange": "22/22", "SourceCidrIp": f"{NEW_IP}/32",
             "Description": self.A, "SecurityGroupRuleId": "sgr-a"}])
        self.aliyun_launch(cli, [NEW_IP])
        self.assertEqual([c for c in cli.calls if c[1] == "RevokeSecurityGroup"], [])
        self.assertEqual({c[2][c[2].index("--PortRange") + 1] for c in cli.calls if c[1] == "AuthorizeSecurityGroup"},
                         {"443/443", "2222/2222"})   # 22/22 already allows NEW_IP

    def test_aliyun_a_launch_keeps_its_own_previous_address(self):
        cli = self.aliyun([
            {"IpProtocol": "tcp", "PortRange": "22/22", "SourceCidrIp": f"{self.THIRD_IP}/32",
             "Description": self.A, "SecurityGroupRuleId": "sgr-old"},
            {"IpProtocol": "tcp", "PortRange": "22/22", "SourceCidrIp": f"{OLD_IP}/32",
             "Description": self.B, "SecurityGroupRuleId": "sgr-b"}])
        self.aliyun_launch(cli, [NEW_IP])
        self.assertEqual([c for c in cli.calls if c[1] == "RevokeSecurityGroup"], [])
        for call in (c for c in cli.calls if c[1] == "AuthorizeSecurityGroup"):
            self.assertEqual(call[2][call[2].index("--Description") + 1], self.A)
            self.assertNotIn("0.0.0.0/0", " ".join(call[2]))


    def aws(self, permissions):
        ec2 = mock.Mock()
        ec2.describe_security_groups.return_value = {"SecurityGroups": [{"GroupId": "sg-1", "IpPermissions": permissions}]}
        return self._aws(ec2), ec2

    def test_aws_a_launch_leaves_the_other_owners_rule_alone(self):
        aws, ec2 = self.aws([{"IpProtocol": "tcp", "FromPort": 22, "ToPort": 22, "IpRanges": [
            {"CidrIp": f"{OLD_IP}/32", "Description": self.B},
            {"CidrIp": f"{NEW_IP}/32", "Description": self.A}]}])
        aws.owner = "owner-a"
        aws.ensure_security_group(ec2, "vpc-1", [NEW_IP])
        ec2.revoke_security_group_ingress.assert_not_called()
        ec2.authorize_security_group_ingress.assert_not_called()

    def test_aws_a_launch_keeps_its_own_previous_address(self):
        aws, ec2 = self.aws([
            {"IpProtocol": "tcp", "FromPort": 22, "ToPort": 22, "IpRanges": [
                {"CidrIp": f"{OLD_IP}/32", "Description": self.A},
                {"CidrIp": "10.0.0.0/8"}]}])          # untagged: never revoked
        aws.owner = "owner-a"
        aws.ensure_security_group(ec2, "vpc-1", [NEW_IP])
        ec2.revoke_security_group_ingress.assert_not_called()
        ec2.authorize_security_group_ingress.assert_called_once_with(GroupId="sg-1", IpPermissions=[
            {"IpProtocol": "tcp", "FromPort": 22, "ToPort": 22,
             "IpRanges": [{"CidrIp": f"{NEW_IP}/32", "Description": self.A}]}])

if __name__ == "__main__":
    unittest.main()
