#!/usr/bin/env bash
# Fetch test-only dependencies into third_party/ (mirrors tlaplus/Examples CI deps).
#
# third_party/ is shared with every linked worktree, which reaches it through a
# symlink. Only the checkout that owns the tree may install into it, the whole
# fetch runs under the one installer lock of scripts/dependencies.py, and every
# artifact is staged next to its target and renamed into place, so a failed or
# interrupted fetch never leaves a partial final file (HARNESS-15).
set -euo pipefail
tests_only=false
dest=""
seed_from=""
while [ "$#" -gt 0 ]; do
  case "$1" in
    --tests-only) tests_only=true; shift ;;
    --dest)
      [ "$#" -ge 2 ] && [ -n "$2" ] || { echo "fetch-deps: --dest requires a directory" >&2; exit 2; }
      dest="$2"; shift 2 ;;
    --seed-from)
      [ "$#" -ge 2 ] && [ -n "$2" ] || { echo "fetch-deps: --seed-from requires a directory" >&2; exit 2; }
      seed_from="$2"; shift 2 ;;
    -h|--help)
      echo "Usage: scripts/fetch-deps.sh [--tests-only] [--dest DIR] [--seed-from DIR] (omit the Examples corpus for CI/spec tests)"
      exit 0 ;;
    *) echo "Unknown option: $1" >&2; exit 2 ;;
  esac
done
orig_pwd="$(pwd)"
self="$(cd "$(dirname "$0")" && pwd)/$(basename "$0")"
root="$(cd "$(dirname "$self")/.." && pwd)"
if [ -n "$dest" ]; then
  dest="$(python3 -c 'import os, sys; print(os.path.abspath(os.path.join(sys.argv[1], sys.argv[2])))' "$orig_pwd" "$dest")"
fi
if [ -n "$seed_from" ]; then
  seed_from="$(python3 -c 'import os, sys; print(os.path.abspath(os.path.join(sys.argv[1], sys.argv[2])))' "$orig_pwd" "$seed_from")"
fi
cd "$root"
if [ -n "$dest" ]; then
  if ! $tests_only; then
    echo "fetch-deps: --dest requires --tests-only" >&2
    exit 2
  fi
  python3 - "$root" "$dest" <<'PY'
import os, sys
root, dest = sys.argv[1], sys.argv[2]
shared = os.path.join(root, "third_party")
for a, b in ((os.path.realpath(dest), os.path.realpath(shared)),
             (os.path.abspath(dest), os.path.abspath(shared))):
    try:
        if os.path.commonpath([a, b]) == b:
            sys.stderr.write("fetch-deps: --dest must be a private directory outside third_party/\n")
            sys.exit(2)
    except ValueError:
        pass
PY
else
  if [ -z "${FETCH_DEPS_LOCKED:-}" ]; then
    reexec=(python3 scripts/dependencies.py run -- env FETCH_DEPS_LOCKED=1 bash "$self")
    if $tests_only; then reexec+=(--tests-only); fi
    if [ -n "$seed_from" ]; then reexec+=(--seed-from "$seed_from"); fi
    exec "${reexec[@]}"
  fi
  dest="$root/third_party"
fi

deps() { python3 "$root/scripts/dependencies.py" "$@"; }

mkdir -p "$dest"
cd "$dest"

# fetch_url URL FILE: download a URL into FILE, retrying transient failures.
# GitHub serves release assets through a short-lived signed URL, so a request
# can fail with HTTP 618 (jwt:expired) or a dropped connection and succeed on a
# fresh attempt; retry those instead of failing the whole fetch (a sanitizers
# run once died on 618 for the CommunityModules asset). --retry-all-errors
# covers non-standard statuses such as 618 that --retry alone ignores.
fetch_url() {
  curl -sSfL --retry 5 --retry-all-errors --retry-delay 2 --retry-max-time 120 \
    -o "$2" "$1"
}

# download URL FILE: stage in the target directory, require a non-empty body,
# then publish with one rename; FILE is untouched unless the body is complete.
download() {
  url="$1"; file="$2"
  if [ -e "$file" ]; then return 0; fi
  mkdir -p "$(dirname "$file")"
  tmp="$(mktemp "$(dirname "$file")/.$(basename "$file").XXXXXX")"
  if ! fetch_url "$url" "$tmp" || [ ! -s "$tmp" ]; then
    rm -f "$tmp"
    echo "fetch-deps: failed or empty download: $url" >&2
    return 1
  fi
  mv -f "$tmp" "$file"
}

# tla2tools.jar is the TLC oracle baseline: only the exact bytes declared in
# scripts/dependencies.py (TLA2TOOLS_PIN) may be installed or kept (DOC-09). The
# v1.8.0 release asset has been re-uploaded with another revision, so a download
# is verified before it is published and an existing jar is verified instead of
# trusted; a mismatch is refused, never silently used.
tla2tools() {
  file=tla2tools.jar
  if [ -e "$file" ]; then
    if ! deps verify-jar "$file"; then
      echo "fetch-deps: refusing an existing $file that is not the declared baseline;" >&2
      echo "  remove it to download the pinned bytes, or restore the pinned jar:" >&2
      echo "  scripts/dependencies.py pin" >&2
      return 1
    fi
    return 0
  fi
  # The upstream release URL is mutable. The repository retains the exact
  # oracle bytes used by the cached results; verify them before publication.
  bundled="$root/tests/deps/tla2tools.jar"
  if [ ! -f "$bundled" ] && [ -n "$seed_from" ] && [ -f "$seed_from/tla2tools.jar" ]; then
    bundled="$seed_from/tla2tools.jar"
  fi
  if [ -f "$bundled" ]; then
    deps verify-jar "$bundled"
    tmp="$(mktemp .tla2tools.XXXXXX)"
    cp "$bundled" "$tmp"
    deps verify-jar "$tmp"
    mv "$tmp" "$file"
    return
  fi
  url="$(deps pin url)"
  tmp="$(mktemp "$(dirname "$file")/.$(basename "$file").XXXXXX")"
  if ! fetch_url "$url" "$tmp" || [ ! -s "$tmp" ]; then
    rm -f "$tmp"
    echo "fetch-deps: failed or empty download: $url" >&2
    return 1
  fi
  if ! deps verify-jar "$tmp"; then
    rm -f "$tmp"
    echo "fetch-deps: refusing the bytes served by $url for $file" >&2
    return 1
  fi
  mv -f "$tmp" "$file"
}
tla2tools

# third_party/Examples is installed through the shared dependency service
# (EXAMPLES_PIN, staging, verification, publish and rollback live in
# scripts/dependencies.py, HARNESS-15); the installer is called here under the
# outer installer lock and reused without locking twice.
if ! $tests_only; then
  deps install-examples
fi

# The Examples models whose manifest runtime is above 700 s (the huge tier of
# scripts/corpus.py: `corpus.py list --tier huge`) are for the cloud runs only; the
# external corpora (corpus/external.json) are fetched by scripts/fetch-external.py.
# third_party/community/modules.jar is part of every TLC baseline's input digest
# (benchmarking/baselines.py), so it is pinned like tla2tools.jar: only the bytes
# declared in scripts/dependencies.py (COMMUNITY_MODULES_PIN) may be installed or
# kept. The release URL is immutable by tag while `releases/latest` is not, so a
# download is verified before publication and an existing jar is verified instead
# of trusted (DOC-09, HARNESS-15).
community() {
  file=community/modules.jar
  if [ -e "$file" ]; then
    if ! deps verify-community "$file"; then
      echo "fetch-deps: refusing an existing $file that is not the declared CommunityModules baseline;" >&2
      echo "  remove third_party/community to reinstall the pinned release, or restore:" >&2
      echo "  scripts/dependencies.py pin-community" >&2
      return 1
    fi
    return 0
  fi
  if [ -d community ]; then
    echo "fetch-deps: third_party/community exists without a verified $file;" >&2
    echo "  remove third_party/community to reinstall the pinned CommunityModules release" >&2
    return 1
  fi
  url="$(deps pin-community url)"
  src="$url"
  staged="$(mktemp -d .community.XXXXXX)"
  if [ -n "$seed_from" ] && [ -f "$seed_from/community/modules.jar" ]; then
    src="$seed_from/community/modules.jar"
    cp "$src" "$staged/modules.jar"
  elif ! download "$url" "$staged/modules.jar"; then
    rm -rf "$staged"
    return 1
  fi
  if ! deps verify-community "$staged/modules.jar"; then
    rm -rf "$staged"
    echo "fetch-deps: refusing the bytes served by $src for $file" >&2
    return 1
  fi
  (cd "$staged" && unzip -q -o modules.jar '*.tla' -d .)
  mv "$staged" community
}
community

if [ ! -d tlapm ]; then
  staged="$(mktemp -d .tlapm.XXXXXX)"
  if [ -n "$seed_from" ] && [ -d "$seed_from/tlapm/library" ] \
     && find "$seed_from/tlapm/library" -name '*.tla' -print -quit | grep -q .; then
    cp -R "$seed_from/tlapm/library" "$staged/library"
    mv "$staged" tlapm
  else
    if ! download https://github.com/tlaplus/tlapm/archive/main.tar.gz "$staged/main.tar.gz" \
       || ! tar -xzf "$staged/main.tar.gz" -C "$staged"; then
      rm -rf "$staged"
      exit 1
    fi
    mv "$staged/tlapm-main" tlapm
    rm -rf "$staged"
  fi
fi

for m in Apalache Variants Option; do
  if [ ! -e "apalache/$m.tla" ] && [ -n "$seed_from" ] && [ -s "$seed_from/apalache/$m.tla" ]; then
    mkdir -p apalache
    tmp="$(mktemp "apalache/.$m.tla.XXXXXX")"
    cp "$seed_from/apalache/$m.tla" "$tmp"
    mv -f "$tmp" "apalache/$m.tla"
  else
    download "https://raw.githubusercontent.com/apalache-mc/apalache/main/src/tla/$m.tla" "apalache/$m.tla"
  fi
done
echo ok
