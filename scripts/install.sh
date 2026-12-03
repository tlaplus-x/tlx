#!/bin/sh
# Install a checksum-verified pre-built tlx binary from GitHub Releases.
#
# POSIX sh only (no bashisms, no TLX_* environment variables); every download is
# staged in a temporary directory, checked against SHA256SUMS and published with
# one atomic rename so a failed install never disturbs an existing binary.
set -eu

PROG=tlx-installer

usage() {
    cat <<'EOF'
Install a checksum-verified pre-built tlx binary from GitHub Releases.

Usage:
  install.sh [options]

Options:
  --version <X.Y.Z|latest>  Release to install (default: latest).
  --dir <DIR>               Install directory (default: $HOME/.local/bin).
  --repo <OWNER/REPO>       Release repository (default: tlaplus-x/tlx).
  --base-url <URL>          Download root (default: https://github.com).
  -h, --help                Print this help and exit.

Supported platforms: macOS arm64 and Linux x86_64 / arm64 (glibc builds).
Windows, macOS x86_64 and musl Linux are not supported.
EOF
}

die() {
    printf '%s: error: %s\n' "$PROG" "$*" >&2
    exit 1
}

usage_die() {
    printf '%s: error: %s\n' "$PROG" "$*" >&2
    printf "Try '%s --help'.\n" "$PROG" >&2
    exit 2
}

parse_args() {
    while [ $# -gt 0 ]; do
        case "$1" in
        --version)
            [ $# -ge 2 ] || usage_die "option --version requires a value"
            version=$2
            shift 2
            ;;
        --dir)
            [ $# -ge 2 ] || usage_die "option --dir requires a value"
            install_dir=$2
            shift 2
            ;;
        --repo)
            [ $# -ge 2 ] || usage_die "option --repo requires a value"
            repo=$2
            shift 2
            ;;
        --base-url)
            [ $# -ge 2 ] || usage_die "option --base-url requires a value"
            base_url=$2
            shift 2
            ;;
        -h | --help)
            usage
            exit 0
            ;;
        -*)
            usage_die "unknown option: $1"
            ;;
        *)
            usage_die "unexpected argument: $1"
            ;;
        esac
    done
}

validate_args() {
    case "$version" in
    latest) ;;
    *)
        if ! printf '%s\n' "$version" |
            grep -Eq '^v?[0-9]+\.[0-9]+\.[0-9]+(-[0-9A-Za-z.-]+)?$'; then
            usage_die "invalid --version '$version' (expected X.Y.Z or latest)"
        fi
        ;;
    esac

    if ! printf '%s\n' "$repo" |
        grep -Eq '^[A-Za-z0-9_.-]+/[A-Za-z0-9_.-]+$'; then
        usage_die "invalid --repo '$repo' (expected OWNER/REPO)"
    fi

    [ -n "$install_dir" ] || usage_die "--dir must not be empty"

    while [ "$base_url" != "${base_url%/}" ]; do
        base_url=${base_url%/}
    done
    [ -n "$base_url" ] || usage_die "--base-url must not be empty"
}

detect_target() {
    os=$(uname -s)
    arch=$(uname -m)
    case "$os" in
    Darwin)
        case "$arch" in
        arm64 | aarch64) target=aarch64-apple-darwin ;;
        *) usage_die "unsupported platform: $os/$arch; pre-built binaries support macOS arm64" ;;
        esac
        ;;
    Linux)
        case "$arch" in
        x86_64 | amd64) target=x86_64-unknown-linux-gnu ;;
        aarch64 | arm64) target=aarch64-unknown-linux-gnu ;;
        *) usage_die "unsupported platform: $os/$arch; pre-built binaries support Linux x86_64 and arm64" ;;
        esac
        if command -v ldd >/dev/null 2>&1 && ldd --version 2>&1 | grep -qi musl; then
            usage_die "unsupported platform: $os/$arch with musl libc; pre-built Linux binaries require glibc (gnu). Build from source instead: cargo install tlx"
        fi
        ;;
    *)
        usage_die "unsupported platform: $os/$arch; pre-built binaries support macOS arm64 and Linux x86_64 / arm64"
        ;;
    esac
}

resolve_tag() {
    if [ "$version" = latest ]; then
        effective=$(curl -fsSLI -o /dev/null -w '%{url_effective}' \
            "${base_url}/${repo}/releases/latest") ||
            die "could not resolve the latest release tag from ${base_url}/${repo}"
        tag=${effective##*/releases/tag/}
        if ! printf '%s\n' "$tag" |
            grep -Eq '^v[0-9]+\.[0-9]+\.[0-9]+(-[0-9A-Za-z.-]+)?$'; then
            die "could not resolve a release tag from '${effective}'"
        fi
    else
        tag="v${version#v}"
    fi
}

sha256_file() {
    if command -v sha256sum >/dev/null 2>&1; then
        sha256sum "$1" | awk '{ print $1 }'
    elif command -v shasum >/dev/null 2>&1; then
        shasum -a 256 "$1" | awk '{ print $1 }'
    else
        die "neither sha256sum nor shasum is available to verify the download"
    fi
}

verify_checksum() {
    archive_name=$1
    archive_path=$2
    sums_file=$3

    expected=$(awk -v want="$archive_name" '
        {
            name = $2
            sub(/^\*/, "", name)
            if (name == want) {
                print $1
            }
        }' "$sums_file")
    [ -n "$expected" ] || die "SHA256SUMS has no entry for ${archive_name}"

    case "$expected" in
    *[!0-9a-f]*) die "malformed SHA-256 digest for ${archive_name} in SHA256SUMS" ;;
    esac
    if [ "${#expected}" -ne 64 ]; then
        die "malformed SHA-256 digest for ${archive_name} in SHA256SUMS"
    fi

    actual=$(sha256_file "$archive_path")
    if [ "$actual" != "$expected" ]; then
        die "checksum mismatch for ${archive_name}: SHA256SUMS says ${expected}, downloaded file is ${actual}"
    fi
}

main() {
    version=latest
    install_dir="${HOME:-}/.local/bin"
    repo=tlaplus-x/tlx
    base_url=https://github.com

    parse_args "$@"
    validate_args
    detect_target
    resolve_tag

    archive="tlx-${target}-${tag}.tar.gz"
    unpacked="tlx-${target}-${tag}"

    tmp_dir=$(mktemp -d "${TMPDIR:-/tmp}/tlx-install.XXXXXX") ||
        die "could not create a temporary directory"
    staged=
    trap 'rm -rf "$tmp_dir"; [ -z "$staged" ] || rm -f "$staged"' EXIT

    archive_path="${tmp_dir}/${archive}"
    sums_path="${tmp_dir}/SHA256SUMS"
    release_url="${base_url}/${repo}/releases/download/${tag}"

    curl -fsSL -o "$archive_path" "${release_url}/${archive}" ||
        die "could not download ${release_url}/${archive}"
    curl -fsSL -o "$sums_path" "${release_url}/SHA256SUMS" ||
        die "could not download ${release_url}/SHA256SUMS"

    verify_checksum "$archive" "$archive_path" "$sums_path"

    mkdir -p "${tmp_dir}/extract"
    tar -xzf "$archive_path" -C "${tmp_dir}/extract" ||
        die "could not unpack ${archive}"

    unpacked_bin="${tmp_dir}/extract/${unpacked}/tlx"
    if [ ! -f "$unpacked_bin" ] || [ ! -s "$unpacked_bin" ]; then
        die "archive ${archive} does not contain a non-empty ${unpacked}/tlx"
    fi

    mkdir -p "$install_dir" || die "could not create ${install_dir}"
    # Allocate the staging path rather than predicting it: the EXIT trap and the
    # copy may only touch a name this run created (HARNESS-10).
    staged=$(mktemp "${install_dir}/.tlx.tmp.XXXXXX") ||
        die "could not create a staging file in ${install_dir}"
    cp "$unpacked_bin" "$staged" || die "could not stage the binary in ${install_dir}"
    chmod 0755 "$staged"
    "$staged" check -h >/dev/null || die "the downloaded binary failed its self-check"
    mv -f "$staged" "${install_dir}/tlx" || die "could not install ${install_dir}/tlx"
    staged=

    printf 'Installed tlx %s to %s\n' "$tag" "${install_dir}/tlx"
    case ":${PATH:-}:" in
    *":${install_dir}:"*) ;;
    *) printf 'Add %s to your PATH to run tlx from any directory.\n' "$install_dir" >&2 ;;
    esac
}

main "$@"
