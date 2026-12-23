"""Git execution without caller policy: retain stdout, stderr and exit status.

Adapters own decoding, whitespace and rejection policy. Checked failures use
CalledProcessError with the same bytes/text payloads as successful results.
"""
import subprocess


def run(*args, cwd=None, text=True, check=False, input=None, capture_output=True, timeout=None):
    """Return a CompletedProcess; never strip output or reinterpret an exit code."""
    options = dict(cwd=cwd, text=text, check=check, input=input, capture_output=capture_output)
    if timeout is not None:
        options["timeout"] = timeout
    return subprocess.run(["git", *args], **options)


def git_text(*args, cwd=None, check=True, strip=True, input=None):
    """Git's text output, optionally whitespace-stripped; checked by default."""
    output = run(*args, cwd=cwd, text=True, check=check, input=input).stdout
    return output.strip() if strip else output


def git_bytes(*args, cwd=None, check=True, input=None):
    """Git's raw bytes output, checked by default."""
    return run(*args, cwd=cwd, text=False, check=check, input=input).stdout


def git_optional(*args, cwd=None):
    """Git's stripped text output, or None when git refused the request."""
    p = run(*args, cwd=cwd, text=True)
    return p.stdout.strip() if p.returncode == 0 else None
