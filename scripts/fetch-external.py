#!/usr/bin/env python3
"""CLI entrypoint for modelcheck.external_fetch: fetch the external TLA+ corpora.

See scripts/modelcheck/external_fetch.py for the manifest format and options.
"""
from modelcheck.external_fetch import main

if __name__ == "__main__":
    raise SystemExit(main())
