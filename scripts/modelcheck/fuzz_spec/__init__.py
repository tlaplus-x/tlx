"""State-fuzz library with explicit state contracts.

``model`` owns specs/actions; ``shapes`` and ``expressions`` adapt expression
contracts to bounded state spaces; ``generation`` preserves the per-spec random
stream; ``render`` owns artifact bytes; ``judgment`` owns state-level comparison
and known-defect recognition; ``runner`` owns bounded execution and recovery.
Expression-level value/error judgments stay in ``modelcheck.fuzz_expr``.
``minimization`` owns ordered shrinking; ``artifacts`` owns persistence/report
bytes; ``replay`` owns saved oracle execution; ``campaign`` owns bounded admission
and aggregation. The command entrypoint owns parsing and provisioning only.
"""
