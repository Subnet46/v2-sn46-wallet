# sn46-wallet

DRAFT: customer money in one router. Leases, holds, the settlement spool and its batch writer. No I/O.

Split out of `sn46-router` with its history (ADR 0023); the services pin it by git revision.

Separate workspaces nested here: `fuzz/`.

Checks: `../../scripts/check-rust-quality.py --root <this clone>` from the v2 workspace (fmt, house rules, clippy, tests, canary build, nested builds). House style: sn46-shared's `STYLE.md`.
