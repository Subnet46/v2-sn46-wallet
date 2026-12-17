# sn46-wallet

Customer money inside one router, as pure logic: the leases a router holds from the ledger, the
holds it admits against them, and the spool that carries every settlement back to the ledger.

No I/O: the clock is an argument, the spool is a byte slice, the ledger is the caller.

- `book::LeaseBook`: every customer's lease on one router; a `Hold` is granted against it and is
  settled or released exactly once.
- `sizing`: when to ask the ledger for more, how much, and how much the ledger should grant.
- `spool`: segment files of fixed 256-byte settlement records (`record`, from `sn46-types`), and a
  replay that survives torn tails and corruption.
- `batch::Batcher`: the batch writer as a state machine; settlements and lease returns travel in one
  order, so a return never overtakes the charges before it.
- `wallet::Wallet`: the book and the batcher as one value, with the line of records that wait for
  a spare place in the queue. What a router drives; it does the file and network I/O itself.

## Build and test

```sh
cargo test
cargo +nightly fuzz run book_model   # also batcher, crash_recover, spool_replay
```

The `test-support` feature (`Hold::forge_for_tests`) is for test builds only. Full house checks:
`scripts/check-rust-quality.py --root <this clone>` from the v2 workspace.

Used by `sn46-router`, `v2-sn46-flow` and `v2-sn46-ledger`. Decisions: ADR 0006 (leases and spool),
0007 (who pays), 0025 (settlement durable before the end marker).
