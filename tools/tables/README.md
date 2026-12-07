# Compact unbounded-family generators and checkers

Both former giant long-range tables (`SG5LongPacked`, 697 shards / 802,510 rows; and `SGZLongPacked`, 787 shards / 905,511 rows) have been retired and replaced by self-contained projection sidegame proofs:

- **`tools/tables/sg5zero/`** (`C4W5.Compact.SG5Zero`, proving `g5_tight` and `g5_mid`):
  - `sg5.py` — self-contained decision controller (197 tight / 258 mid branch nodes)
  - `check.py` — independent finite-closure checker for all four regimes (`N=12/14`, `M=1` and `N=14/16`, `M=3`, 112,900 projected records total)
  - `export_lean_banks.py` — deterministic Lean 4 bank/shard generator producing all 68 `C0`–`C3` modules (`c4w5-sg5zero-source.zip`)
  - `replay.cpp` — independent C++ full-branch board replayer
- **`tools/tables/sgzzero/`** (`C4W5.Compact.SGZZero`, proving `g5_wide`):
  - `sgz.py` — self-contained wide-regime decision controller
  - `check.py` — independent finite-closure checker for both regimes (`N=14` fixed and `N=16` stretch, 144,249 projected records total)
  - `export_lean_banks.py` — deterministic Lean 4 bank/shard generator producing all 81 `Z0`–`Z1` modules (`c4w5-sgzzero-source.zip`)
  - `replay.cpp` — independent C++ full-branch board replayer

Running `python3 scripts/check_tables.py` from the repository root runs both independent Python finite-closure checkers with no external archive downloads. The historical `STop`, `SG5`, and `SGZ5R` table archives remain archived on the `v1.0.0` and `v1.1.0` releases for citation.

[Reproduction instructions](../../docs/reproduction.md) · [Upstream fingerprints](../../receipts/upstream-sources.json)
