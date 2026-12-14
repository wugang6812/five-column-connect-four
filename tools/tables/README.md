# Archived `v1.2.0`–`v1.3.4` static-projection benchmark generators & checkers

> **Superseded in `v1.4.0`:** Both `SG5Zero` (60 shards) and `SGZZero` (77 shards) have been completely retired from the active Lean proof and replaced by the 100-module, **0-shard, 0-table** pure-analytic closure [`C4W5.Compact.LongWallZero`](../../lean/C4W5/Compact/LongWallZero.lean) (`Phase5.PreUCap.from_G`). The self-contained Python controllers and C++ replayers below are retained as an archived reference benchmark for the reusable $D \le 8$ union/intersection static-projection methodology (whose Lean sources remain archived under tag `v1.3.4`).

In `v1.2.0`–`v1.3.4`, these self-contained projection sidegame benchmarks retired both former giant long-range tables (`SG5LongPacked`, 697 shards / 802,510 rows; and `SGZLongPacked`, 787 shards / 905,511 rows):

- **`tools/tables/sg5zero/`** (archived `v1.2.0`–`v1.3.4` `C4W5.Compact.SG5Zero`, proving `g5_tight` and `g5_mid`):
  - `sg5.py` — self-contained decision controller (197 tight / 258 mid branch nodes)
  - `check.py` — independent finite-closure checker for all four regimes (`N=12/14`, `M=1` and `N=14/16`, `M=3`, 112,900 projected records total)
  - `export_lean_banks.py` — deterministic Lean 4 bank/shard generator for the archived 68 `C0`–`C3` modules (`v1.3.4` `c4w5-sg5zero-source.zip`)
  - `replay.cpp` — independent C++ full-branch board replayer
- **`tools/tables/sgzzero/`** (archived `v1.2.0`–`v1.3.4` `C4W5.Compact.SGZZero`, proving `g5_wide`):
  - `sgz.py` — self-contained wide-regime decision controller
  - `check.py` — independent finite-closure checker for both regimes (`N=14` fixed and `N=16` stretch, 144,249 projected records total)
  - `export_lean_banks.py` — deterministic Lean 4 bank/shard generator for the archived 81 `Z0`–`Z1` modules (`v1.3.4` `c4w5-sgzzero-source.zip`)
  - `replay.cpp` — independent C++ full-branch board replayer

Running `python3 scripts/check_tables.py` from the repository root runs the active `tools/edge/` verifiers together with both archived Python reference closure checkers with no external archive downloads. Historical table releases remain archived under tags `v1.0.0`–`v1.3.4` for citation.

[Reproduction instructions](../../docs/reproduction.md) · [LongWallZero acceptance receipt](../../receipts/LONG_WALL_ZERO_ACCEPTANCE.json) · [Upstream fingerprints](../../receipts/upstream-sources.json)
