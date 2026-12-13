# Reproducing version 1.3.4

Use Git, Python 3.11 or later, and the Lean toolchain selected by `lean/lean-toolchain`. The released toolchain is Lean 4.34.0-rc2, commit `6a10ac8c22beadecabdbb0919c2b50214762f91d`. Mathlib is pinned at `cecebc3014fd27da46b2899d7639ea643a444a51`. Run the following commands from the clone's root.

```sh
git clone --branch v1.3.4 https://github.com/wugang6812/five-column-connect-four.git
cd five-column-connect-four
python3 scripts/verify.py deps
python3 scripts/verify.py quick --jobs 2
```

### What each replay establishes

| Command | Work done on your machine |
| --- | --- |
| `sources` | Download seven source archives (`edge`, `edge_v131`, `finite`, `odd`, `sg3`, `sg5zero`, `sgzzero`, all byte-identical to `v1.3.1`–`v1.3.3`). Verify all 1,452 Lean files against the per-module SHA-256 inventory. Requires only Python. |
| `quick` | On x86-64 Linux, also verify and import 1,364 pinned Lean objects (`c4w5-linux-x86_64-replay-cache.zip`, byte-identical to `v1.3.1`–`v1.3.3`). Cold-build all 88 remaining modules from the released sources — including the entire 7-module analytic `STopZero` proof (now using the 4-line parity invariant `SG.inSafe` with zero bitmap), all 17 hand-written `SG5Zero`/`SGZZero` theory/entry modules, all 40 `C4W5.Edge` companion theory/entry modules (including the 4 pure-analytic `v1.3.2` exact obstruction modules `ObstructionEasy`, `ObstructionBLtD`, `ObstructionBGtD`, `ObstructionExact`), the game rules, `Contracts`, `SG3LongPacked.Main`, the compact even-height proof, the odd-height assembly, the no-ceiling proof, and the unified theorem. |
| `full` | Compile all 1,452 project modules in a fresh object directory from the verified sources. The external Lean distribution and locked Mathlib dependencies are shared with the quick replay. No project object is imported from the release cache. |

Both Lean modes end by starting another Lean process on `CheckEndpoints.lean`. It type-checks the exact mathematical statements and reports the transitive axiom dependencies of all 44 public declarations (3 Paper 1 unified draw declarations, 11 `v1.3.0` companion declarations, 21 `v1.3.1` declarations, and 9 `v1.3.2` exact obstruction declarations). The checker requires every axiom set to be a non-empty subset of `{propext, Classical.choice, Quot.sound}`. Source and binary hashes establish byte identity. The Lean runs establish the corresponding proof claims.

For a cold project build use `python3 scripts/verify.py full --jobs 2` (or `--jobs 4` on machines with >=16 GB RAM). Each process uses the logical cores visible to it. Lower the process count to 1 if memory is tight. Each run writes its own build directory, logs, and a machine-readable `acceptance.json` under `.replay/`. That directory can be removed after saving any receipts you want to keep.

### Offline verification

Prepare the pinned Lean toolchain and Mathlib packages once with `deps`. Download the seven `c4w5-*-source.zip` files from the tagged Release. For quick replay also download `c4w5-linux-x86_64-replay-cache.zip`. Place the files in one directory and run:

```sh
python3 scripts/verify.py sources --assets /path/to/files
python3 scripts/verify.py quick --assets /path/to/files
# Or compile every project module using only the seven source archives.
python3 scripts/verify.py full --assets /path/to/files
```

The download step verifies the archive before extraction, then verifies each Lean file. Generated modules are installed at their real import paths beneath `lean/`. A locally edited file causes an error. Use a fresh clone for replay while developing modifications in another checkout.

### Self-contained generators, archives, and receipts

In `v1.2.0`, both remaining giant long-range tables from `v1.0.0`/`v1.1.0` (`SG5LongPacked` with 697 shards and `SGZLongPacked` with 787 shards, together with 24 obsolete `CapTransfer`/`ZoneEnd` support modules and 74 MB of legacy `SOURCE_ONLY` archives) were retired and replaced by `C4W5.Compact.SG5Zero` (60 shards, 112,900 projected records) and `C4W5.Compact.SGZZero` (77 shards, 144,249 projected valuations). All 17 hand-written soundness, geometry, exit, and checker modules live directly in Git; the 68 generated `SG5Zero` and 81 generated `SGZZero` bank/shard/main modules are distributed in `c4w5-sg5zero-source.zip` (4.03 MB) and `c4w5-sgzzero-source.zip` (5.15 MB) and can be deterministically regenerated bit-for-bit from the ~20 KB self-contained Python controllers under `tools/tables/sg5zero/` and `tools/tables/sgzzero/`.

- Run `python3 scripts/check_tables.py` (no external archives needed) to independently verify full finite closure of `SG5Zero` and `SGZZero`, exhaustive real-board replays of `EdgeStrategy`/`FiveStrategy`/`BoundedStrategy`, high-board `ProjectedStrategy` at $H = 10^{100}$, and the exact $18m - 29$ centre-obstruction counts for $m = 3 \dots 8$.
- Run `python3 tools/tables/sg5zero/export_lean_banks.py` and `python3 tools/tables/sgzzero/export_lean_banks.py` to deterministically regenerate all 149 `SG5Zero`/`SGZZero` Lean bank/shard/main files from pure Python.
- Run `python3 scripts/pack_sources.py --out _build/source-archives` to recreate all seven public Lean source archives bit-for-bit after materializing them.

Releases `v1.0.0`, `v1.1.0`, `v1.2.0`, `v1.3.0`, `v1.3.1`, `v1.3.2`, and `v1.3.3` remain preserved unchanged for citation of the earlier builds. Historical receipts are retained alongside [`receipts/STOP_ZERO_ACCEPTANCE.json`](../receipts/STOP_ZERO_ACCEPTANCE.json), [`receipts/SG5_SGZ_ZERO_ACCEPTANCE.json`](../receipts/SG5_SGZ_ZERO_ACCEPTANCE.json), [`receipts/EDGE_V130_ACCEPTANCE.json`](../receipts/EDGE_V130_ACCEPTANCE.json), [`receipts/EDGE_V131_ACCEPTANCE.json`](../receipts/EDGE_V131_ACCEPTANCE.json), and [`receipts/EDGE_V132_ACCEPTANCE.json`](../receipts/EDGE_V132_ACCEPTANCE.json). [Companion notes](edge-companion.md) · [Source inventory](../certificates/modules.json) · [Receipts](../receipts/) · [Tagged assets](https://github.com/wugang6812/five-column-connect-four/releases/tag/v1.3.4)

### Solver and generator tools

`tools/certgen.cpp` searches a real board at a specified height and outputs a strategy-closed table. For example, run the following on Linux to obtain the table after Black's centre opening on the five-column, two-row board.

```sh
g++ -std=c++17 -O2 tools/certgen.cpp -o /tmp/c4w5-certgen
/tmp/c4w5-certgen 2 3 > /tmp/c4w5-h2.txt
```

Additional companion solvers (`tools/wide_caps.cpp`, `tools/probe.cpp`, `tools/bound_refute.cpp`, `tools/grand.cpp`, `tools/constrained_zone.cpp`) compile with `g++ -std=c++17 -O2 -pthread` (add `-fopenmp` for multithreaded OpenMP search), alongside companion Python scripts (`tools/verify_bank.py`, `tools/mealy_quotient.py`, `tools/cover_probe.py`, `tools/check_dependencies.py`) and exhaustive real-board centre-capped tables (`tools/exact_cap_tsvs/`). Independent C++ full-branch real-board replayers for `SG5Zero` and `SGZZero` are also shipped in `tools/tables/sg5zero/replay.cpp` (C++17) and `tools/tables/sgzzero/replay.cpp` (C++20 with `-fopenmp`). Checking the mathematical theorem uses only the published Lean sources and requires no search.

### Papers and subsequent releases

All three LaTeX sources (`paper/en/five_columns_draw_en.tex`, `paper/zh/five_columns_draw_zh.tex`, and `paper/zh/five_columns_edge_zh.tex`) are standalone. For Ubuntu, install `texlive-latex-extra`, `texlive-xetex`, `texlive-lang-chinese`, `texlive-fonts-recommended`, `lmodern`, `fonts-noto-cjk` and `fonts-linuxlibertine`. Run `python3 scripts/build_paper.py --out _build/paper`. This makes three passes per manuscript and checks for unresolved references and missing characters. PDF bytes can differ between TeX installations.

For a new proof release, regenerate the source and dependency inventories, archive hashes and cache bindings for the new tag. Replay the corresponding mathematical statements, publish the matching assets under the tag, and preserve the preceding releases for citation. The hosted workflow checks the proof and all manuscripts on pushes, pull requests and published releases. A DOI can be added to the citation metadata after archival deposit.
