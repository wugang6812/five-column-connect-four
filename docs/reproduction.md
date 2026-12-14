# Reproducing version 1.4.0

Use Git, Python 3.11 or later, and the Lean toolchain selected by `lean/lean-toolchain`. The released toolchain is Lean 4.34.0-rc2, commit `6a10ac8c22beadecabdbb0919c2b50214762f91d`. Mathlib is pinned at `cecebc3014fd27da46b2899d7639ea643a444a51`. Run the following commands from the clone's root.

```sh
git clone --branch v1.4.0 https://github.com/wugang6812/five-column-connect-four.git
cd five-column-connect-four
python3 scripts/verify.py deps
python3 scripts/verify.py quick --jobs 2
```

### What each replay establishes

| Command | Work done on your machine |
| --- | --- |
| `sources` | Download five source archives (`edge`, `edge_v131`, `finite`, `odd`, `sg3`, all byte-identical to `v1.3.1`–`v1.3.4`; both `sg5zero` and `sgzzero` archives are retired in `v1.4.0`). Verify all 1,386 Lean files against the per-module SHA-256 inventory. Requires only Python. |
| `quick` | On x86-64 Linux, also verify and import 1,215 pinned Lean objects (`c4w5-linux-x86_64-replay-cache.zip`, 38.71 MiB smaller than `v1.3.4` after removing all 149 retired `SG5Zero`/`SGZZero` `.olean` shards). Cold-build all 171 remaining modules directly from the released sources — including the entire 100-module pure-analytic `LongWallZero` proof (replacing `SG5Zero` and `SGZZero` with zero shards and zero tables), the entire 7-module analytic `STopZero` proof (4-line parity invariant `SG.inSafe` with zero bitmap), all 40 `C4W5.Edge` companion theory/entry modules (including the 4 pure-analytic `v1.3.2` exact obstruction modules `ObstructionEasy`, `ObstructionBLtD`, `ObstructionBGtD`, `ObstructionExact`), the game rules, `Contracts`, `StretchRoutes`, `StretchComplete`, `SG3LongPacked.Main`, the compact even-height proof, the odd-height assembly, the no-ceiling proof, and the unified theorem. |
| `full` | Compile all 1,386 project modules in a fresh object directory from the verified sources. The external Lean distribution and locked Mathlib dependencies are shared with the quick replay. No project object is imported from the release cache. |

Both Lean modes end by starting another Lean process on `CheckEndpoints.lean`. It type-checks the exact mathematical statements and reports the transitive axiom dependencies of all 46 public declarations (5 Paper 1 declarations including `C4W5.Compact.LongWallZero.from_G` and `C4W5.Compact.stretch_families`, 11 `v1.3.0` companion declarations, 21 `v1.3.1` declarations, and 9 `v1.3.2` exact obstruction declarations). The checker requires every axiom set to be a non-empty subset of `{propext, Classical.choice, Quot.sound}`. Source and binary hashes establish byte identity. The Lean runs establish the corresponding proof claims.

For a cold project build use `python3 scripts/verify.py full --jobs 2` (or `--jobs 4` on machines with >=16 GB RAM). Each process uses the logical cores visible to it. Lower the process count to 1 if memory is tight. Each run writes its own build directory, logs, and a machine-readable `acceptance.json` under `.replay/`. That directory can be removed after saving any receipts you want to keep.

### Offline verification

Prepare the pinned Lean toolchain and Mathlib packages once with `deps`. Download the five `c4w5-*-source.zip` files from the tagged Release. For quick replay also download `c4w5-linux-x86_64-replay-cache.zip`. Place the files in one directory and run:

```sh
python3 scripts/verify.py sources --assets /path/to/files
python3 scripts/verify.py quick --assets /path/to/files
# Or compile every project module using only the five source archives.
python3 scripts/verify.py full --assets /path/to/files
```

The download step verifies the archive before extraction, then verifies each Lean file. Generated modules are installed at their real import paths beneath `lean/`. A locally edited file causes an error. Use a fresh clone for replay while developing modifications in another checkout.

### Zero-table `LongWallZero`, archived generators, and receipts

In **`v1.4.0`**, both `v1.2.0`–`v1.3.4` static-projection sidegames (`SG5Zero`, 60 shards / 77 modules; and `SGZZero`, 77 shards / 89 modules — 166 modules, 257,149 projected records, 9.18 MB of source archives, and 149 cached `.olean` objects) are completely retired and replaced by the 100-module pure-analytic zero-table proof **`C4W5.Compact.LongWallZero`** (`lean/C4W5/Compact/LongWallZero.lean` + `lean/C4W5/Compact/LongWallZero/`, 9,163 lines, all Git-tracked). The self-contained `v1.2.0`–`v1.3.4` Python controllers and C++ replayers under `tools/tables/sg5zero/` and `tools/tables/sgzzero/` are retained as archived reference benchmarks for the reusable $D \le 8$ static-projection technique.

- Run `python3 scripts/check_tables.py` (no external archives needed) to independently verify exhaustive real-board replays of `EdgeStrategy`/`FiveStrategy`/`BoundedStrategy`, high-board `ProjectedStrategy` at $H = 10^{100}$, the exact $18m - 29$ centre-obstruction counts for $m = 3 \dots 8$, and the archived `v1.2.0`–`v1.3.4` `SG5Zero`/`SGZZero` reference closure checks.
- Run `python3 scripts/pack_sources.py --out _build/source-archives` to recreate all five public Lean source archives bit-for-bit after materializing them.

Releases `v1.0.0`, `v1.1.0`, `v1.2.0`, `v1.3.0`, `v1.3.1`, `v1.3.2`, `v1.3.3`, and `v1.3.4` remain preserved unchanged for citation of earlier builds. Acceptance receipts live under [`receipts/`](../receipts/), including [`receipts/LONG_WALL_ZERO_ACCEPTANCE.json`](../receipts/LONG_WALL_ZERO_ACCEPTANCE.json), [`receipts/STOP_ZERO_ACCEPTANCE.json`](../receipts/STOP_ZERO_ACCEPTANCE.json), [`receipts/SG5_SGZ_ZERO_ACCEPTANCE.json`](../receipts/SG5_SGZ_ZERO_ACCEPTANCE.json), [`receipts/EDGE_V130_ACCEPTANCE.json`](../receipts/EDGE_V130_ACCEPTANCE.json), [`receipts/EDGE_V131_ACCEPTANCE.json`](../receipts/EDGE_V131_ACCEPTANCE.json), and [`receipts/EDGE_V132_ACCEPTANCE.json`](../receipts/EDGE_V132_ACCEPTANCE.json). [Companion notes](edge-companion.md) · [Source inventory](../certificates/modules.json) · [Receipts](../receipts/) · [Tagged assets](https://github.com/wugang6812/five-column-connect-four/releases/tag/v1.4.0)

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
