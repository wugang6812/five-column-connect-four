# Reproducing version 1.2.0

Use Git, Python 3.11 or later, and the Lean toolchain selected by `lean/lean-toolchain`. The released toolchain is Lean 4.34.0-rc2, commit `6a10ac8c22beadecabdbb0919c2b50214762f91d`. Mathlib is pinned at `cecebc3014fd27da46b2899d7639ea643a444a51`. Run the following commands from the clone's root.

```sh
git clone --branch v1.2.0 https://github.com/wugang6812/five-column-connect-four.git
cd five-column-connect-four
python3 scripts/verify.py deps
python3 scripts/verify.py quick --jobs 2
```

### What each replay establishes

| Command | Work done on your machine |
| --- | --- |
| `sources` | Download five source archives (`finite`, `odd`, `sg3`, `sg5zero`, `sgzzero`). Verify all 1,339 Lean files against the per-module SHA-256 inventory. Requires only Python. |
| `quick` | On x86-64 Linux, also verify and import 1,291 pinned Lean objects. Cold-build all 48 remaining modules from the released sources — including the entire 7-module analytic `STopZero` proof, all 9 hand-written `SG5Zero` theory/entry modules, all 8 hand-written `SGZZero` theory/entry modules, the game rules, the `Contracts` layer, `SG3LongPacked.Main`, the compact even-height proof, the odd-height assembly, the no-ceiling proof, the independent opening checks, and the unified theorem (~2 minutes with `--jobs 4`). |
| `full` | Compile all 1,339 project modules in a fresh object directory from the verified sources. The external Lean distribution and locked Mathlib dependencies are shared with the quick replay. No project object is imported from the release cache. |

Both Lean modes end by starting another Lean process on `CheckEndpoints.lean`. It type-checks the exact mathematical statements and reports the transitive axiom dependencies of `five_columns_even_draw`, `five_columns_draw`, and `five_columns_neither_player_wins`. The checker requires each axiom set to equal `propext`, `Classical.choice`, and `Quot.sound`. Source and binary hashes establish byte identity. The Lean runs establish the corresponding proof claims.

For a cold project build use `python3 scripts/verify.py full --jobs 2` (or `--jobs 4` on machines with >=16 GB RAM; a complete from-scratch Linux build of all 1,339 modules completed in ~2 hours at `--jobs 4`). Each process uses the logical cores visible to it. Lower the process count to 1 if memory is tight. Each run writes its own build directory, logs, and a machine-readable `acceptance.json` under `.replay/`. That directory can be removed after saving any receipts you want to keep.

### Offline verification

Prepare the pinned Lean toolchain and Mathlib packages once with `deps`. Download the five `c4w5-*-source.zip` files from the tagged Release. For quick replay also download `c4w5-linux-x86_64-replay-cache.zip`. Place the files in one directory and run:

```sh
python3 scripts/verify.py sources --assets /path/to/files
python3 scripts/verify.py quick --assets /path/to/files
# Or compile every project module using only the five source archives.
python3 scripts/verify.py full --assets /path/to/files
```

The download step verifies the archive before extraction, then verifies each Lean file. Generated modules are installed at their real import paths beneath `lean/`. A locally edited file causes an error. Use a fresh clone for replay while developing modifications in another checkout.

### Self-contained generators, archives, and receipts

In `v1.2.0`, both remaining giant long-range tables from `v1.0.0`/`v1.1.0` (`SG5LongPacked` with 697 shards and `SGZLongPacked` with 787 shards, together with 24 obsolete `CapTransfer`/`ZoneEnd` support modules and 74 MB of legacy `SOURCE_ONLY` archives) were retired and replaced by `C4W5.Compact.SG5Zero` (60 shards, 112,900 projected records) and `C4W5.Compact.SGZZero` (77 shards, 144,249 projected valuations). All 17 hand-written soundness, geometry, exit, and checker modules live directly in Git; the 68 generated `SG5Zero` and 81 generated `SGZZero` bank/shard/main modules are distributed in `c4w5-sg5zero-source.zip` (4.03 MB) and `c4w5-sgzzero-source.zip` (5.15 MB) and can be deterministically regenerated bit-for-bit from the ~20 KB self-contained Python controllers under `tools/tables/sg5zero/` and `tools/tables/sgzzero/`.

- Run `python3 scripts/check_tables.py` (no external archives needed) to independently verify full finite closure of both `SG5Zero` and `SGZZero` in Python.
- Run `python3 tools/tables/sg5zero/export_lean_banks.py` and `python3 tools/tables/sgzzero/export_lean_banks.py` to deterministically regenerate all 149 Lean bank/shard/main files from pure Python.
- Run `python3 scripts/pack_sources.py --out _build/source-archives` to recreate all five public Lean source archives bit-for-bit after materializing them.

Releases `v1.0.0` and `v1.1.0` remain preserved unchanged for citation of the earlier builds. Historical receipts are retained alongside [`receipts/STOP_ZERO_ACCEPTANCE.json`](../receipts/STOP_ZERO_ACCEPTANCE.json) and [`receipts/SG5_SGZ_ZERO_ACCEPTANCE.json`](../receipts/SG5_SGZ_ZERO_ACCEPTANCE.json). [Source inventory](../certificates/modules.json) · [Receipts](../receipts/) · [Tagged assets](https://github.com/wugang6812/five-column-connect-four/releases/tag/v1.2.0)

### Solver and generator tools

`tools/certgen.cpp` searches a real board at a specified height and outputs a strategy-closed table. For example, run the following on Linux to obtain the table after Black's centre opening on the five-column, two-row board.

```sh
g++ -std=c++17 -O2 tools/certgen.cpp -o /tmp/c4w5-certgen
/tmp/c4w5-certgen 2 3 > /tmp/c4w5-h2.txt
```

Independent C++ full-branch real-board replayers for `SG5Zero` and `SGZZero` are also shipped in `tools/tables/sg5zero/replay.cpp` (C++17) and `tools/tables/sgzzero/replay.cpp` (C++20 with `-fopenmp`). Checking the mathematical theorem uses only the published Lean sources and requires no search.

### Papers and subsequent releases

The two LaTeX sources are standalone. For Ubuntu, install `texlive-latex-extra`, `texlive-xetex`, `texlive-lang-chinese`, `texlive-fonts-recommended`, `lmodern`, `fonts-noto-cjk` and `fonts-linuxlibertine`. Run `python3 scripts/build_paper.py --out _build/paper`. This makes three passes per language and checks for unresolved references and missing characters. PDF bytes can differ between TeX installations.

For a new proof release, regenerate the source and dependency inventories, archive hashes and cache bindings for the new tag. Replay the corresponding mathematical statements, publish the matching assets under the tag, and preserve the preceding releases for citation. The hosted workflow checks the proof and both manuscripts on pushes, pull requests and published releases. A DOI can be added to the citation metadata after archival deposit.
