# Reproducing version 1.1.0

Use Git, Python 3.11 or later, and the Lean toolchain selected by `lean/lean-toolchain`. The released toolchain is Lean 4.34.0-rc2, commit `6a10ac8c22beadecabdbb0919c2b50214762f91d`. Mathlib is pinned at `cecebc3014fd27da46b2899d7639ea643a444a51`. Run the following commands from the clone's root.

```sh
git clone --branch v1.1.0 https://github.com/wugang6812/five-column-connect-four.git
cd five-column-connect-four
python3 scripts/verify.py deps
python3 scripts/verify.py quick --jobs 2
```

### What each replay establishes

| Command | Work done on your machine |
| --- | --- |
| `sources` | Download five source archives (`sg3`, `sg5`, `sgz5r`, `odd`, `finite`). Verify all 3,002 Lean files against the per-module SHA-256 inventory. Requires only Python. |
| `quick` | On x86-64 Linux, also verify and import 2,969 pinned Lean objects. Cold-build all 33 remaining modules from the released sources — including the entire 7-module analytic `STopZero` proof, the game rules, the `Contracts` layer, all three remaining table entry points (`SG3`, `SG5`, `SGZ5R`), the compact even-height proof, the odd-height assembly, the no-ceiling proof, the independent opening checks, and the unified theorem. |
| `full` | Compile all 3,002 project modules in a fresh object directory from the verified sources. The external Lean distribution and locked Mathlib dependencies are shared with the quick replay. No project object is imported from the release cache. |

Both Lean modes end by starting another Lean process on `CheckEndpoints.lean`. It type-checks the exact mathematical statements and reports the transitive axiom dependencies of `five_columns_even_draw`, `five_columns_draw`, and `five_columns_neither_player_wins`. The checker requires each axiom set to equal `propext`, `Classical.choice`, and `Quot.sound`. Source and binary hashes establish byte identity. The Lean runs establish the corresponding proof claims.

For a cold project build use `python3 scripts/verify.py full --jobs 2`. Full replay includes heavy kernel reductions and may take many hours. `--jobs` limits concurrent Lean processes. Each process can use the logical cores visible to it. Lower the process count to 1 if memory is tight. Each run writes its own build directory, logs, and a machine-readable `acceptance.json` under `.replay/`. That directory can be removed after saving any receipts you want to keep.

### Offline verification

Prepare the pinned Lean toolchain and Mathlib packages once with `deps`. Download the five `c4w5-*-source.zip` files from the tagged Release. For quick replay also download `c4w5-linux-x86_64-replay-cache.zip`. Place the files in one directory and run:

```sh
python3 scripts/verify.py sources --assets /path/to/files
python3 scripts/verify.py quick --assets /path/to/files
# Or compile every project module using only the five source archives.
python3 scripts/verify.py full --assets /path/to/files
```

The download step verifies the archive before extraction, then verifies each Lean file. Generated modules are installed at their real import paths beneath `lean/`. A locally edited file causes an error. Use a fresh clone for replay while developing modifications in another checkout.

### Original archives and receipts

In `v1.1.0`, the former 172-shard `STop` table (along with `H10_Top` and `H12_Top`) was replaced by the zero-shard analytic proof `C4W5.Compact.STopZero` (7 hand-written modules tracked directly in Git). The Release contains the two remaining original `SOURCE_ONLY` ZIPs (`SG5` and `SGZ5R`) with the exact archive hashes in the upstream acceptance receipt, plus the `SG3` upstream archive. The five source archives used by the commands above (`sg3`, `sg5`, `sgz5r`, `odd`, `finite`) present a single coherent 3,002-module import tree, including the five accepted shard splits (`SG5` K599/K612/K613 and `SGZ5R` K0000/K0626). Release `v1.0.0` remains preserved unchanged for citation of the earlier three-table build.

For an independent numerical readback of `SG5` and `SGZ5R`, run `python3 scripts/check_tables.py`. For offline use, supply the two original `SOURCE_ONLY` ZIPs with `--assets /path/to/files`. To recreate the five public Lean source archives after materializing them, run `python3 scripts/pack_sources.py --out _build/source-archives`.

Historical `v1.0.0` receipts are retained alongside the new [`receipts/STOP_ZERO_ACCEPTANCE.json`](../receipts/STOP_ZERO_ACCEPTANCE.json). [Source inventory](../certificates/modules.json) · [Receipts](../receipts/) · [Tagged assets](https://github.com/wugang6812/five-column-connect-four/releases/tag/v1.1.0)

### Solver and generator tools

`tools/certgen.cpp` searches a real board at a specified height and outputs a strategy-closed table. For example, run the following on Linux to obtain the table after Black's centre opening on the five-column, two-row board.

```sh
g++ -std=c++17 -O2 tools/certgen.cpp -o /tmp/c4w5-certgen
/tmp/c4w5-certgen 2 3 > /tmp/c4w5-h2.txt
```

The accompanying C++ tools cover the abstract zone and stretch searches and reply checks. The versioned tables are inputs to Lean, so replay does not depend on the solver selecting the same witness on a second search. Use the two original `SOURCE_ONLY` archives to inspect their family-specific generation and checking scripts.

### Papers and subsequent releases

The two LaTeX sources are standalone. For Ubuntu, install `texlive-latex-extra`, `texlive-xetex`, `texlive-lang-chinese`, `texlive-fonts-recommended`, `lmodern`, `fonts-noto-cjk` and `fonts-linuxlibertine`. Run `python3 scripts/build_paper.py --out _build/paper`. This makes three passes per language and checks for unresolved references and missing characters. PDF bytes can differ between TeX installations.

For a new proof release, regenerate the source and dependency inventories, archive hashes and cache bindings for the new tag. Replay the corresponding mathematical statements, publish the matching assets under the tag, and preserve the preceding release for citation. The hosted workflow checks the proof and both manuscripts on pushes, pull requests and published releases. A DOI can be added to the citation metadata after archival deposit.
