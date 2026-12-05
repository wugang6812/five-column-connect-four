# Five-Column Connect Four Is a Draw at Every Finite Height

On an empty board with **five columns and any finite number of rows**, both players can prevent a loss. This includes height zero. Gravity makes every move fall to the lowest free cell in its column. Four consecutive stones of one colour win horizontally, vertically or diagonally.

[English paper (PDF)](paper/en/five_columns_draw_en.pdf) · [中文论文 (PDF)](paper/zh/five_columns_draw_zh.pdf) · [中文说明](README.zh-CN.md) · [Version 1.1.0 and certificates](https://github.com/wugang6812/five-column-connect-four/releases/tag/v1.1.0)

## The theorem

```lean
theorem five_columns_draw (h : Nat) : IsDraw h (emptyBoard 5)
```

For positive even heights the proof combines a defensive pairing strategy with a checked first-player strategy. For odd heights the proof uses a separate pair of strategies. The final module combines both results and handles the empty, zero-height board. It also proves that neither player has a forced win. [Unified theorem](lean/C4W5/FiveColumnsUnified.lean) · [Game rules and meaning of a draw](lean/experiments/NarrowBoards.lean)

A board with a floor and no ceiling is a different game. A separate, certificate-free module proves the five-column case of the known infinite-height strip result of Yamaguchi, Tanaka and Yamaguchi. [Lean proof](lean/FiveColumnsInfinite_PureCore.lean) · [2014 paper](https://doi.org/10.1007/978-3-319-09165-5_14)

## Replay in Lean

On x86-64 Linux with Python 3.11+, Git, and Lean/Lake on your path, run these commands from the repository root. An elan installation will select the project's pinned toolchain.

```sh
python3 scripts/verify.py deps
python3 scripts/verify.py quick
```

The quick replay verifies source and object hashes, compiles all 33 core/top-level modules from source — including the entire 7-module analytic `STopZero` proof, the game rules, all three remaining table entry points (`SG3`, `SG5`, `SGZ5R`), and the unified theorem — and checks the exact types and axiom dependencies of the three final finite-height declarations. The full replay compiles all 3,002 project modules from source. It can take many hours. [Full and offline instructions](docs/reproduction.md) · [Endpoint type checks](lean/CheckEndpoints.lean) · [Hosted v1.1.0 verification run](https://github.com/wugang6812/five-column-connect-four/actions/runs/47459839085)

## Strategy certificates (`v1.1.0`)

In `v1.1.0`, the former 172-shard `STop` table (197,869 strategy rows, 37,785 terminal witnesses) together with the finite trees `H10_Top` and `H12_Top` were replaced by the zero-shard analytic proof [`C4W5.Compact.STopZero`](lean/C4W5/Compact/STopZero.lean) (`∀ m ≥ 3, Safe (2*m) (Top m)`, using a 112-state abstract side game checked by pure kernel `decide`). The long-range even-height closure now rests on only two optimized tables:

| Table | What it proves | Strategy rows | Terminal witnesses | Shards |
| --- | --- | ---: | ---: | ---: |
| SG5 | `g5_tight`, `g5_mid` | 802,510 | 220,630 | 697 |
| SGZ5R | `g5_wide` | 905,511 | 272,542 | 787 |
| **Total** | **3 table declarations** | **1,708,021** | **493,172** | **1,484** |

The even-height strategy also uses SG3, which has its own certificate. The table above counts only the two remaining optimized families. The public `v1.1.0` inventory counts all 3,002 project modules (down from 3,204 in `v1.0.0`, retiring 209 `STop`/`H10_Top`/`H12_Top` modules and adding 7 analytic `STopZero` modules). [STopZero acceptance receipt](receipts/STOP_ZERO_ACCEPTANCE.json) · [Acceptance records](receipts/) · [Certificate inventory](certificates/sources.json)

## Citation and related work

The English and Chinese manuscripts carry the byline **GPT, Claude and Gemini**. Cite the tagged version used in your work. Original project code and proof sources use the MIT license. Both manuscripts use CC BY 4.0. [Citation](CITATION.cff) · [Code license](LICENSE) · [Manuscript license](paper/LICENSE.txt)

The proofs for one to four columns are maintained in their own repository. [Narrow Connect Four](https://github.com/wugang6812/narrow-connect-four)
