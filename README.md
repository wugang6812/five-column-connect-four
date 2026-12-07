# Five-Column Connect Four Is a Draw at Every Finite Height

On an empty board with **five columns and any finite number of rows**, both players can prevent a loss. This includes height zero. Gravity makes every move fall to the lowest free cell in its column. Four consecutive stones of one colour win horizontally, vertically or diagonally.

[English paper (PDF)](paper/en/five_columns_draw_en.pdf) · [中文论文 (PDF)](paper/zh/five_columns_draw_zh.pdf) · [中文说明](README.zh-CN.md) · [Version 1.2.0 and certificates](https://github.com/wugang6812/five-column-connect-four/releases/tag/v1.2.0)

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

The quick replay verifies all 1,339 source hashes and 1,291 cached Linux objects, compiles all 48 core/theory modules fresh from source — including the entire 7-module analytic `STopZero` proof, all 17 hand-written `SG5Zero` and `SGZZero` soundness/checker modules, the game rules, `SG3LongPacked.Main`, and the unified theorem — and checks the exact types and axiom dependencies of the three final finite-height declarations (~2 min on 4 parallel jobs). The full replay compiles all 1,339 project modules from source with zero cache. [Full and offline instructions](docs/reproduction.md) · [Endpoint type checks](lean/CheckEndpoints.lean) · [Hosted v1.2.0 verification run](https://github.com/wugang6812/five-column-connect-four/actions/runs/47757590414)

## Compact unbounded proofs (`v1.2.0`)

Building on the zero-shard analytic `STopZero` proof introduced in `v1.1.0`, release `v1.2.0` retires BOTH remaining giant long-range tables — `SG5LongPacked` (697 shards, 802,510 strategy rows, 220,630 terminal witnesses) and `SGZLongPacked` (787 shards, 905,511 strategy rows, 272,542 terminal witnesses) — along with 24 obsolete `CapTransfer`/`ZoneEnd` support modules and 74 MB of legacy upstream table archives. They are replaced by two self-contained projection sidegame proofs verified purely by Lean 4 kernel `decide +kernel`:

| Module | What it proves | Controller nodes | Projected records | Terminal witnesses | Shards |
| --- | --- | ---: | ---: | ---: | ---: |
| [`C4W5.Compact.STopZero`](lean/C4W5/Compact/STopZero.lean) | `top_all_ge3` ($\forall m \ge 3$) | analytic (4 blocks) | 112 states | 0 | 0 |
| [`C4W5.Compact.SG5Zero`](lean/C4W5/Compact/SG5Zero.lean) | `g5_tight`, `g5_mid` ($\forall b \ge 5$) | 197 / 258 | 112,900 | 0 | 60 |
| [`C4W5.Compact.SGZZero`](lean/C4W5/Compact/SGZZero.lean) | `g5_wide` ($\forall b \ge 5, m \ge b+3$) | 249 | 144,249 | 0 | 77 |
| **Total (`SG5Zero` + `SGZZero`)** | **3 unbounded declarations** | **~20 KB Python** | **257,149** | **0** | **137** |

Compared with `v1.1.0` (`1,484` shards / `1,708,021` rows / `493,172` witnesses), this eliminates **90.8%** of the shards and **100%** of explicit terminal witnesses (replaced by real-time `B`/`C`/`L`/`D` analytic exits, including moving diagonal threats and 4-bit high-zone parity tags). The even-height strategy also retains `SG3` (`106` archived modules). The public `v1.2.0` inventory counts **1,339** project modules in total (down from 3,204 in `v1.0.0` and 3,002 in `v1.1.0`). [SG5Zero & SGZZero acceptance receipt](receipts/SG5_SGZ_ZERO_ACCEPTANCE.json) · [STopZero acceptance receipt](receipts/STOP_ZERO_ACCEPTANCE.json) · [Certificate inventory](certificates/sources.json)

## Citation and related work

The English and Chinese manuscripts carry the byline **GPT, Claude and Gemini**. Cite the tagged version used in your work. Original project code and proof sources use the MIT license. Both manuscripts use CC BY 4.0. [Citation](CITATION.cff) · [Code license](LICENSE) · [Manuscript license](paper/LICENSE.txt)

The proofs for one to four columns are maintained in their own repository. [Narrow Connect Four](https://github.com/wugang6812/narrow-connect-four)
