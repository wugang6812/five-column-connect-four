# Five-Column Connect Four Is a Draw at Every Finite Height

On an empty board with **five columns and any finite number of rows**, both players can prevent a loss. This includes height zero. Gravity makes every move fall to the lowest free cell in its column. Four consecutive stones of one colour win horizontally, vertically or diagonally.

[Paper 1 English (PDF)](paper/en/five_columns_draw_en.pdf) · [Paper 1 中文论文 (PDF)](paper/zh/five_columns_draw_zh.pdf) · [Paper 2 边列开局与零拉伸中文论文 (PDF)](paper/zh/five_columns_edge_zh.pdf) · [中文说明](README.zh-CN.md) · [Version 1.3.1 and certificates](https://github.com/wugang6812/five-column-connect-four/releases/tag/v1.3.1) · [Edge-opening & obstruction companion notes](docs/edge-companion.md)

## The theorem

```lean
theorem five_columns_draw (h : Nat) : IsDraw h (emptyBoard 5)
```

For positive even heights the proof combines a defensive pairing strategy with a checked first-player strategy. For odd heights the proof uses a separate pair of strategies. The final module combines both results and handles the empty, zero-height board. It also proves that neither player has a forced win. [Unified theorem](lean/C4W5/FiveColumnsUnified.lean) · [Zero-stretch unified theorem](lean/C4W5/Edge/ZeroStretchUnified.lean) · [Game rules and meaning of a draw](lean/experiments/NarrowBoards.lean)

A board with a floor and no ceiling is a different game. A separate, certificate-free module proves the five-column case of the known infinite-height strip result of Yamaguchi, Tanaka and Yamaguchi. [Lean proof](lean/FiveColumnsInfinite_PureCore.lean) · [2014 paper](https://doi.org/10.1007/978-3-319-09165-5_14)

## Replay in Lean

On x86-64 Linux with Python 3.11+, Git, and Lean/Lake on your path, run these commands from the repository root. An elan installation will select the project's pinned toolchain.

```sh
python3 scripts/verify.py deps
python3 scripts/verify.py quick
```

The quick replay verifies all 1,448 source hashes and 1,364 cached Linux objects, compiles all 84 core/theory modules fresh from source — including the entire 7-module analytic `STopZero` proof, all 17 hand-written `SG5Zero` and `SGZZero` modules, all 36 `C4W5.Edge` companion theory and entry modules (`EdgeClassification`, `ZeroStretchUnified`, `ObstructionCount`, `ObstructionReach`, `Optimal`, `SwitchSmallKernel`, `SmallSwitchOptimal`, `MealyKernel`, `MealyMinimality`, `CursorKernel`, `CursorBridge`, `QuickCursorReceipt`, `CursorReceipt`, `DirectClaims`, `DependencyAudit`, `ZeroStretchAudit`, etc.), the game rules, `SG3LongPacked.Main`, and the unified theorem — and checks the exact types and axiom dependencies of all 35 public declarations (3 Paper 1 finite-height endpoints + 11 `v1.3.0` companion endpoints + 21 `v1.3.1` endpoints). The full replay compiles all 1,448 project modules from source with zero cache. [Full and offline instructions](docs/reproduction.md) · [Endpoint type checks](lean/CheckEndpoints.lean) · [Hosted v1.3.1 verification run](https://github.com/wugang6812/five-column-connect-four/actions/runs/47887367276)

## Companion Paper 2 & Edge-opening zero-stretch formalization (`v1.3.0`–`v1.3.1`)

While preserving the entire `v1.2.0` centre-opening and stretching proof intact (`1,339` modules, unchanged Paper 1 manuscripts focused on the stretching pathway toward wider boards) as well as all frozen `v1.3.0` artifacts (`48` companion modules, unchanged `c4w5-edge-source.zip` and `receipts/EDGE_V130_ACCEPTANCE.json`), release **`v1.3.1`** adds the illustrated Chinese companion manuscript ([`paper/zh/five_columns_edge_zh.pdf`](paper/zh/five_columns_edge_zh.pdf), source [`paper/zh/five_columns_edge_zh.tex`](paper/zh/five_columns_edge_zh.tex)), **61 new kernel-verified Lean modules** (`10` theory/entry modules in Git + `51` generated data/shard modules in `c4w5-edge-v131-source.zip`), proof-term dependency audit reports under [`reports/`](reports/), and companion analysis/verification tools under [`tools/`](tools/):

| Companion result | Entry module | Key Lean theorem(s) | Scope / size |
| --- | --- | --- | --- |
| **Zero-stretch edge-opening proof, exact `B0` classification & all-heights draw** | [`C4W5.Edge.EdgeClassification`](lean/C4W5/Edge/EdgeClassification.lean), [`C4W5.Edge.ZeroStretchUnified`](lean/C4W5/Edge/ZeroStretchUnified.lean), [`C4W5.Edge.ZeroStretchAudit`](lean/C4W5/Edge/ZeroStretchAudit.lean) | `Grand.Quick.draw_edge_iff`, `Grand.ZeroStretch.five_columns_draw_zero_stretch`, `five_columns_neither_player_wins_zero_stretch` | Single $K = 10$ zone (`54,997` rows; `110,191` rows across 6 roots, 3 shards); **0 stretch lemmas** across all `10,680` referenced proof-term declarations (`163` modules) for $\forall h \in \mathbb{N}$ |
| **Infinite centre-opening obstruction families & pure-cover reachability** | [`C4W5.Edge.ObstructionCount`](lean/C4W5/Edge/ObstructionCount.lean), [`C4W5.Edge.ObstructionReach`](lean/C4W5/Edge/ObstructionReach.lean) | `Grand.Obstructions.distinct_white_winning_roots`, `pure_cover_no_four`, `capped_reachable`, `capped_reachable_from_empty` | **0 tables**: $\forall m \ge 3$, $\ge 18m - 29$ distinct White-winning centre-capped roots ($12m - 15$ passive + $6m - 14$ cross-switch), all legally reachable from `emptyBoard 5` without premature four-in-a-row ($\forall m \ge 1$) |
| **Exact uniform (`5`) & per-height (`0, 2, 4, 5`) active-switch optima** | [`C4W5.Edge.Optimal`](lean/C4W5/Edge/Optimal.lean), [`C4W5.Edge.SmallSwitchOptimal`](lean/C4W5/Edge/SmallSwitchOptimal.lean) | `Grand.Optimal.uniform_iff`, `Grand.SwitchSmall.Data.optimal_h2`, `optimal_h2_edge`, `optimal_h4`, `optimal_h6`, `optimal_h8` | `Uniform b ↔ 5 ≤ b`; exact per-height optima over all 5 openings: **`0, 2, 4, 5`** for $H = 2, 4, 6, 8$ (and **`1`** for $H = 2$ with fixed edge opening `B0`), backed by 16-shard refutations (`3 / 864 / 43,789 / 513,883` rows) |
| **Formal Myhill–Nerode minimality & end-to-end strategy-bank bridge** | [`C4W5.Edge.MealyMinimality`](lean/C4W5/Edge/MealyMinimality.lean), [`C4W5.Edge.CursorBridge`](lean/C4W5/Edge/CursorBridge.lean), [`QuickCursorReceipt`](lean/C4W5/Edge/QuickCursorReceipt.lean), [`CursorReceipt`](lean/C4W5/Edge/CursorReceipt.lean) | `compact_minimal`, `five_minimal`, `bankTrace_eq_mealy_quick`, `bankTrace_eq_mealy_credit`, `compact_strategy_minimal`, `five_strategy_minimal` | End-to-end trace equality across all 12 verified strategy-bank roots (`6` compact + `6` five-switch, 16 shards each) and formal cardinality lower bounds: **$\ge 49,869$** and **$\ge 77,223$** non-terminal states |
| **Zero-table direct root claims** | [`C4W5.Edge.DirectClaims`](lean/C4W5/Edge/DirectClaims.lean) | `Grand.Direct.five_roots` | Direct table-free claim proofs for 5 former `CompactZone` roots down to $H \ge 6$ |

Self-contained pure-stdlib Python strategy implementations (`EdgeStrategy`, `FiveStrategy`, `BoundedStrategy`, `ProjectedStrategy`) and algebraic obstruction verifiers live under [`tools/edge/`](tools/edge/) and run automatically in `python3 scripts/check_tables.py`. Additional companion tools (`verify_bank.py`, `mealy_quotient.py`, `cover_probe.py`, `check_dependencies.py`, `wide_caps.cpp`, `probe.cpp`, `bound_refute.cpp`, `exact_cap_tsvs/`) live under [`tools/`](tools/), and proof-term dependency audit reports live under [`reports/`](reports/). [Companion technical notes](docs/edge-companion.md) · [v1.3.1 acceptance receipt](receipts/EDGE_V131_ACCEPTANCE.json) · [v1.3.0 acceptance receipt](receipts/EDGE_V130_ACCEPTANCE.json)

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

The English and Chinese manuscripts carry the byline **GPT, Claude and Gemini**. Cite the tagged version used in your work. Original project code and proof sources use the MIT license. All manuscripts use CC BY 4.0. [Citation](CITATION.cff) · [Code license](LICENSE) · [Manuscript license](paper/LICENSE.txt)

The proofs for one to four columns are maintained in their own repository. [Narrow Connect Four](https://github.com/wugang6812/narrow-connect-four)
