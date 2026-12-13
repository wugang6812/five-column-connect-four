# Five-Column Connect Four Is a Draw at Every Finite Height

On an empty board with **five columns and any finite number of rows**, both players can prevent a loss. This includes height zero. Gravity makes every move fall to the lowest free cell in its column. Four consecutive stones of one colour win horizontally, vertically or diagonally.

[Paper 1 English (PDF, 39 pp.)](paper/en/five_columns_draw_en.pdf) · [Paper 1 中文论文 (PDF, 34 pp.)](paper/zh/five_columns_draw_zh.pdf) · [Paper 2 边列开局与零拉伸中文论文 (PDF, 32 pp.)](paper/zh/five_columns_edge_zh.pdf) · [中文说明](README.zh-CN.md) · [Version 1.3.4 and certificates](https://github.com/wugang6812/five-column-connect-four/releases/tag/v1.3.4) · [Edge-opening & obstruction companion notes](docs/edge-companion.md)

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

The quick replay verifies all 1,452 source hashes and 1,364 cached Linux objects, compiles all 88 core/theory modules fresh from source — including the entire 7-module analytic `STopZero` proof, all 17 hand-written `SG5Zero` and `SGZZero` modules, all 40 `C4W5.Edge` companion theory and entry modules (`EdgeClassification`, `ZeroStretchUnified`, `ObstructionCount`, `ObstructionReach`, `ObstructionEasy`, `ObstructionBLtD`, `ObstructionBGtD`, `ObstructionExact`, `Optimal`, `SwitchSmallKernel`, `SmallSwitchOptimal`, `MealyKernel`, `MealyMinimality`, `CursorKernel`, `CursorBridge`, `QuickCursorReceipt`, `CursorReceipt`, `DirectClaims`, `DependencyAudit`, `ZeroStretchAudit`, etc.), the game rules, `SG3LongPacked.Main`, and the unified theorem — and checks the exact types and axiom dependencies of all 44 public declarations (3 Paper 1 finite-height endpoints + 11 `v1.3.0` companion endpoints + 21 `v1.3.1` endpoints + 9 `v1.3.2` exact obstruction endpoints). The full replay compiles all 1,452 project modules from source with zero cache. [Full and offline instructions](docs/reproduction.md) · [Endpoint type checks](lean/CheckEndpoints.lean) · [Hosted v1.3.4 pre-tag verification run](https://github.com/wugang6812/five-column-connect-four/actions/runs/49141060951) · [v1.3.3 CI](https://github.com/wugang6812/five-column-connect-four/actions/runs/47959746012)

## Companion Paper 2 & Edge-opening zero-stretch formalization (`v1.3.0`–`v1.3.2`)

While preserving the entire `v1.2.0` centre-opening and stretching proof intact (`1,339` modules, unchanged Paper 1 manuscripts focused on the stretching pathway toward wider boards) as well as all frozen `v1.3.0` (`48` modules, `c4w5-edge-source.zip`, `receipts/EDGE_V130_ACCEPTANCE.json`) and `v1.3.1` (`61` modules, `c4w5-edge-v131-source.zip`, `receipts/EDGE_V131_ACCEPTANCE.json`) artifacts and all 8 byte-identical `.zip` release archives, release **`v1.3.2`** adds **4 pure-analytic, zero-table Lean modules** (`7,106` lines, zero new generated shards) proving the exact complementary upper bound for all $m \ge 3$ — upgrading the centre-opening obstruction theorem to exact equality **`= 18m - 29`** — together with the updated **32-page illustrated Chinese companion manuscript** ([`paper/zh/five_columns_edge_zh.pdf`](paper/zh/five_columns_edge_zh.pdf), source [`paper/zh/five_columns_edge_zh.tex`](paper/zh/five_columns_edge_zh.tex)) in which every main theorem is now kernel-verified in Lean 4:

| Companion result | Entry module | Key Lean theorem(s) | Scope / size |
| --- | --- | --- | --- |
| **Zero-stretch edge-opening proof, exact `B0` classification & all-heights draw** | [`C4W5.Edge.EdgeClassification`](lean/C4W5/Edge/EdgeClassification.lean), [`C4W5.Edge.ZeroStretchUnified`](lean/C4W5/Edge/ZeroStretchUnified.lean), [`C4W5.Edge.ZeroStretchAudit`](lean/C4W5/Edge/ZeroStretchAudit.lean) | `Grand.Quick.draw_edge_iff`, `Grand.ZeroStretch.five_columns_draw_zero_stretch`, `five_columns_neither_player_wins_zero_stretch` | Single $K = 10$ zone (`54,997` rows; `110,191` rows across 6 roots, 3 shards); **0 stretch lemmas** across all `10,680` referenced proof-term declarations (`163` modules) for $\forall h \in \mathbb{N}$ |
| **Exact `= 18m - 29` centre-opening obstruction characterization & reachability** | [`C4W5.Edge.ObstructionCount`](lean/C4W5/Edge/ObstructionCount.lean), [`C4W5.Edge.ObstructionReach`](lean/C4W5/Edge/ObstructionReach.lean), [`C4W5.Edge.ObstructionExact`](lean/C4W5/Edge/ObstructionExact.lean) | `distinct_white_winning_roots`, `capped_reachable_from_empty`, `non_known_safe`, `white_winning_iff_roots`, `exact_white_winning_roots_card` | **0 tables (pure analytic)**: $\forall m \ge 3$, **precisely $18m - 29$** White-winning centre-capped roots ($12m - 15$ passive + $6m - 14$ cross-switch; all remaining bounded seeds safe for Black via `ObstructionEasy`/`BLtD`/`BGtD`), all legally reachable from `emptyBoard 5` without premature four-in-a-row ($\forall m \ge 1$) |
| **Exact uniform (`5`) & per-height (`0, 2, 4, 5`) active-switch optima** | [`C4W5.Edge.Optimal`](lean/C4W5/Edge/Optimal.lean), [`C4W5.Edge.SmallSwitchOptimal`](lean/C4W5/Edge/SmallSwitchOptimal.lean) | `Grand.Optimal.uniform_iff`, `Grand.SwitchSmall.Data.optimal_h2`, `optimal_h2_edge`, `optimal_h4`, `optimal_h6`, `optimal_h8` | `Uniform b ↔ 5 ≤ b`; exact per-height optima over all 5 openings: **`0, 2, 4, 5`** for $H = 2, 4, 6, 8$ (and **`1`** for $H = 2$ with fixed edge opening `B0`), backed by 16-shard refutations (`3 / 864 / 43,789 / 513,883` rows) |
| **Formal Myhill–Nerode minimality & end-to-end strategy-bank bridge** | [`C4W5.Edge.MealyMinimality`](lean/C4W5/Edge/MealyMinimality.lean), [`C4W5.Edge.CursorBridge`](lean/C4W5/Edge/CursorBridge.lean), [`QuickCursorReceipt`](lean/C4W5/Edge/QuickCursorReceipt.lean), [`CursorReceipt`](lean/C4W5/Edge/CursorReceipt.lean) | `compact_minimal`, `five_minimal`, `bankTrace_eq_mealy_quick`, `bankTrace_eq_mealy_credit`, `compact_strategy_minimal`, `five_strategy_minimal` | End-to-end trace equality across all 12 verified strategy-bank roots (`6` compact + `6` five-switch, 16 shards each) and formal cardinality lower bounds: **$\ge 49,869$** and **$\ge 77,223$** non-terminal states |
| **Zero-table direct root claims** | [`C4W5.Edge.DirectClaims`](lean/C4W5/Edge/DirectClaims.lean) | `Grand.Direct.five_roots` | Direct table-free claim proofs for 5 former `CompactZone` roots down to $H \ge 6$ |

Self-contained pure-stdlib Python strategy implementations (`EdgeStrategy`, `FiveStrategy`, `BoundedStrategy`, `ProjectedStrategy`) and algebraic obstruction verifiers live under [`tools/edge/`](tools/edge/) and run automatically in `python3 scripts/check_tables.py`. Additional companion tools (`verify_bank.py`, `mealy_quotient.py`, `cover_probe.py`, `check_dependencies.py`, `wide_caps.cpp`, `probe.cpp`, `bound_refute.cpp`, `exact_cap_tsvs/`) live under [`tools/`](tools/), and proof-term dependency audit reports live under [`reports/`](reports/). [Companion technical notes](docs/edge-companion.md) · [v1.3.2 acceptance receipt](receipts/EDGE_V132_ACCEPTANCE.json) · [v1.3.1 acceptance receipt](receipts/EDGE_V131_ACCEPTANCE.json) · [v1.3.0 acceptance receipt](receipts/EDGE_V130_ACCEPTANCE.json)

## Compact unbounded proofs (`v1.2.0`), Paper 1 (`v1.3.3`), & zero-bitmap `STopZero` (`v1.3.4`)

Building on the zero-shard analytic `STopZero` proof introduced in `v1.1.0`, release `v1.2.0` retires BOTH remaining giant long-range tables — `SG5LongPacked` (697 shards, 802,510 strategy rows, 220,630 terminal witnesses) and `SGZLongPacked` (787 shards, 905,511 strategy rows, 272,542 terminal witnesses) — along with 24 obsolete `CapTransfer`/`ZoneEnd` support modules and 74 MB of legacy upstream table archives. They are replaced by two self-contained projection sidegame proofs verified purely by Lean 4 kernel `decide +kernel`.

Release **`v1.3.4`** eliminates the last remaining `112`-state `UInt64` bitmap inside [`C4W5/Compact/STopZero/Sidegame.lean`](lean/C4W5/Compact/STopZero/Sidegame.lean) — replacing `safeWord` and the `4,000`-state `allClosed` `decide` check with a **4-line pure Boolean parity-and-flank invariant** (`SG.live`, `SG.level`, `SG.flanks`, `SG.inSafe`) proved directly by case reduction (`SG.stateClosed_of_lt`) — and updates §6.4 / abstract / Appendix D of both bilingual Paper 1 manuscripts in-place while keeping Paper 2 and all 8 `.zip` release archives (including the 262 MB Linux replay cache) **100% byte-identical** to `v1.3.1`–`v1.3.3`.

Release **`v1.3.3`** deeply expanded **Paper 1 in-place** (both [English, 39 pp.](paper/en/five_columns_draw_en.pdf) and [Chinese, 34 pp.](paper/zh/five_columns_draw_zh.pdf)) to document the full reusable `v1.2.0` proof machinery: single-cell long threats and even-column guard (`§4.3`, `longThreat_safe`), gap compression and $D \le 8$ union/intersection static projections with the $D \ge 8$ geometric stability theorem (`§4.6`, `projLineW_in_W`, TikZ schematic and static-mask table), dedicated sections for `STopZero` (`§6.4`), `SG5Zero` including the moving-diagonal exit $D$ (`§6.5`), `SGZZero` direct high-zone projection (`§6.6`), per-bank $B/C/L/D$ exit distributions (`§6.7`), and the `KeyBank`/`memAt` fast kernel-checker architecture (`Appendix A.2`, `Appendix D`).

| Module | What it proves | Controller nodes | Projected records | Terminal witnesses | Shards |
| --- | --- | ---: | ---: | ---: | ---: |
| [`C4W5.Compact.STopZero`](lean/C4W5/Compact/STopZero.lean) | `top_all_ge3` ($\forall m \ge 3$) | analytic (4 blocks) | 0 (4-line parity) | 0 | 0 |
| [`C4W5.Compact.SG5Zero`](lean/C4W5/Compact/SG5Zero.lean) | `g5_tight`, `g5_mid` ($\forall b \ge 5$) | 197 / 258 | 112,900 | 0 | 60 |
| [`C4W5.Compact.SGZZero`](lean/C4W5/Compact/SGZZero.lean) | `g5_wide` ($\forall b \ge 5, m \ge b+3$) | 249 | 144,249 | 0 | 77 |
| **Total (`SG5Zero` + `SGZZero`)** | **3 unbounded declarations** | **~20 KB Python** | **257,149** | **0** | **137** |

Compared with `v1.1.0` (`1,484` shards / `1,708,021` rows / `493,172` witnesses), this eliminates **90.8%** of the shards and **100%** of explicit terminal witnesses (replaced by real-time `B`/`C`/`L`/`D` analytic exits, including moving diagonal threats and 4-bit high-zone parity tags). The even-height strategy also retains `SG3` (`106` archived modules). The public `v1.2.0` inventory counts **1,339** project modules in total (down from 3,204 in `v1.0.0` and 3,002 in `v1.1.0`). [SG5Zero & SGZZero acceptance receipt](receipts/SG5_SGZ_ZERO_ACCEPTANCE.json) · [STopZero acceptance receipt](receipts/STOP_ZERO_ACCEPTANCE.json) · [Certificate inventory](certificates/sources.json)

## Citation and related work

The English and Chinese manuscripts carry the byline **GPT, Claude and Gemini**. Cite the tagged version used in your work. Original project code and proof sources use the MIT license. All manuscripts use CC BY 4.0. [Citation](CITATION.cff) · [Code license](LICENSE) · [Manuscript license](paper/LICENSE.txt)

The proofs for one to four columns are maintained in their own repository. [Narrow Connect Four](https://github.com/wugang6812/narrow-connect-four)
