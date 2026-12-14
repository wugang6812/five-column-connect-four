# Five-Column Connect Four Is a Draw at Every Finite Height

On an empty board with **five columns and any finite number of rows**, both players can prevent a loss. This includes height zero. Gravity makes every move fall to the lowest free cell in its column. Four consecutive stones of one colour win horizontally, vertically or diagonally.

[Paper 1 English (PDF, 42 pp.)](paper/en/five_columns_draw_en.pdf) · [Paper 1 中文论文 (PDF, 36 pp.)](paper/zh/five_columns_draw_zh.pdf) · [Paper 2 边列开局与零拉伸中文论文 (PDF, 32 pp.)](paper/zh/five_columns_edge_zh.pdf) · [中文说明](README.zh-CN.md) · [Version 1.4.0 and certificates](https://github.com/wugang6812/five-column-connect-four/releases/tag/v1.4.0) · [Edge-opening & obstruction companion notes](docs/edge-companion.md)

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

The quick replay verifies all 1,386 source hashes across five source archives and 1,215 cached Linux objects, compiles all 171 core, theory, and analytic modules fresh from source — including the entire 100-module pure-analytic `LongWallZero` proof (`Phase5.PreUCap.from_G`, 0 shards, 0 tables), the entire 7-module analytic `STopZero` proof (4-line parity invariant, 0 bitmaps), all 40 `C4W5.Edge` companion theory and entry modules (`EdgeClassification`, `ZeroStretchUnified`, `ObstructionCount`, `ObstructionReach`, `ObstructionEasy`, `ObstructionBLtD`, `ObstructionBGtD`, `ObstructionExact`, `Optimal`, `SwitchSmallKernel`, `SmallSwitchOptimal`, `MealyKernel`, `MealyMinimality`, `CursorKernel`, `CursorBridge`, `QuickCursorReceipt`, `CursorReceipt`, `DirectClaims`, `DependencyAudit`, `ZeroStretchAudit`, etc.), the game rules, `Contracts`, `StretchRoutes`, `StretchComplete`, `SG3LongPacked.Main`, and the unified theorem — and checks the exact types and axiom dependencies of all 46 public declarations (5 Paper 1 finite-height endpoints including `C4W5.Compact.LongWallZero.from_G` and `C4W5.Compact.stretch_families` + 11 `v1.3.0` companion endpoints + 21 `v1.3.1` endpoints + 9 `v1.3.2` exact obstruction endpoints). The full replay compiles all 1,386 project modules from source with zero cache. [Full and offline instructions](docs/reproduction.md) · [Endpoint type checks](lean/CheckEndpoints.lean) · [v1.3.4 CI](https://github.com/wugang6812/five-column-connect-four/actions/runs/49142840210) · [v1.3.3 CI](https://github.com/wugang6812/five-column-connect-four/actions/runs/47959746012)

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

## Zero-table analytic wall closures (`v1.4.0` `LongWallZero` + `v1.3.4` `STopZero`) & Paper 1

Release **`v1.4.0`** eliminates **both** remaining sharded projection-table subsystems for the unbounded long-wall roots $G(b)$ ($b \ge 5$) — retiring [`SG5Zero`](receipts/SG5_SGZ_ZERO_ACCEPTANCE.json) (`77` modules, `60` shards, `112,900` projected records, `c4w5-sg5zero-source.zip` `4.03 MB`) and `SGZZero` (`89` modules, `77` shards, `144,249` projected valuations, `c4w5-sgzzero-source.zip` `5.15 MB`) — in favour of a single **0-shard, 0-table** pure-analytic Lean 4 proof **[`C4W5.Compact.LongWallZero`](lean/C4W5/Compact/LongWallZero.lean)** (`100` Git-tracked modules, `9,163` lines, proving `Phase5.PreUCap.from_G : ∀ H even, 5 ≤ b → 2 * b + 2 ≤ H → Safe H (G b)` via a mobile-$\mathrm{W}_5$ early-swap shield, pre-cap defensive cone, and triangle track lift). Together with the zero-bitmap 4-line parity invariant `STopZero` (`v1.3.4`), **both** unbounded upper wall families ($\mathrm{Top}(m)$ and $G(b)$ for $b \ge 5$) are now 100% table-free, cutting total repository modules from `1,452` to **`1,386`** (`1,273` Paper 1 + `113` companion Paper 2), retiring `2` source archives (`7 → 5`, saving `9.18 MB`), and shrinking `c4w5-linux-x86_64-replay-cache.zip` from `1,364` to **`1,215`** cached `.olean`s (**`-38.71 MiB`**).

Both bilingual **Paper 1** manuscripts ([English, 42 pp.](paper/en/five_columns_draw_en.pdf) and [Chinese, 36 pp.](paper/zh/five_columns_draw_zh.pdf)) are updated in-place to document `LongWallZero` (`§6.5`) while preserving the complete reusable $D \le 8$ union/intersection static-projection methodology (`§4.6`, `§§6.6–6.7`, `Appendix A.2`) and self-contained Python/C++ reference checkers under `tools/tables/`. Paper 2 ([`five_columns_edge_zh.pdf`](paper/zh/five_columns_edge_zh.pdf)) and all five remaining source ZIPs stay 100% byte-identical.

| Release / Module | What it proves | Table records | Terminal witnesses | Shards |
| --- | --- | ---: | ---: | ---: |
| `v1.0.0` (`STop` + `SG5` + `SGZ5R`) | `top_all`, `g5_tight`, `g5_mid`, `g5_wide` | 1,905,890 | 530,957 | 1,656 |
| `v1.1.0` (`STopZero` + `SG5` + `SGZ5R`) | `top_all_ge3` + 3 stretch tables | 1,708,021 | 493,172 | 1,484 |
| `v1.2.0`–`v1.3.4` (`SG5Zero` + `SGZZero`) | `g5_tight`, `g5_mid`, `g5_wide` (archived) | 257,149 | 0 | 137 |
| **`v1.4.0` [`C4W5.Compact.STopZero`](lean/C4W5/Compact/STopZero.lean)** | `top_all_ge3` ($\forall m \ge 3$, 4-line parity) | **0** | **0** | **0** |
| **`v1.4.0` [`C4W5.Compact.LongWallZero`](lean/C4W5/Compact/LongWallZero.lean)** | `from_G`, `g5_tight`, `g5_mid`, `g5_wide` ($\forall b \ge 5$) | **0** | **0** | **0** |

The sole remaining unbounded stretch certificate in the even-height proof is `SG3` (`106` archived modules). [LongWallZero acceptance receipt](receipts/LONG_WALL_ZERO_ACCEPTANCE.json) · [STopZero acceptance receipt](receipts/STOP_ZERO_ACCEPTANCE.json) · [Archived SG5Zero/SGZZero receipt](receipts/SG5_SGZ_ZERO_ACCEPTANCE.json) · [Certificate inventory](certificates/sources.json)

## Citation and related work

The English and Chinese manuscripts carry the byline **GPT, Claude and Gemini**. Cite the tagged version used in your work. Original project code and proof sources use the MIT license. All manuscripts use CC BY 4.0. [Citation](CITATION.cff) · [Code license](LICENSE) · [Manuscript license](paper/LICENSE.txt)

The proofs for one to four columns are maintained in their own repository. [Narrow Connect Four](https://github.com/wugang6812/narrow-connect-four)
