# Companion Edge-Opening & Obstruction Formalization (`v1.3.0`–`v1.3.2`)

Release `v1.3.0` preserved the entire `v1.2.0` centre-opening and stretching proof intact (`1,339` modules, unchanged Paper 1 manuscripts) and added `48` kernel-verified companion modules under [`lean/C4W5/Edge/`](../lean/C4W5/Edge/) (`26` hand-written theory/entry modules in Git + `22` generated data/shard modules in `c4w5-edge-source.zip`).

Release `v1.3.1` preserved both `v1.2.0` and `v1.3.0` strictly unchanged and added `61` kernel-verified modules (`10` theory/entry modules in Git + `51` generated data/shard modules in `c4w5-edge-v131-source.zip`), the illustrated Chinese companion Paper 2, proof-term dependency audit reports under [`reports/`](../reports/), and companion tools under [`tools/`](../tools/).

Release **`v1.3.2`** preserves `v1.2.0` (`1,339` modules), `v1.3.0` (`48` modules, byte-identical `c4w5-edge-source.zip`, unchanged `lean/C4W5/Edge/All.lean` and `receipts/EDGE_V130_ACCEPTANCE.json`), and `v1.3.1` (`61` modules, byte-identical `c4w5-edge-v131-source.zip`, `receipts/EDGE_V131_ACCEPTANCE.json`, and byte-identical `c4w5-linux-x86_64-replay-cache.zip`) strictly unchanged, and adds:
- **4 pure-analytic, zero-table Lean 4.34.0-rc2 modules** (`7,106` lines total, zero new generated shards) proving the exact complementary upper bound for all $m \ge 3$ — upgrading the centre-opening obstruction theorem from `≥ 18m - 29` to exact equality **`= 18m - 29`** — bringing the verified total to **1,452 project modules** (`1,364` cached + `88` compiled fresh in `quick` mode) and **44 public endpoints** in [`lean/CheckEndpoints.lean`](../lean/CheckEndpoints.lean).
- **Updated 32-page Companion Paper 2 (illustrated Chinese edition)**: [`paper/zh/five_columns_edge_zh.pdf`](../paper/zh/five_columns_edge_zh.pdf) (standalone XeLaTeX source [`paper/zh/five_columns_edge_zh.tex`](../paper/zh/five_columns_edge_zh.tex)), documenting the complete analytic upper bound, new TikZ Figure 5, and retiring Open Problem 4 so that every main theorem in Paper 2 is now a Lean 4 kernel theorem.

> **Editorial split (Paper 1 vs. companion Paper 2).** Paper 1 (`paper/en/five_columns_draw_en.pdf`, `paper/zh/five_columns_draw_zh.pdf`) stays focused on the centre-opening (`B2`) + alternating-wall + stretching (`STopZero` / `SG5Zero` / `SGZZero`) framework as the structural pathway toward wider boards. Paper 2 (`paper/zh/five_columns_edge_zh.pdf`) develops the edge-opening zero-stretch theorem, exact `= 18m - 29` centre-opening obstructions, exact uniform & per-height active-switch budgets, minimal Mealy quotient state machines, and direct claim proofs formalized across `v1.3.0`–`v1.3.2`.

---

## Five Kernel-Verified Pillars (`v1.3.0`, frozen `C4W5.Edge.All`)

All 11 `v1.3.0` public declarations in [`lean/CheckEndpoints.lean`](../lean/CheckEndpoints.lean) are checked purely by the Lean 4.34.0-rc2 kernel (zero `sorry`, zero `native_decide`, standard axioms strictly within `[propext, Classical.choice, Quot.sound]`):

| Pillar | Entry module | Main theorem(s) | Summary |
| --- | --- | --- | --- |
| **1. Zero-stretch edge-opening proof & exact `B0` classification** | [`C4W5.Edge.EdgeClassification`](../lean/C4W5/Edge/EdgeClassification.lean) | `Grand.Quick.black_nonloss_five_columns`, `Grand.Quick.safe_edge_iff`, `Grand.Quick.draw_edge_iff` | Solves Open Problem 2 negatively on five columns: opening in edge column `0` (mirror `4`) avoids loss at every positive even height $H = 2m \neq 4$, with a single fixed $K = 10$ zone certificate (`54,997` rows; `110,191` rows across all 6 roots, 3 shards `QuickPart0..2`, using real-time `C` + `clear` + single-cell long-threat `L` exits) covering all even $H \ge 12$ with **zero stretching**. Combined with `B0H4Loss` and `FiveAllis.white_nonloss_five`, proves `IsDraw (2*m) (play (emptyBoard 5) 0 .black) ↔ m ≠ 2`. |
| **2. Infinite centre-opening obstruction families (lower bound)** | [`C4W5.Edge.ObstructionCount`](../lean/C4W5/Edge/ObstructionCount.lean), [`C4W5.Edge.Prototype`](../lean/C4W5/Edge/Prototype.lean) | `Grand.Obstructions.distinct_white_winning_roots` | Zero-table algebraic/geometric proof that for every $m \ge 3$ ($H = 2m \ge 6$), at least **$18m - 29$ pairwise distinct** centre-capped passive-cover roots $P(m; a, b, c, d)$ are forced White wins against *all* legal Black strategies: **$12m - 15$** via pure passive vertical covering (`CapArithmetic`, `PassiveReceipt`) plus **$6m - 14$** via a single cross-column parity-flip switch (`CrossGeometry`, `CrossTransitions`, `CrossReceipt`). Upgraded to exact equality `= 18m - 29` in `v1.3.2`. |
| **3. Exact optimal uniform active-switch budget `= 5`** | [`C4W5.Edge.Optimal`](../lean/C4W5/Edge/Optimal.lean) | `Grand.Optimal.uniform_iff`, `Grand.Optimal.black_nonloss_five_columns` | Defines an active switch as a Black non-cover reply (`e ≠ w`) that is neither an immediate four nor forced by a full column. Proves `Uniform b ↔ 5 ≤ b` across all positive even heights: `SwitchReceipt` (`5` shards, `513,883` rows) proves `4` switches fail for *every* opening `c : Fin 5` on $5 \times 8$, while `CreditReceipt` (`5` shards, `179,015` rows) proves `5` switches suffice for every $m \ge 1$. |
| **4. Minimal Mealy quotient machines** | [`C4W5.Edge.MealyKernel`](../lean/C4W5/Edge/MealyKernel.lean), `C4W5.Edge.MealyReceipt` | `Grand.Mealy.Data.compact_distinct`, `compact_reachable`, `five_distinct`, `five_reachable` | Kernel-proves pairwise trace-distinguishability and root reachability for both minimal Mealy quotient state machines: **49,869 states** (compact zero-stretch strategy) and **77,223 states** (uniform 5-switch strategy). |
| **5. Zero-table direct root claims** | [`C4W5.Edge.DirectClaims`](../lean/C4W5/Edge/DirectClaims.lean) | `Grand.Direct.five_roots` | Proves five former `CompactZone` sub-roots (`Z8_G1`, `Z8_side11`, `Z8_side15`, `Z8_side21`, `Z8_side25`) directly with zero strategy table, lowering their valid height bound from $H \ge 10$ to $H \ge 6$. |

---

## Five `v1.3.1` Formal Upgrades (`21` Public Endpoints)

Every `v1.3.1` declaration in [`lean/CheckEndpoints.lean`](../lean/CheckEndpoints.lean) is kernel-checked with zero `sorry`, zero `native_decide`, and axioms strictly within `[propext, Classical.choice, Quot.sound]` (`bankTrace_eq_mealy_credit` and `bankTrace_eq_mealy_quick` need only `[propext, Quot.sound]`):

| Upgrade | Git theory/entry module(s) | Main theorem(s) | Summary |
| --- | --- | --- | --- |
| **1. Zero-stretch unified all-heights draw & proof-term dependency audit** | [`ZeroStretchUnified`](../lean/C4W5/Edge/ZeroStretchUnified.lean), [`DependencyAudit`](../lean/C4W5/Edge/DependencyAudit.lean), [`ZeroStretchAudit`](../lean/C4W5/Edge/ZeroStretchAudit.lean) | `Grand.ZeroStretch.five_columns_draw_zero_stretch`, `five_columns_even_draw_zero_stretch`, `five_columns_neither_player_wins_zero_stretch` | Combines `Grand.Quick.black_nonloss_five_columns`, `FiveAllis.white_nonloss_five`, and `C4W5Gen.five_columns_draw_of_even` into a single all-heights draw theorem $\forall h \in \mathbb{N}$. Meta-command `#grand_deps` traverses the kernel-checked environment and confirms **0 stretch lemmas** and **0 historical Paper 1 even certificates** across `Grand.Exits.edge` (`26` modules / `908` decls), `Grand.Quick.black_nonloss_five_columns` (`33` / `7,711`), and `five_columns_draw_zero_stretch` (`163` / `10,680`); full listings in [`reports/`](../reports/). |
| **2. Pure-cover reachability of centre-capped roots** | [`ObstructionReach`](../lean/C4W5/Edge/ObstructionReach.lean) | `Grand.Obstructions.pure_cover_no_four`, `capped_reachable`, `capped_reachable_from_empty` | Zero-table analytic proof that for every $m \ge 1$ and every bounded seed $0 \le a,b,c,d \le m$, `capped m s` is legally reachable from `emptyBoard 5` via `B2` and pure same-column covering with no premature four-in-a-row of either colour along any prefix. |
| **3. Exact per-height active-switch optima ($H = 2, 4, 6, 8$)** | [`SwitchSmallKernel`](../lean/C4W5/Edge/SwitchSmallKernel.lean), [`SmallSwitchOptimal`](../lean/C4W5/Edge/SmallSwitchOptimal.lean) | `Grand.SwitchSmall.Data.optimal_h2`, `optimal_h2_edge`, `optimal_h4`, `optimal_h6`, `optimal_h8` | Proves exact optima over all five openings: **`0`** ($H=2$, via `B2` with 1-row `h2c2Bank`), **`2`** ($H=4$, via `B2`), **`4`** ($H=6$, via `B0`), **`5`** ($H=8$, via `B0`), plus **`1`** for $H=2$ under fixed edge opening `B0`. Refutation banks (`3`, `864`, `43,789` rows) are checked across 16 shards (`SmallSwitchPart0..15` in `c4w5-edge-v131-source.zip`); upper bounds are extracted directly from `CreditReceipt` via `credit_real_at`. |
| **4. Formal Myhill–Nerode minimality** | [`MealyMinimality`](../lean/C4W5/Edge/MealyMinimality.lean) | `Grand.Mealy.minimal_injection_of_good`, `minimal_card_of_good`, `compact_minimal`, `five_minimal` | Formalizes Myhill–Nerode state-count minimality for any finite deterministic Mealy machine matching the root traces of a `Good` machine, yielding explicit cardinality lower bounds `49869 ≤ card` and `77223 ≤ card`. |
| **5. End-to-end strategy-bank ↔ Mealy simulation bridge** | [`CursorBridge`](../lean/C4W5/Edge/CursorBridge.lean), [`QuickCursorReceipt`](../lean/C4W5/Edge/QuickCursorReceipt.lean), [`CursorReceipt`](../lean/C4W5/Edge/CursorReceipt.lean) | `bankTrace_eq_mealy_credit`, `bankTrace_eq_mealy_quick`, `compact_all_roots_trace_eq`, `compact_strategy_minimal`, `five_all_roots_trace_eq`, `five_strategy_minimal` | Defines independent strategy-bank trace semantics `bankTrace` and kernel-verifies full row-by-row `LinkedQuick` / `Linked` + `alignedB` across all 12 roots (6 compact + 6 five-switch, 16 shards each in `c4w5-edge-v131-source.zip`), lifting Myhill–Nerode minimality directly to the verified strategy banks themselves. |

---

## Pure-Analytic `v1.3.2` Exact `= 18m - 29` Obstruction Theorem (`9` Public Endpoints)

All 4 new modules (`7,106` lines total, 0 tables, 0 generated shards) live directly in Git and compile fresh in `verify.py quick`, with all 9 exported theorems depending strictly on `[propext, Classical.choice, Quot.sound]`:

| Module | Lines | Key theorem(s) | Mathematical role |
| --- | ---: | --- | --- |
| [`C4W5.Edge.ObstructionEasy`](../lean/C4W5/Edge/ObstructionEasy.lean) | 1,503 | `partition_non_known`, `easy_case_safe`, `small3_safe` | Exact algebraic partition of all bounded non-known seeds ($\neg\text{known}(s) \wedge \neg\text{known}(\text{rev}(s))$) into `EasyCase`, `Small3`, `SmallB2` (+ mirror), `GroupBLt` (+ mirror), `GroupBGt` (+ mirror); 1-move row-0 geometry, immediate diagonal wins, and fixed depth-3 exit trees for `Small3`. |
| [`C4W5.Edge.ObstructionBLtD`](../lean/C4W5/Edge/ObstructionBLtD.lean) | 1,305 | `bltd_safe` | Four-phase parity invariant after Black opens at `(4, 2d)` for all `GroupBLt` seeds ($2 \le b < d < m$, $m \ge 4$), converging to the diagonal win or `C4W5.LongThreat.Hyp`. |
| [`C4W5.Edge.ObstructionBGtD`](../lean/C4W5/Edge/ObstructionBGtD.lean) | 4,004 | `small_b2_safe`, `bgtd_safe` | Supported-White-stone lemma, tracked exception set, and single-odd-column invariant covering both `SmallB2` ($m \ge 3$) and `GroupBGt` ($3 \le b < m, 1 \le d < b$, $m \ge 4$) via column-4 finish / ordinary covers. |
| [`C4W5.Edge.ObstructionExact`](../lean/C4W5/Edge/ObstructionExact.lean) | 294 | `non_known_safe`, `white_winning_iff_roots`, `exact_white_winning_roots_card` | Assembles mirror symmetry and the `v1.3.0` lower bound to prove for all $m \ge 3$: a bounded seed is White-winning iff it lies in `roots m`, and `Fintype.card { s : Fin (m + 1)⁴ // ¬ CanAvoidLoss (2 * m) .black (capped m s) } = 18 * m - 29`. |

---

## Independent Tools & Reports (`tools/`, `reports/`)

- [`tools/edge/strategy.py`](../tools/edge/strategy.py): pure-stdlib executable implementations of `EdgeStrategy(H)` (`9,906` shared boolean tests, `38.9 KB` compressed), `FiveStrategy(H)` (embedded `77,223`-state 5-switch Mealy quotient, `394 KB` xz), `BoundedStrategy(H, "switches")` (table-free bounded search), and `ProjectedStrategy(H)` (bottom-10-row-only interface tested up to $H = 10^{100}$).
- [`tools/edge/passive_cap.py`](../tools/edge/passive_cap.py) & [`tools/edge/check.py`](../tools/edge/check.py): wired into `python3 scripts/check_tables.py` (CI-verified on every push and release).
- Companion scripts and C++ solvers under [`tools/`](../tools/): `verify_bank.py`, `mealy_quotient.py`, `cover_probe.py`, `check_dependencies.py`, `wide_caps.cpp`, `probe.cpp`, `bound_refute.cpp` (with `solver.hpp`, `long_leaf.hpp`, `grand.cpp`, `constrained_zone.cpp`), and exhaustive centre-capped seed tables [`tools/exact_cap_tsvs/`](../tools/exact_cap_tsvs/) (`a2..a16*.tsv`).
- Kernel proof-term dependency audit outputs under [`reports/`](../reports/): `dep_audit_summary.json`, `geometry_dependencies.tsv`, `theorem_dependencies.tsv`, `unified_zero_stretch_dependencies.tsv`.

---

## Historical & Superseded Exploration Artifacts

Earlier un-compacted prototypes (including the first-generation pure-`C`-exit `1,457,361`-row $K=10$ table `GrandData`/`GrandPart0..4`, the monolithic `QuickReceipt` layout, and standalone single-height `B0H2`/`B0H6`/`B0H8` tables) were superseded by the 13x smaller `C + clear + L` three-shard `QuickChecked` formalization (`110,191` rows) and are intentionally excluded from the Git repository and Release assets.
