# Companion Edge-Opening & Obstruction Formalization (`v1.3.0`)

Release `v1.3.0` keeps the entire `v1.2.0` centre-opening and stretching proof intact (`1,339` modules, unchanged Paper 1 manuscripts) and adds a self-contained, Lean 4.34.0-rc2 kernel-verified companion formalization under [`lean/C4W5/Edge/`](../lean/C4W5/Edge/) (`48` new modules: `26` hand-written theory/entry modules tracked in Git + `22` generated certificate data/shard modules in `c4w5-edge-source.zip`).

> **Editorial split (Paper 1 vs. companion Paper 2).** The original bilingual manuscript (`paper/en/`, `paper/zh/`) stays focused on the centre-opening (`B2`) + alternating-wall + stretching (`STopZero` / `SG5Zero` / `SGZZero`) framework, because that structural line is the natural pathway toward wider boards (such as seven-column even-height first-player wins). The edge-opening zero-stretch theorem, centre-opening obstructions, exact optimal active-switch budget (`5`), and minimal Mealy quotient machines introduced in `v1.3.0` form the formal basis of a separate companion manuscript.

---

## Five Kernel-Verified Pillars (`C4W5.Edge.All`)

All 11 new public declarations in [`lean/CheckEndpoints.lean`](../lean/CheckEndpoints.lean) are checked purely by the Lean 4.34.0-rc2 kernel (zero `sorry`, zero `native_decide`, standard axioms strictly within `[propext, Classical.choice, Quot.sound]`):

| Pillar | Entry module | Main theorem(s) | Summary |
| --- | --- | --- | --- |
| **1. Zero-stretch edge-opening proof & exact `B0` classification** | [`C4W5.Edge.EdgeClassification`](../lean/C4W5/Edge/EdgeClassification.lean) | `Grand.Quick.black_nonloss_five_columns`, `Grand.Quick.safe_edge_iff`, `Grand.Quick.draw_edge_iff` | Solves Open Problem 2 negatively on five columns: opening in edge column `0` (mirror `4`) avoids loss at every positive even height $H = 2m \neq 4$, with a single fixed $K = 10$ zone certificate (`54,997` rows; `110,191` rows across all 6 roots, 3 shards `QuickPart0..2`, using real-time `C` + `clear` + single-cell long-threat `L` exits) covering all even $H \ge 12$ with **zero stretching**. Combined with `B0H4Loss` and `FiveAllis.white_nonloss_five`, proves `IsDraw (2*m) (play (emptyBoard 5) 0 .black) ↔ m ≠ 2`. |
| **2. Infinite centre-opening obstruction families** | [`C4W5.Edge.ObstructionCount`](../lean/C4W5/Edge/ObstructionCount.lean), [`C4W5.Edge.Prototype`](../lean/C4W5/Edge/Prototype.lean) | `Grand.Obstructions.distinct_white_winning_roots` | Zero-table algebraic/geometric proof that for every $m \ge 3$ ($H = 2m \ge 6$), at least **$18m - 29$ pairwise distinct** centre-capped passive-cover roots $P(m; a, b, c, d)$ are forced White wins against *all* legal Black strategies: **$12m - 15$** via pure passive vertical covering (`CapArithmetic`, `PassiveReceipt`) plus **$6m - 14$** via a single cross-column parity-flip switch (`CrossGeometry`, `CrossTransitions`, `CrossReceipt`). Exhaustive real-board solvers confirm exact equality (`= 18m - 29`) for $H = 6, 8, 10, 12, 14, 16$. |
| **3. Exact optimal uniform active-switch budget `= 5`** | [`C4W5.Edge.Optimal`](../lean/C4W5/Edge/Optimal.lean) | `Grand.Optimal.uniform_iff`, `Grand.Optimal.black_nonloss_five_columns` | Defines an active switch as a Black non-cover reply (`e ≠ w`) that is neither an immediate four nor forced by a full column. Proves `Uniform b ↔ 5 ≤ b` across all positive even heights: `SwitchReceipt` (`5` shards) proves `4` switches fail for *every* opening `c : Fin 5` on the real $5 \times 8$ board, while `CreditReceipt` (`5` shards) proves `5` switches suffice for every $m \ge 1$ (`(1, 2, 4, 5, 5, 5)` switches across $H = 2, 4, 6, 8, 10, \ge 12$). |
| **4. Minimal Mealy quotient machines** | [`C4W5.Edge.MealyKernel`](../lean/C4W5/Edge/MealyKernel.lean), `C4W5.Edge.MealyReceipt` | `Grand.Mealy.Data.compact_distinct`, `compact_reachable`, `five_distinct`, `five_reachable` | Kernel-proves pairwise trace-distinguishability and root reachability for both minimal Mealy quotient state machines: **49,869 states** (compact zero-stretch strategy) and **77,223 states** (uniform 5-switch strategy). |
| **5. Zero-table direct root claims** | [`C4W5.Edge.DirectClaims`](../lean/C4W5/Edge/DirectClaims.lean) | `Grand.Direct.five_roots` | Proves five former `CompactZone` sub-roots (`Z8_G1`, `Z8_side11`, `Z8_side15`, `Z8_side21`, `Z8_side25`) directly with zero strategy table, lowering their valid height bound from $H \ge 10$ to $H \ge 6$. |

---

## Independent Stdlib Python Tools (`tools/edge/`)

- [`tools/edge/strategy.py`](../tools/edge/strategy.py): pure-stdlib executable implementations of `EdgeStrategy(H)` (`9,906` shared boolean tests, `38.9 KB` compressed), `FiveStrategy(H)` (embedded `77,223`-state 5-switch Mealy quotient, `394 KB` xz), `BoundedStrategy(H, "switches")` (table-free bounded search), and `ProjectedStrategy(H)` (bottom-10-row-only interface tested up to $H = 10^{100}$).
- [`tools/edge/passive_cap.py`](../tools/edge/passive_cap.py): exact constant-time algebraic classifier for centre-capped roots under passive White covering and single cross-switch pairing.
- [`tools/edge/check.py`](../tools/edge/check.py): wired into `python3 scripts/check_tables.py` (CI-verified on every push and release).

---

## Historical & Superseded Exploration Artifacts

Earlier un-compacted prototypes (including the first-generation pure-`C`-exit `1,457,361`-row $K=10$ table `GrandData`/`GrandPart0..4`, the monolithic `QuickReceipt` layout, and standalone single-height `B0H2`/`B0H6`/`B0H8` tables) were superseded by the 13x smaller `C + clear + L` three-shard `QuickChecked` formalization (`110,191` rows) and are intentionally excluded from the Git repository and Release assets.
