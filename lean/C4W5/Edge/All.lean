import C4W5.Edge.EdgeClassification
import C4W5.Edge.ObstructionCount
import C4W5.Edge.Prototype
import C4W5.Edge.Optimal
import C4W5.Edge.MealyReceipt
import C4W5.Edge.CursorKernel
import C4W5.Edge.DirectClaims

/-!
# Companion Edge-Opening & Obstruction Formalization (`v1.3.0`)

Aggregates the five kernel-verified companion results for five-column Connect Four
at even heights, developed alongside the original centre-opening and stretching proof:

1. **Zero-stretch edge-opening proof & exact classification** (`C4W5.Edge.QuickChecked`,
   `C4W5.Edge.EdgeClassification`): opening in edge column `0` (mirror `4`) avoids loss
   at every positive even height `H = 2*m` except `H = 4` (`m = 2`), with a single
   `K = 10` fixed-zone certificate (`54,997` rows) covering all even `H >= 12` with zero
   stretching (`Grand.Quick.draw_edge_iff`, `Grand.Quick.black_nonloss_five_columns`).
2. **Infinite centre-opening obstruction families** (`C4W5.Edge.ObstructionCount`,
   `C4W5.Edge.Prototype`): zero-table algebraic proof that for every `m >= 3` at least
   `18*m - 29` distinct centre-capped passive-cover roots are forced White wins
   (`12*m - 15` passive 0-switch + `6*m - 14` single-cross-switch).
3. **Exact optimal uniform active-switch budget `= 5`** (`C4W5.Edge.Optimal`):
   `Grand.Optimal.uniform_iff` proves `Uniform b <-> 5 <= b` across all positive even
   heights (matching the real-board `H = 8` all-openings 4-switch refutation in
   `C4W5.Edge.SwitchReceipt` with the all-even-heights 5-switch strategy in
   `C4W5.Edge.CreditReceipt`).
4. **Minimal Mealy quotient machines** (`C4W5.Edge.MealyReceipt`, `C4W5.Edge.CursorKernel`):
   trace-distinguishability and reachability of the `49,869`-state compact strategy
   quotient and the `77,223`-state 5-switch strategy quotient.
5. **Zero-table direct root claims** (`C4W5.Edge.DirectClaims`): table-free direct claim
   proofs for five former `CompactZone` roots (`Z8_G1`, `Z8_side11`, `Z8_side15`,
   `Z8_side21`, `Z8_side25`), lowering their valid height bound to `H >= 6`.
-/
