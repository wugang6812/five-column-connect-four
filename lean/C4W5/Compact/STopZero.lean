import C4W5.Compact.STopZero.BlockC

/-!
# Zero-Shard `STop`: `∀ m ≥ 3, Safe (2 * m) (Top m)`

Replaces the 172-shard, 197,869-row + 37,785-witness `STopLongPacked` certificate with a
**0-shard, 0-external-table** proof:
- Block A (Grab-Top): pure analytic `BlackInvariant` (0 states)
- Block B (`D m (m - 1)`): pure analytic `BlackInvariant` (0 states)
- Block D0 (`D m 0`): pure analytic `BlackInvariant` (0 states, 0 caps in Phase 1)
- Block D1 (`D m 1`): pure analytic `BlackInvariant` (0 states, ≤ 1 cap)
- Block C (`D m j`, `2 ≤ j ≤ m - 2`): unified 2-line sidegame (112 reachable states, pure kernel `decide`)

Drop-in replacement for `STopLongPacked.top_all` in `C4W5/Compact/StretchComplete.lean`.
-/

namespace C4W5.Compact.STopZero
open C4W5
open C4W5.STopZero

theorem top_all_ge3 : ∀ m : Nat, 3 ≤ m → Safe (2 * m) (Top m) := by
  intro m hm
  apply top_of_Dj m hm
  intro j hj
  by_cases hjlast : j = m - 1
  · subst hjlast; exact d_last_safe m hm
  · by_cases hj0 : j = 0
    · subst hj0; exact d0_safe m hm
    · by_cases hj1 : j = 1
      · subst hj1; exact d1_safe m hm
      · exact d_mid_safe m j (by omega) (by omega) (by omega)

/-- Drop-in replacement for `STopLongPacked.top_all`. -/
theorem top_all : ∀ m : Nat, 5 ≤ m → Safe (2 * m) (Top m) :=
  fun m hm => top_all_ge3 m (by omega)

#print axioms top_all

end C4W5.Compact.STopZero
