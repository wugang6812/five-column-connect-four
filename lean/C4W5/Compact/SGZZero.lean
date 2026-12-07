import C4W5.Compact.SGZZero.Soundness
import C4W5.Compact.SGZZero.CfgSpecs
import C4W5.Compact.SGZZero.Z0Main
import C4W5.Compact.SGZZero.Z1Main

/-!
# `C4W5.Compact.SGZZero`: Drop-in Kernel-Verified Replacement for `SGZLongPacked`

Proves:
- `g5_wide : ∀ m b : Nat, 5 ≤ b → b + 3 ≤ m → Safe (2 * m) (G b)`

Zero `sorry`, zero `native_decide`, strictly standard axioms `[propext, Classical.choice, Quot.sound]`.
-/

namespace C4W5.Compact.SGZZero
open Connect4.NarrowBoards
open C4W5

set_option linter.deprecated false

theorem g5_wide : ∀ m b : Nat, 5 ≤ b → b + 3 ≤ m → Safe (2 * m) (G b) := by
  intro m b hb hm
  by_cases hb5 : b = 5
  · subst hb5
    refine zInv_safe Z0.bank_ok (root_zInv z0_spec (D := 0) (H := 2 * m) (by decide) (fun _ => rfl)
      (by omega) (by change 14 + 0 + 2 ≤ 2 * m; omega) (by decide) ?_)
    rw [rootRec_key]; exact Z0.root_mem
  · have hb6 : 6 ≤ b := by omega
    refine zInv_safe Z1.bank_ok (root_zInv z1_spec (D := 2 * (b - 6)) (H := 2 * m)
      (by omega) (fun h => by cases h) (by omega)
      (by change 16 + 2 * (b - 6) + 2 ≤ 2 * m; omega)
      (by change 16 - 3 + 2 * (b - 6) = 2 * b + 1; omega) ?_)
    rw [rootRec_key]; exact Z1.root_mem

#print axioms g5_wide

end C4W5.Compact.SGZZero
