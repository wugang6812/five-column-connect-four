import C4W5.Compact.SG5Zero.Soundness
import C4W5.Compact.SG5Zero.CfgSpecs
import C4W5.Compact.SG5Zero.C0Main
import C4W5.Compact.SG5Zero.C1Main
import C4W5.Compact.SG5Zero.C2Main
import C4W5.Compact.SG5Zero.C3Main

/-!
# `C4W5.Compact.SG5Zero`: Drop-in Kernel-Verified Replacement for `SG5LongPacked`

Proves:
- `g5_tight : ∀ b : Nat, 5 ≤ b → Safe (2 * b + 2) (G b)`
- `g5_mid   : ∀ b : Nat, 5 ≤ b → Safe (2 * b + 4) (G b)`

Zero `sorry`, zero `native_decide`, strictly standard axioms `[propext, Classical.choice, Quot.sound]`.
-/

namespace C4W5.Compact.SG5Zero
open Connect4.NarrowBoards
open C4W5

set_option linter.deprecated false

theorem g5_tight : ∀ b : Nat, 5 ≤ b → Safe (2 * b + 2) (G b) := by
  intro b hb
  by_cases hb5 : b = 5
  · subst hb5
    have hH : 2 * 5 + 2 = C0.cfg.N + 0 := rfl
    rw [hH]
    refine pInv_safe C0.bank_ok (root_pInv c0_spec (by decide) (fun _ => rfl) (by decide) ?_)
    rw [rootRec_key]; exact C0.root_mem
  · have hb6 : 6 ≤ b := by omega
    have hH : 2 * b + 2 = C1.cfg.N + 2 * (b - 6) := by change 2 * b + 2 = 14 + 2 * (b - 6); omega
    rw [hH]
    refine pInv_safe C1.bank_ok (root_pInv c1_spec (by omega) (fun h => by cases h)
      (by change 14 - 1 + 2 * (b - 6) = 2 * b + 1; omega) ?_)
    rw [rootRec_key]; exact C1.root_mem

theorem g5_mid : ∀ b : Nat, 5 ≤ b → Safe (2 * b + 4) (G b) := by
  intro b hb
  by_cases hb5 : b = 5
  · subst hb5
    have hH : 2 * 5 + 4 = C2.cfg.N + 0 := rfl
    rw [hH]
    refine pInv_safe C2.bank_ok (root_pInv c2_spec (by decide) (fun _ => rfl) (by decide) ?_)
    rw [rootRec_key]; exact C2.root_mem
  · have hb6 : 6 ≤ b := by omega
    have hH : 2 * b + 4 = C3.cfg.N + 2 * (b - 6) := by change 2 * b + 4 = 16 + 2 * (b - 6); omega
    rw [hH]
    refine pInv_safe C3.bank_ok (root_pInv c3_spec (by omega) (fun h => by cases h)
      (by change 16 - 3 + 2 * (b - 6) = 2 * b + 1; omega) ?_)
    rw [rootRec_key]; exact C3.root_mem

#print axioms g5_tight
#print axioms g5_mid

end C4W5.Compact.SG5Zero
