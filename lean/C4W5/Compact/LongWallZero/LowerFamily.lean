import C4W5.Compact.LongWallZero.LowerSecond

/-! The remaining white actions are all strictly below the center threshold.
    This sufficient condition is not asserted to be necessary. -/
namespace Phase5.Slope.Lower
open Connect4 (Player)
open Connect4.NarrowBoards C4W5
set_option maxHeartbeats 1800000
variable {a b d e u v m H : Nat} {R : B5} {i j : Fin 5}
open Grid (after)
open Relay
variable {q : Nat}

def Residual (H b : Nat) : Prop :=
  ∀ a u v d e, a≤1 → v+1<b → Valid H (P a b u v d e) →
    ∀ i, Legal H (P a b u v d e) i →
      ((i=1 ∧ 2*b+2+2*u=H ∧ 2≤d ∧ d<b ∧ e≤1) ∨
       (i=3 ∧ d=0 ∧ 2≤e ∧ e<b) ∨
       (i=4 ∧ 1≤d ∧ d<b ∧ e=1)) →
      Respond H (P a b u v d e) i

theorem reduce_low (hh : H%2=0) (hb : 5≤b) (hi : 2*b+2≤H)
    (ob : Residual H b) : Safe H (G b) := by
  apply three_left hh hb hi
  intro a u v d e dom hd f i g gate
  unfold Box at dom
  by_cases tiny : i=1 ∧ d≤1
  · obtain ⟨rfl,small⟩ := tiny
    exact ⟨3,second_short hh hb hi f (by omega) small (by omega)⟩
  exact ob _ _ _ _ _ dom.1 (by omega) f i g (by omega)

end Phase5.Slope.Lower
