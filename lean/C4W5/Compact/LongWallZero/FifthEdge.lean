import C4W5.Compact.LongWallZero.CrownStart
import C4W5.Compact.LongWallZero.CrownSafe
import C4W5.Compact.LongWallZero.RelayFive

/-! One full face of the original box has a height-independent answer.
    The only comparison is the third file against row 2b. -/
namespace Phase5.Relay
open Connect4 (Player)
open Connect4.NarrowBoards C4W5
set_option maxHeartbeats 1250000
variable {b H : Nat} {R : B5} {i j : Fin 5}
open Grid (after)

variable {a u v : Nat}

theorem five_four (hh : H%2=0) (hb : 5≤b) (hi : 2*b+2≤H)
    (hv : b≤v+1) (f : Valid H (P a b u v 0 (b-1))) :
    Legal H (play (P a b u v 0 (b-1)) 4 .white) 3 ∧
    Safe H (after (P a b u v 0 (b-1)) 4 3) := by
  rw [five_four_eq]
  exact ⟨by simp [Legal,P,play_ofCols_4];omega, high_safe hh hb hi (begin_high hb hi hv f)⟩

def answer (b : Nat) (R : B5) : Fin 5 := if (R 2).length < 2*b then 2 else 3

theorem fifth_edge (hh : H%2=0) (hb : 5≤b) (hi : 2*b+2≤H)
    (f : Valid H (P a b u v 0 (b-1))) :
    let T := P a b u v 0 (b-1)
    Legal H T 4 ∧ Legal H (play T 4 .white) (answer b T) ∧
      Safe H (after T 4 (answer b T)) := by
  dsimp only [answer]
  refine ⟨by simp [Legal,P];omega,?_⟩
  split
  · rename_i h; simp [P] at h
    exact five_three hh (by omega) hi (by omega) f
  · rename_i h; simp [P] at h
    exact five_four hh hb hi (by omega) f

def OtherFive (H b : Nat) : Prop :=
  ∀ a u v d e, Box b a d e → Valid H (P a b u v d e) →
    ∀ i, Legal H (P a b u v d e) i →
      ((i=1 ∧ 2*b+2+2*u=H) ∨ (i=2 ∧ 4+2*v=H) ∨ (i=3 ∧ 2+2*d=H) ∨
       (i=3 ∧ d=0 ∧ 2≤e) ∨ (i=4 ∧ 1≤d ∧ e=1)) →
      Respond H (P a b u v d e) i

theorem five_left (hh : H%2=0) (hb : 5≤b) (hi : 2*b+2≤H)
    (ob : OtherFive H b) : Safe H (G b) := by
  apply Phase5.reduce_root hh (by omega) hi
  intro a u v d e dom f i l gate
  by_cases h : i=4 ∧ d=0 ∧ e+1=b
  · obtain ⟨rfl,rfl,eq⟩ := h
    rw [show e=b-1 by omega] at f ⊢
    exact ⟨_,(fifth_edge hh hb hi f).2⟩
  · exact ob a u v d e dom f i l (by unfold Boundary at gate; omega)

end Phase5.Relay
