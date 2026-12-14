import C4W5.Compact.LongWallZero.BridgeCross

/-! The fourth-file move has a uniform reply on file two. -/
namespace Phase5.Slope.Bridge
open Connect4 (Player)
open Connect4.NarrowBoards C4W5
set_option maxHeartbeats 1800000
variable {a b d e u v m H : Nat} {R : B5} {i j : Fin 5}
open Grid (after)
open Relay
variable {q t : Nat}


theorem fourth (hh : H%2=0) (hb : 5≤b) (hi : 2*b+2≤H)
    (f : Valid H (P a b u v 0 e)) (lo : 2≤e) (le : e<b) :
    Legal H (play (P a b u v 0 e) 3 .white) 1 ∧ Safe H (after (P a b u v 0 e) 3 1) := by
  have fits := Phase5.fits.mp f
  have g : Legal H (P a b u v 0 e) 3 := by simp [Legal,P];omega
  have l : Legal H (play (P a b u v 0 e) 3 .white) 1 := by simp [Legal,play_len,P];omega
  have initial : ∀ c y, Exceptional (P a b u v 0 e) c y ∨ PotExc H (P a b u v 0 e) c y →
      Bottom c y := by
    intro c y k;have := special k;unfold Bottom;omega
  refine ⟨l,hold_safe hh hb hi (R:=after (P a b u v 0 e) 3 1)
    ⟨play_valid (play_valid f g) l,toMove_play_black (toMove_play_white (turn ..) 3) 1,
      fun p => no_loss 3 (hasFour_play_other (by decide) p),?_,?_,?_,?_,?_,?_,?_,?_,
      ?_,?_,?_,?_,?_,?_,?_,advance initial g (by simp [Bottom,P])⟩ ?_⟩
  · simp [size,P]
  · simp [size,P];omega
  · simp [size,P]
  · simp [size,P]
  · simp [size,P]
  · simp [size,P]
  · simp [size,P]
  · simp [size,P];omega
  · intro y o;apply aim <;> simp [Aim,Held,P,pair_b,o];omega
  · intro y h o;apply keep;simp [Held,P,wall_b,h,o]
  · apply keep;simp [Held,P,wall_b]
  · intro y o;apply aim <;> simp [Aim,Held,P,mid_b,o];omega
  · simp [size,P];omega
  · intro y h o;simp [Aim,size,P];omega
  · intro y o;apply aim <;> simp [Aim,Held,P,pair_b,o];omega
  rintro rfl
  by_cases a : u=0
  · subst u;right;right;right
    simp [Held,after,play_eq,play_ne,stone_append,P]
  by_cases t : u=1
  · subst u;right;left;simp [Held,after,play_eq,play_ne,stone_append,P]
  right;right;left
  apply keep;simp [Held,P,wall_b];omega

def LastTwo (H b : Nat) : Prop :=
  ∀ a u v d e, a≤1 → v+1<b → Valid H (P a b u v d e) →
    ∀ i, Legal H (P a b u v d e) i →
      ((i=1 ∧ 2*b+2+2*u=H ∧ 2≤d ∧ d<b ∧ e≤1) ∨
       (i=4 ∧ 1≤d ∧ d<b ∧ e=1)) →
      Respond H (P a b u v d e) i

theorem reduce_two (hh : H%2=0) (hb : 5≤b) (hi : 2*b+2≤H)
    (ob : LastTwo H b) : Safe H (G b) := by
  apply Lower.reduce_low hh hb hi
  intro a u v d e ha hv f i g gate
  rcases gate with z|⟨rfl,rfl,l,h⟩|z
  · exact ob _ _ _ _ _ ha hv f i g (.inl z)
  · exact ⟨1,fourth hh hb hi f l h⟩
  · exact ob _ _ _ _ _ ha hv f i g (.inr z)

end Phase5.Slope.Bridge
