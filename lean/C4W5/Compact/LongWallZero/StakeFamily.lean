import C4W5.Compact.LongWallZero.StakeSafe
import C4W5.Compact.LongWallZero.BridgeFamily
namespace Phase5.Slope.Stake
open Connect4 (Player)
open Connect4.NarrowBoards C4W5
set_option maxHeartbeats 1800000
variable {a b d e u v m H : Nat} {R : B5} {i j : Fin 5}
open Grid (after)
open Relay


/-- White caps two, or plays on a pair in five. The same reply takes
    the sixth square of file four; there is no center-height condition. -/
theorem sixth (hh : H%2=0) (hb : 3≤b) (hi : 2*b+2≤H)
    (f : Valid H (P a b u v 2 e)) (g : Legal H (P a b u v 2 e) i)
    (gate : (i=1 ∧ 2*b+2+2*u=H) ∨ (i=4 ∧ e=1)) :
    Legal H (play (P a b u v 2 e) i .white) 3 ∧ Safe H (after (P a b u v 2 e) i 3) := by
  have l : Legal H (play (P a b u v 2 e) i .white) 3 := by
    simp [Legal,play_len,P];split <;> omega
  have z : ∀ c y, Exceptional (P a b u v 2 e) c y ∨ PotExc H (P a b u v 2 e) c y →
      Spot 2 c y := by intro c y t;have := special t;unfold Spot;omega
  have neq : 3≠i := by omega
  refine ⟨l,safe hh (by omega) (R:=after (P a b u v 2 e) i 3)
    ⟨play_valid (play_valid f g) l,toMove_play_black (toMove_play_white (turn ..) i) 3,
    fun p => no_loss i (hasFour_play_other (by decide) p),?_,.inl ?_,?_,?_,?_,?_,
    keep ?_ ..,keep ?_ ..,?_,advance z g ?_⟩ (.inl ⟨?_,?_⟩) ?_⟩
  · simp [size,P,show 0≠i by omega];omega
  · simp [size,P,show 2≠i by omega]
  · simp [size,P,show 2≠i by omega]
  · apply aim <;> simp [Aim,Held,P,pair_b];omega
  · intro y h o;apply keep;simp [Held,P,wall_b,o];omega
  · intro y o;apply aim <;> simp [Aim,Held,P,mid_b,o];omega
  · simp [Held,P,right_b]
  · simp [Held,P,right_b]
  · simp [Held,after,play_eq,play_ne _ _ _ _ neq,stone_append,P]
  · rcases gate with ⟨rfl,_⟩|⟨rfl,rfl⟩ <;> simp [Spot,P];omega
  · simp [size,P,show 0≠i by omega]
  · simp [size,P,show 2≠i by omega]
  · rcases gate with ⟨rfl,_⟩|⟨rfl,rfl⟩ <;> simp [Pair,size,P];omega

def Left (H b : Nat) : Prop :=
  ∀ a u v d e, a≤1 → v+1<b → Valid H (P a b u v d e) →
    ∀ i, Legal H (P a b u v d e) i →
      ((i=1 ∧ 2*b+2+2*u=H ∧ 3≤d ∧ d<b ∧ e≤1) ∨
       (i=4 ∧ (d=1 ∨ 3≤d) ∧ d<b ∧ e=1)) →
      Respond H (P a b u v d e) i

theorem reduce (hh : H%2=0) (hb : 5≤b) (hi : 2*b+2≤H)
    (ob : Left H b) : Safe H (G b) := by
  apply Bridge.reduce_two hh hb hi
  intro a u v d e ha hv f i g gate
  by_cases z : d=2
  · subst d;exact ⟨3,sixth hh (by omega) hi f g (by omega)⟩
  exact ob _ _ _ _ _ ha hv f i g (by omega)

end Phase5.Slope.Stake
