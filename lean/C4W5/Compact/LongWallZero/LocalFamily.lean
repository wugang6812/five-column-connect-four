import C4W5.Compact.LongWallZero.LocalWait
namespace Phase5.Slope.LocalRise
open Connect4 (Player)
open Connect4.NarrowBoards C4W5
set_option maxHeartbeats 1800000
variable {a b d e u v m H : Nat} {R : B5} {i j : Fin 5}
open Grid (after)
open Relay


/-- A rise through rows 2d to 2d+3. The center need not reach the wall. -/
theorem take (hh : H%2=0) (hd : 3≤d) (bd : d<b) (hi : 2*b+2≤H)
    (cv : d≤v+1) (f : Valid H (P a b u v d e)) (g : Legal H (P a b u v d e) i)
    (gate : (i=1 ∧ 2*b+2+2*u=H ∧ e≤1) ∨ (i=4 ∧ e=1)) :
    Legal H (play (P a b u v d e) i .white) 3 ∧ Victory H (after (P a b u v d e) i 3) := by
  have l : Legal H (play (P a b u v d e) i .white) 3 := by
    simp [Legal,play_len,P];split <;> omega
  have z : ∀ c y, Exceptional (P a b u v d e) c y ∨ PotExc H (P a b u v d e) c y →
      Spot 2 c y := by intro c y t;have := special t;unfold Spot;omega
  have neq : 3≠i := by omega
  have r : Run H d (after (P a b u v d e) i 3) := by
    refine ⟨play_valid (play_valid f g) l,toMove_play_black (toMove_play_white (turn ..) i) 3,
      fun p => no_loss i (hasFour_play_other (by decide) p),?_,?_,?_,?_,keep ?_ ..,keep ?_ ..,
      Stake.advance z g ?_,keep ?_ ..,keep ?_ ..,?_,?_⟩
    · simp [size,P,show 0≠i by omega]
    · apply aim <;> simp [Aim,Held,P,pair_b];omega
    · intro y h o;apply keep;simp [Held,P,wall_b,o];omega
    · intro y h o;apply keep;simp [Held,P,mid_b,o];omega
    · simp [Held,P,right_b];omega
    · simp [Held,P,right_b];omega
    · rcases gate with ⟨rfl,_⟩|⟨rfl,rfl⟩ <;> simp [Spot,P];omega
    · simp [Held,P,wall_b];omega
    · simp [Held,P,mid_b];omega
    · unfold Held after;rw [play_eq,stone_append,play_ne _ _ _ _ neq];simp [P];split_ifs <;> first | rfl | omega
    · simp [Aim,size,P];split <;> omega
  refine ⟨l,?_⟩
  rcases gate with ⟨rfl,_,_⟩|⟨rfl,rfl⟩
  · refine wait hh hd (by omega) r ?_ ?_ ?_ ?_
    all_goals simp [size,P] <;> omega
  · refine finish hh hd (by omega) r ?_ ?_ ?_
    all_goals simp [Twinned,size,P] <;> omega

def Remaining (H b : Nat) : Prop :=
  ∀ a u v d e, a≤1 → v+1<b → Valid H (P a b u v d e) →
    ∀ i, Legal H (P a b u v d e) i →
      ((i=1 ∧ 2*b+2+2*u=H ∧ 3≤d ∧ d<b ∧ v+1<d ∧ e≤1) ∨
       (i=4 ∧ (d=1 ∨ (3≤d ∧ v+1<d)) ∧ d<b ∧ e=1)) →
      Respond H (P a b u v d e) i

theorem reduce (hh : H%2=0) (hb : 5≤b) (hi : 2*b+2≤H)
    (ob : Remaining H b) : Safe H (G b) := by
  apply Stake.reduce hh hb hi
  intro a u v d e ha hv f i g gate
  by_cases z : 3≤d ∧ d≤v+1
  · obtain ⟨l,s⟩ := take hh z.1 (by omega) hi z.2 f g (by omega)
    exact ⟨3,l,s.1⟩
  exact ob _ _ _ _ _ ha hv f i g (by omega)

end Phase5.Slope.LocalRise
