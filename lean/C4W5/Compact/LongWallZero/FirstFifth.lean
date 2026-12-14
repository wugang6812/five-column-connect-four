import C4W5.Compact.LongWallZero.FirstDiagonal
namespace Phase5.Slope.FirstRise
open Connect4 (Player)
open Connect4.NarrowBoards C4W5
set_option maxHeartbeats 1800000
variable {a b d e u v m H : Nat} {R : B5} {i j : Fin 5}
open Grid (after)
open Relay


/-- A first move on the fifth file, including d=1. -/
theorem take (hh : H%2=0) (hd : 1≤d) (bd : d<b) (hi : 2*b+2≤H)
    (cv : d≤v+1) (f : Valid H (P a b u v d 0)) :
    Legal H (play (P a b u v d 0) 4 .white) 3 ∧ Victory H (after (P a b u v d 0) 4 3) := by
  have g : Legal H (P a b u v d 0) 4 := by simp [Legal,P];omega
  have l : Legal H (play (P a b u v d 0) 4 .white) 3 := by simp [Legal,play_len,P];omega
  have z : ∀ c y, Exceptional (P a b u v d 0) c y ∨ PotExc H (P a b u v d 0) c y →
      Spot 1 c y := by intro c y t;have := special t;unfold Spot;omega
  have r : Run H d (after (P a b u v d 0) 4 3) := by
    refine ⟨play_valid (play_valid f g) l,toMove_play_black (toMove_play_white (turn ..) 4) 3,
      fun p => no_loss 4 (hasFour_play_other (by decide) p),?_,?_,keep ?_ ..,?_,keep ?_ ..,
      advance z g (by simp [Spot,P]),keep ?_ ..,keep ?_ ..,?_,?_⟩
    · simp [size,P]
    · apply aim <;> simp [Aim,Held,P,pair_b];omega
    · simp [Held,P,wall_b];omega
    · intro y h o;apply keep;simp [Held,P,mid_b,o];omega
    · simp [Held,P,right_b];omega
    · simp [Held,P,wall_b];omega
    · simp [Held,P,mid_b];omega
    · unfold Held after;rw [play_eq,stone_append,play_ne _ _ _ _ (by decide : (3:Fin 5)≠4)]
      simp [P];split_ifs <;> first | rfl | omega
    · simp [Aim,size,P]
  refine ⟨l,finish hh hd (by omega) r ?_ ?_ ?_⟩
  all_goals simp [Twinned,size,P] <;> omega

end Phase5.Slope.FirstRise
