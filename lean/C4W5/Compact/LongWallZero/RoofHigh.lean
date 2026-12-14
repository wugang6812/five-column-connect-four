import C4W5.Compact.LongWallZero.RoofFour
import C4W5.Compact.LongWallZero.RoofSide

/-! A tall fourth file supplies two fixed targets. -/
namespace Phase5.Roof
open Connect4 (Player)
open Connect4.NarrowBoards C4W5
set_option maxHeartbeats 1250000
variable {b H : Nat} {R : B5} {i j : Fin 5}
open Grid (after)
open Relay

variable {a u v d e : Nat}

theorem cap_three (hb : 3≤b) (hi : 2*b+2≤H) (cap : 4+2*v=H)
    (hd : b≤d) (bound : e<b) (f : Valid H (P a b u v d e)) :
    Legal H (play (P a b u v d e) 2 .white) 1 ∧ Victory H (after (P a b u v d e) 2 1) := by
  have bd := fits.mp f
  have l : Legal H (play (P a b u v d e) 2 .white) 1 := by simp [Legal,P,play_ofCols_2];omega
  refine ⟨l,await_side (by omega) hb hi (setup hb hi hd f (.inr (.inr (.inl ⟨rfl,rfl⟩)))
    (.inl (by simp [P];omega)) l) ?_ ?_ ?_ ?_ ?_ ?_⟩
  · simp [size,P];omega
  · simp [size,P]
  · simp [size,P];omega
  · simp [size,P]
  · simp [size,P];omega
  · apply keep
    simp [Held,P,mid_b];omega

theorem cross_fifth (hh : H%2=0) (hb : 3≤b) (hi : 2*b+2≤H) (hd : b≤d)
    (eq : e+1=b) (f : Valid H (P a b u v d e)) :
    Legal H (play (P a b u v d e) 4 .white) 2 ∧ Victory H (after (P a b u v d e) 4 2) := by
  have bd := fits.mp f
  let T := P a b u v d e
  have l : Legal H (play T 4 .white) 2 := by simp [Legal,T,P,play_ofCols_4];omega
  have t := setup hb hi hd f (.inr (.inr (.inr ⟨rfl,rfl⟩)))
    (.inr ⟨rfl,by simp [P];omega⟩) l
  have tie : Tie (after T 4 2) := by simp [Tie,size,T,P]
  have up : Aim (after T 4 2) 4 (2*b) := by simp [Aim,size,T,P];omega
  refine ⟨l,?_⟩
  by_cases high : 2*b < 3+2*v
  · have center : Held T 2 (2*b) := by simp [Held,T,P,mid_b];omega
    refine row_finish hh hb hi t tie (fun _ => keep center ..) up (.inr ?_)
    simp [size,P];omega
  · have center : Aim (after T 4 2) 2 (2*b-1) := by
      apply aimB
      simp [Aim,play_len,P,T];omega
    have fifth : Held T 4 (2*b-3) := by simp [Held,T,P,pair_b];omega
    refine diagonal_finish hh hb hi t tie center (keep fifth ..) up ?_ ?_
    all_goals simp [size,P] <;> omega

end Phase5.Roof
