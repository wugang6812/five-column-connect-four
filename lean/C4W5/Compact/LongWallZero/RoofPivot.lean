import C4W5.Compact.LongWallZero.RoofTarget

/-! File five grows in pairs up to height 2b-2. If the center caps
    earlier, take file five. Otherwise intercept the next White move
    in file five by playing in the center. -/
namespace Phase5.Roof
open Connect4 (Player)
open Connect4.NarrowBoards C4W5
set_option maxHeartbeats 1250000
variable {b H : Nat} {R : B5} {i j : Fin 5}
open Grid (after)
open Relay

theorem await_fifth (hh : H%2=0) (hb : 3≤b) (hi : 2*b+2≤H)
    {R : B5} (s : Base H b R) (second : (R 1).length%2=0) (h4 : (R 3).length%2=0) (h3 : (R 2).length%2=1) (h5 : (R 4).length%2=0)
    (low : (R 4).length+2≤2*b) (x : Aim R 2 (2*b)) (z : Aim R 4 (2*b-3)) :
    Victory H R := by
  by_cases nb : HasFour H R .black
  · exact victory_end s.now nb
  have first := s.first
  have v := s.valid 2
  refine victory_reply s.valid s.turn ⟨4,by unfold Legal;omega⟩ ?_
  intro i g
  have len : (R i).length<H := g
  by_cases cap : (R i).length+1=H
  · have eq : i=2 := by rcases fin5_cases i with rfl|rfl|rfl|rfl|rfl <;> omega
    subst i
    have l : Legal H (play R 2 .white) 4 := by simp [Legal,play_len];omega
    have step := s.step hb nb g l (.inr ⟨by decide,by decide,.inl cap⟩)
    refine ⟨4,l,row_finish hh hb hi (R:=after R 2 4) step (by simp [Tie,size];omega) (aim x 2 4 (by omega)) ?_ (.inr ?_)⟩
    · simp [Aim,size]; omega
    · simp [size];omega
  by_cases hit : i=4 ∧ (R 4).length+2=2*b
  · obtain ⟨rfl,endAt⟩ := hit
    have l : Legal H (play R 4 .white) 2 := by simp [Legal,play_len];omega
    have step := s.step hb nb g l
      (.inr ⟨by decide,by decide,.inr ⟨rfl,endAt⟩⟩)
    refine ⟨2,l,?_⟩
    by_cases high : 2*b<(R 2).length
    · refine row_finish hh hb hi (R:=after R 4 2) step (by simp [Tie,size];omega) (aim x 4 2 (by omega)) ?_ (.inr ?_)
      · simp [Aim,size];omega
      · simp [size];omega
    · have center : Aim (after R 4 2) 2 (2*b-1) := by
        apply aimB
        unfold Aim
        rw [play_len];simp;omega
      refine diagonal_finish hh hb hi (R:=after R 4 2) step (by simp [Tie,size];omega) center (keep (z (by omega)) ..) ?_ ?_ ?_
      all_goals simp [Aim,size]; omega
  have l : Legal H (play R i .white) i := by rw [Legal,play_len_self];omega
  refine ⟨i,l,await_fifth hh hb hi (R:=after R i i) (s.step hb nb g l (.inl rfl)) ?_ ?_ ?_ ?_ ?_
    (aim x i i (by omega)) (aim z i i (by omega))⟩
  all_goals rw [size];split <;> omega
termination_by remaining H R
decreasing_by exact less s.valid g l

end Phase5.Roof
