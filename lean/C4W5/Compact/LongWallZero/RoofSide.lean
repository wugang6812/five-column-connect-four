import C4W5.Compact.LongWallZero.RoofTarget

/-! Here the third file is already full and file four is the lone
    odd file. Only the upper horizontal is needed. -/
namespace Phase5.Roof
open Connect4 (Player)
open Connect4.NarrowBoards C4W5
set_option maxHeartbeats 1250000
variable {b H : Nat} {R : B5} {i j : Fin 5}
open Grid (after)
open Relay

theorem await_side (hh : H%2=0) (hb : 3≤b) (hi : 2*b+2≤H)
    {R : B5} (s : Base H b R) (second : (R 1).length%2=0) (h4 : (R 3).length%2=1) (h3 : (R 2).length=H)
    (h5 : (R 4).length%2=0) (low : (R 4).length+2≤2*b) (x : Held R 2 (2*b)) :
    Victory H R := by
  by_cases nb : HasFour H R .black
  · exact victory_end s.now nb
  have first := s.first
  have v := s.valid 3
  refine victory_reply s.valid s.turn ⟨4,by unfold Legal;omega⟩ ?_
  intro i g
  have len : (R i).length<H := g
  by_cases cap : (R i).length+1=H
  · have eq : i=3 := by rcases fin5_cases i with rfl|rfl|rfl|rfl|rfl <;> omega
    subst i
    have l : Legal H (play R 3 .white) 4 := by simp [Legal,play_len];omega
    have step := s.step hb nb g l (.inr ⟨by decide,by decide,.inl cap⟩)
    refine ⟨4,l,row_finish hh hb hi (R:=after R 3 4) step (by simp [Tie,size];omega)
      (fun _ => keep x ..) ?_ (.inr ?_)⟩
    · simp [Aim,size];omega
    · simp [size];omega
  by_cases hit : i=4 ∧ (R 4).length+2=2*b
  · obtain ⟨rfl,endAt⟩ := hit
    have l : Legal H (play R 4 .white) 3 := by simp [Legal,play_len];omega
    have step := s.step hb nb g l
      (.inr ⟨by decide,by decide,.inr ⟨rfl,endAt⟩⟩)
    refine ⟨3,l,row_finish hh hb hi (R:=after R 4 3) step (by simp [Tie,size];omega)
      (fun _ => keep x ..) ?_ (.inr ?_)⟩
    · simp [Aim,size];omega
    · simp [size];omega
  have l : Legal H (play R i .white) i := by rw [Legal,play_len_self];omega
  refine ⟨i,l,await_side hh hb hi (R:=after R i i) (s.step hb nb g l (.inl rfl)) ?_ ?_ ?_ ?_ ?_
    (keep x ..)⟩
  all_goals rw [size];split <;> first | omega | (subst i;omega)
termination_by remaining H R
decreasing_by exact less s.valid g l

end Phase5.Roof
