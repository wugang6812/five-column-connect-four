import C4W5.Compact.LongWallZero.LocalRise
namespace Phase5.Slope.LocalRise
open Connect4 (Player)
open Connect4.NarrowBoards C4W5
set_option maxHeartbeats 1800000
variable {a b d e u v m H : Nat} {R : B5} {i j : Fin 5}
open Grid (after)
open Relay


theorem wait (hh : H%2=0) (hd : 3≤d) (hi : 2*d+4≤H) {R : B5} (s : Run H d R)
    (w : (R 1).length%2=0) (c : (R 2).length%2=1)
    (x : (R 3).length%2=0) (y : (R 4).length=0 ∨ (R 4).length=2) : Victory H R := by
  by_cases nb : HasFour H R .black
  · exact victory_end s.now nb
  have f := s.first
  have v := s.valid 2
  refine victory_reply s.valid s.turn ⟨4,by unfold Legal;omega⟩ ?_
  intro i g
  have len : (R i).length<H := g
  by_cases cap : (R i).length+1=H
  · have e : i=2 := by rcases fin5_cases i with rfl|rfl|rfl|rfl|rfl <;> omega
    subst i
    have l : Legal H (play R 2 .white) 4 := by simp [Legal,play_len];omega
    refine ⟨4,l,finish hh hd hi (R:=after R 2 4)
      (s.step nb g l (.inr ⟨by decide,by decide,.inl cap⟩) (by omega)) ?_ ?_ ?_⟩
    all_goals simp [Twinned,size];omega
  by_cases switch : i=4 ∧ (R 4).length=2
  · obtain ⟨rfl,r⟩ := switch
    have l : Legal H (play R 4 .white) 2 := by simp [Legal,play_len];omega
    refine ⟨2,l,finish hh hd hi (R:=after R 4 2)
      (s.step nb g l (.inr ⟨by decide,by decide,.inr ⟨rfl,r⟩⟩) (by omega)) ?_ ?_ ?_⟩
    all_goals simp [Twinned,size];omega
  have l : Legal H (play R i .white) i := by rw [Legal,play_len_self];omega
  refine ⟨i,l,wait hh hd hi (R:=after R i i) (s.step nb g l (.inl rfl) (by omega)) ?_ ?_ ?_ ?_⟩
  all_goals rw [size];split <;> omega
termination_by remaining H R
decreasing_by all_goals exact less s.valid g l

end Phase5.Slope.LocalRise
