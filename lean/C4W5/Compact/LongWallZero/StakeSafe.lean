import C4W5.Compact.LongWallZero.StakeClaim
namespace Phase5.Slope.Stake
open Connect4 (Player)
open Connect4.NarrowBoards C4W5
set_option maxHeartbeats 1800000
variable {a b d e u v m H : Nat} {R : B5} {i j : Fin 5}
open Grid (after)
open Relay


def Mode (H : Nat) (R : B5) :=
  ((R 0).length%2=0 ∧ (R 2).length%2=1) ∨
  ((R 0).length=1 ∧ (R 2).length=H)

def Pair (R : B5) :=
  (R 1).length%2=(R 4).length%2 ∧ (R 3).length%2=0

theorem safe (hh : H%2=0) (hi : 6≤H) {R : B5}
    (s : Guard H R) (m : Mode H R) (p : Pair R) : Safe H R := by
  by_cases nb : HasFour H R .black
  · exact safeFor_of_blackFour s.now nb
  unfold Mode at m
  unfold Pair at p
  have v := s.valid 2
  by_cases left : 4≤(R 0).length
  · exact s.claim hh hi nb left (by omega)
  have free : (R 0).length≤2 := by omega
  refine safe_white_reply s.turn ⟨0,by unfold Legal;omega⟩ ?_
  intro i g
  have len : (R i).length<H := g
  have nw := s.white nb g
  have avoid : i=2 → (R 2).length%2=1 := by rintro rfl;omega
  by_cases take : i=0 ∧ (R 0).length=1
  · obtain ⟨rfl,k⟩ := take
    exact s.win hi (by omega) nw (by simp [play_len,k])
  by_cases cap : i=2 ∧ (R 2).length+1=H
  · obtain ⟨rfl,k⟩ := cap
    by_cases start : (R 0).length=2
    · exact s.win hi (by omega) nw (by simp [play_len,start])
    have l : Legal H (play R 2 .white) 0 := by simp [Legal,play_len];omega
    refine ⟨0,l,safe hh hi (R:=after R 2 0)
      (s.step g l nw (.inr k) ?_ (.inr ?_) avoid) (.inr ⟨?_,?_⟩) ?_⟩
    all_goals simp [Pair,size];try omega
    exact List.length_eq_zero_iff.mp (by omega)
  obtain ⟨j,l,z⟩ : ∃ j, Legal H (play R i .white) j ∧
      (i=j ∨ ((R i).length+1=H ∧ ((i=1 ∧ j=4) ∨ (i=4 ∧ j=1)))) := by
    by_cases c : (R i).length+1=H
    · have e : i=1 ∨ i=4 := by rcases fin5_cases i with rfl|rfl|rfl|rfl|rfl <;> omega
      rcases e with rfl|rfl
      · have := s.valid 4
        exact ⟨4,by simp [Legal,play_len];omega,by omega⟩
      · have := s.valid 1
        exact ⟨1,by simp [Legal,play_len];omega,by omega⟩
    exact ⟨i,by rw [Legal,play_len_self];omega,.inl rfl⟩
  have act : i=j ∨ (R i).length+1=H := by omega
  have next : Mode H (after R i j) := by
    unfold Mode
    simp only [size];split_ifs <;> omega
  have pair : Pair (after R i j) := by
    unfold Pair
    simp only [size];split_ifs <;> omega
  unfold Mode at next
  exact ⟨j,l,safe hh hi (R:=after R i j)
    (s.step g l nw act (by omega) (by omega) avoid) next pair⟩
termination_by remaining H R
decreasing_by all_goals exact less s.valid g l

end Phase5.Slope.Stake
