import C4W5.Compact.LongWallZero.SlopeCross
namespace Phase5.Slope
open Connect4 (Player)
open Connect4.NarrowBoards C4W5
set_option maxHeartbeats 1800000
variable {a b d e u v m H : Nat} {R : B5} {i j : Fin 5}
open Grid (after)
open Relay

theorem row_five (hh : H%2=0) (hb : 5≤b) (hi : 2*b+2≤H)
    {R : B5} (s : Base H b m R) (z : Seal R) (lock : Pins m R)
    (mid : Twinned R) (h4 : (R 3).length%2=0) (h5 : (R 4).length%2=1)
    (x : Held R 3 (2*b)) (y : Aim R 4 (2*b)) : Victory H R := by
  by_cases nb : HasFour H R .black
  · exact victory_end s.now nb
  have f := s.first
  have low : (R 4).length<2*b := by
    by_cases hit : 2*b<(R 4).length
    · exact False.elim (nb (line s hi x (y hit)))
    omega
  refine victory_reply s.valid s.turn ⟨4,by unfold Legal;omega⟩ ?_
  intro i g
  by_cases p : Mid i
  · obtain ⟨j,l,a,t,_,r4,r5⟩ := settle hh hb s mid nb g (lock.guard z i) p
    exact ⟨j,l,row_five hh hb hi (R:=after R i j) a (z.next ..) (lock.next ..) t
      (by omega) (by omega) (keep x ..) (aim y i j (by omega))⟩
  have l : Legal H (play R i .white) i := by
    unfold Mid at p
    unfold Legal at *
    rw [play_len_self]
    rcases fin5_cases i with rfl|rfl|rfl|rfl|rfl <;> omega
  refine ⟨i,l,row_five hh hb hi (R:=after R i i) (s.step (by omega) nb g l (lock.guard z i)
    (.inl ⟨rfl,rfl⟩)) (z.next ..) (lock.next ..) (twin_next mid (.inl rfl)) ?_ ?_
    (keep x ..) (aim y i i (by omega))⟩
  all_goals rw [size];split <;> omega
termination_by remaining H R
decreasing_by all_goals exact less s.valid g l

theorem odd_four (hh : H%2=0) (hb : 5≤b) (hi : 2*b+2≤H)
    {R : B5} (s : Base H b 0 R) (z : Seal R) (lock : Pins m R)
    (mid : Twinned R) (h4 : (R 3).length%2=1)
    (h5 : (R 4).length+2=2*m) (bound : m≤b) (x : Aim R 3 (2*b)) : Victory H R := by
  by_cases nb : HasFour H R .black
  · exact victory_end s.now nb
  have f := s.first
  have v := s.valid 3
  refine victory_reply s.valid s.turn ⟨4,by unfold Legal;omega⟩ ?_
  intro i g
  have len : (R i).length < H := g
  by_cases p : Mid i
  · obtain ⟨j,l,a,t,_,r4,r5⟩ := settle hh hb s mid nb g (pins0.guard z i) p
    exact ⟨j,l,odd_four hh hb hi (R:=after R i j) a (z.next ..) (lock.next ..) t
      (by omega) (by omega) bound (aim x i j (by omega))⟩
  by_cases cap : (R i).length+1=H
  · have eq : i=3 := by unfold Mid at p; rcases fin5_cases i with rfl|rfl|rfl|rfl|rfl <;> omega
    subst i
    have l : Legal H (play R 3 .white) 4 := by simp [Legal,play_len];omega
    refine ⟨4,l,row_five hh hb hi (R:=after R 3 4)
      (s.step (by omega) nb g l (pins0.guard z 3) (.inr ⟨by decide,by decide,.inl ⟨rfl,cap⟩⟩))
      (z.next ..) pins0 (wing mid (.inl ⟨rfl,rfl⟩)) ?_ ?_ (keep (x (by omega)) ..) ?_⟩
    all_goals simp [Aim,size];omega
  by_cases edge : i=4
  · subst i
    have l : Legal H (play R 4 .white) 3 := by simp [Legal,play_len];omega
    have a := s.step (by omega) nb g l (pins0.guard z 4)
      (.inr ⟨by decide,by decide,.inr ⟨rfl,rfl,h5,bound⟩⟩)
    have next : Twinned (after R 4 3) := wing mid (.inr ⟨rfl,rfl⟩)
    by_cases tall : 2*b<(R 3).length
    · refine ⟨3,l,row_five hh hb hi (R:=after R 4 3) a (z.next ..) (lock.next ..) next ?_ ?_
        (keep (x tall) ..) ?_⟩
      all_goals simp [Aim,size];omega
    refine ⟨3,l,ascend hh (by omega) hi (R:=after R 4 3) a (z.next ..) (lock.next ..)
      next ?_ ?_ ?_ ?_⟩
    · simp [size];omega
    · simp [size];omega
    · apply aimB
      simp [Aim,play_len];omega
    · simp [Aim,size];omega
  have l : Legal H (play R i .white) i := by rw [Legal,play_len_self];omega
  refine ⟨i,l,odd_four hh hb hi (R:=after R i i)
    (s.step (by omega) nb g l (pins0.guard z i) (.inl ⟨rfl,rfl⟩)) (z.next ..) (lock.next ..)
    (twin_next mid (.inl rfl)) ?_ ?_ bound (aim x i i (by omega))⟩
  · rw [size];split <;> omega
  · rw [size,ite_eq_right (Ne.symm edge)];omega
termination_by remaining H R
decreasing_by all_goals exact less s.valid g l

end Phase5.Slope
