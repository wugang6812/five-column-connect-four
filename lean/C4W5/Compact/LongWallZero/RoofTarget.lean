import C4W5.Compact.LongWallZero.Victory
import C4W5.Compact.LongWallZero.RoofStep
namespace Phase5.Roof
open Connect4 (Player)
open Connect4.NarrowBoards C4W5
set_option maxHeartbeats 1250000
variable {b H : Nat} {R : B5} {i j : Fin 5}
open Grid (after)
open Relay

lemma win_row (s : Base H b R) (hi : 2*b+2≤H)
    (x : Held R 2 (2*b)) (z : Held R 4 (2*b)) : HasFour H R .black := by
  have h : 2*b<H := by omega
  refine .inr (.inl ⟨1,((2*b:Nat):Int),?_⟩)
  intro k
  fin_cases k <;> simp only [mul_zero,add_zero]
  · exact cell s.wall h
  · exact cell x h
  · exact cell s.row h
  · exact cell z h

lemma win_diag (s : Base H b R) (hi : 2*b+2≤H) (hb : 3≤b)
    (x : Held R 2 (2*b-1)) (z : Held R 4 (2*b-3)) : HasFour H R .black := by
  refine .inr (.inr (.inr ⟨1,((2*b:Nat):Int),?_⟩))
  intro k
  fin_cases k
  · exact cell s.wall (by omega)
  · convert cell x (H:=H) (by omega) using 2 <;> norm_num; omega
  · convert cell s.diag (H:=H) (by omega) using 2 <;> norm_num; omega
  · convert cell z (H:=H) (by omega) using 2 <;> norm_num; omega

def LeftOrRight (R : B5) (b : Nat) : Prop :=
  ((R 2).length%2=1 ∧ (R 4).length%2=0 ∧ 2*b<(R 4).length) ∨
  ((R 2).length%2=0 ∧ (R 4).length%2=1 ∧ 2*b<(R 2).length)

def Tie (R : B5) := (R 1).length%2=(R 3).length%2

lemma paired (hh : H%2=0) (hb : 3≤b) (s : Base H b R) (tie : Tie R)
    (nb : ¬HasFour H R .black) (g : Legal H R i)
    (cap : (R i).length+1=H → i=1 ∨ i=3) :
    ∃ j, Legal H (play R i .white) j ∧ Base H b (after R i j) ∧
      Tie (after R i j) ∧ (after R i j 2).length%2=(R 2).length%2 ∧
      (after R i j 4).length%2=(R 4).length%2 := by
  unfold Tie at *
  have v := s.valid 1
  have u := s.valid 3
  by_cases top : (R i).length+1=H
  · rcases cap top with rfl|rfl
    · have l : Legal H (play R 1 .white) 3 := by simp [Legal,play_len];omega
      refine ⟨3,l,s.step hb nb g l (.inr ⟨by decide,by decide,.inl top⟩),?_,?_,?_⟩
      all_goals simp [size] <;> omega
    · have l : Legal H (play R 3 .white) 1 := by simp [Legal,play_len];omega
      refine ⟨1,l,s.step hb nb g l (.inr ⟨by decide,by decide,.inl top⟩),?_,?_,?_⟩
      all_goals simp [size] <;> omega
  have len : (R i).length < H := g
  have l : Legal H (play R i .white) i := by rw [Legal,play_len_self];omega
  refine ⟨i,l,s.step hb nb g l (.inl rfl),?_,?_,?_⟩
  all_goals simp [size];split_ifs <;> omega

theorem row_finish (hh : H%2=0) (hb : 3≤b) (hi : 2*b+2≤H)
    {R : B5} (s : Base H b R) (tie : Tie R) (x : Aim R 2 (2*b)) (z : Aim R 4 (2*b))
    (o : LeftOrRight R b) : Victory H R := by
  by_cases nb : HasFour H R .black
  · exact victory_end s.now nb
  have f := s.first
  have miss : (R 2).length≤2*b ∨ (R 4).length≤2*b := by
    by_contra! both
    exact nb (win_row s hi (x both.1) (z both.2))
  unfold LeftOrRight at o
  have openCol : ∃ c, Legal H R c := by
    rcases miss with m|m
    · exact ⟨2,by unfold Legal;omega⟩
    · exact ⟨4,by unfold Legal;omega⟩
  apply victory_reply s.valid s.turn openCol
  intro i g
  obtain ⟨j,l,step,tie',e3,e5⟩ := paired hh hb s tie nb g (by
    intro cap
    rcases fin5_cases i with rfl|rfl|rfl|rfl|rfl <;> omega)
  refine ⟨j,l,row_finish hh hb hi (R:=after R i j) step tie'
    (aim x i j (by omega)) (aim z i j (by omega)) ?_⟩
  have z3 := grown R i j 2
  have z5 := grown R i j 4
  unfold LeftOrRight
  omega
termination_by remaining H R
decreasing_by exact less s.valid g l

theorem diagonal_finish (hh : H%2=0) (hb : 3≤b) (hi : 2*b+2≤H)
    {R : B5} (s : Base H b R) (tie : Tie R) (x : Aim R 2 (2*b-1)) (z : Held R 4 (2*b-3))
    (up : Aim R 4 (2*b)) (h3 : (R 2).length%2=0) (h5 : (R 4).length%2=1) :
    Victory H R := by
  by_cases nb : HasFour H R .black
  · exact victory_end s.now nb
  have h : (R 2).length+2 ≤ 2*b := by
    by_cases hit : 2*b-1 < (R 2).length
    · exact False.elim (nb (win_diag s hi hb (x hit) z))
    · omega
  have f := s.first
  refine victory_reply s.valid s.turn ⟨2,by unfold Legal;omega⟩ ?_
  intro i g
  have len : (R i).length<H := g
  by_cases cap5 : i=4 ∧ (R i).length+1=H
  · obtain ⟨rfl,cap⟩ := cap5
    have l : Legal H (play R 4 .white) 2 := by simp [Legal,play_len];omega
    have step := s.step hb nb g l (.inr ⟨by decide,by decide,.inl cap⟩)
    refine ⟨2,l,row_finish hh hb hi (R:=after R 4 2) step (by simpa [Tie,size] using tie) ?_ (aim up 4 2 (by omega)) (.inl ?_)⟩
    · simp [Aim,size]; omega
    · simp [size];omega
  · obtain ⟨j,l,step,tie',e3,e5⟩ := paired hh hb s tie nb g (by
      intro cap
      rcases fin5_cases i with rfl|rfl|rfl|rfl|rfl <;> omega)
    exact ⟨j,l,diagonal_finish hh hb hi (R:=after R i j) step tie'
      (aim x i j (by omega)) (keep z ..) (aim up i j (by omega)) (by omega) (by omega)⟩
termination_by remaining H R
decreasing_by exact less s.valid g l

end Phase5.Roof
