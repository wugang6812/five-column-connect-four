import C4W5.Compact.LongWallZero.RelayCore

/-! The second target is a horizontal four on row 2b+1. -/
namespace Phase5.Relay
open Connect4 (Player)
open Connect4.NarrowBoards C4W5
set_option maxHeartbeats 1000000
variable {b H k : Nat} {R : B5}

open Grid (after)

lemma cell {c : Fin 5} {r : Nat} (a : Held R c r) (lt : r<H) :
    cellAtInt H R c.val r = some .black := by
  rw [cellAtInt_fin _ _ _ (by omega) (by omega),Int.toNat_natCast]
  exact a

lemma row (s : Core H b R) (hi : 2*b+2≤H)
    (x : Held R 2 (2*b)) (y : Held R 3 (2*b)) (z : Held R 4 (2*b)) :
    Safe H R := by
  have h : 2*b<H := by omega
  refine safeFor_of_blackFour s.now (.inr (.inl ⟨1,((2*b:Nat):Int),?_⟩))
  intro i
  fin_cases i <;> simp only [mul_zero,add_zero]
  · exact cell s.wall h
  · exact cell x h
  · exact cell y h
  · exact cell z h

lemma diag (s : Core H b R) (hi : 2*b+2≤H) (hb : 3≤b)
    (x : Held R 2 (2*b-1)) (y : Held R 3 (2*b-2)) (z : Held R 4 (2*b-3)) :
    Safe H R := by
  refine safeFor_of_blackFour s.now (.inr (.inr (.inr ⟨1,((2*b:Nat):Int),?_⟩)))
  intro i
  fin_cases i
  · exact cell s.wall (by omega)
  · convert cell x (H:=H) (by omega) using 2 <;> norm_num; omega
  · convert cell y (H:=H) (by omega) using 2 <;> norm_num; omega
  · convert cell z (H:=H) (by omega) using 2 <;> norm_num; omega

theorem horizontal (hh : H%2=0) (hi : 2*b+2≤H) {R : B5} (s : Core H b R)
    (second : (R 1).length%2=0) (third : (R 2).length%2=1)
    (fourth : (R 3).length=H) (fifth : (R 4).length%2=0)
    (x : Aim R 2 (2*b)) (y : Held R 3 (2*b)) (z : Held R 4 (2*b)) :
    Safe H R := by
  by_cases hit : 2*b < (R 2).length
  · exact row s hi (x hit) y z
  have low : (R 2).length < 2*b := by omega
  have first := s.first
  refine safe_white_reply s.turn ⟨2,by unfold Legal; omega⟩ ?_
  intro i g
  have room : (R i).length+2≤H := by
    unfold Legal at g
    rcases fin5_cases i with rfl|rfl|rfl|rfl|rfl <;> omega
  have l : Legal H (play R i .white) i := by unfold Legal; rw [play_len_self]; omega
  refine ⟨i,l,horizontal hh hi (R:=after R i i) (s.step hh (.inl fourth) g l (.inl rfl) (.inl low)) ?_ ?_ ?_ ?_
    (aim x i i (by omega)) (keep y i i) (keep z i i)⟩
  all_goals rw [size]; split <;> first | omega | (subst i; omega)
termination_by remaining H R
decreasing_by exact less s.valid g l

end Phase5.Relay
