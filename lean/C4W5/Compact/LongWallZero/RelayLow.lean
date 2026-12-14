import C4W5.Compact.LongWallZero.RelayFront

/-! A low horizontal target allows Black to change the parity of file four.
    Its first white stone on row three need not invalidate the barrier. -/
namespace Phase5.Relay
open Connect4 (Player)
open Connect4.NarrowBoards C4W5
set_option maxHeartbeats 1000000
variable {b H k : Nat} {R : B5}

open Grid (after)
variable {q : Nat}

structure LowRow (b q : Nat) (R : B5) : Prop where
  cut : Mark b q R
  third : q ≤ (R 2).length
  fifth : q ≤ (R 4).length
  secondB : Held R 1 (q-1)
  thirdB : Held R 2 (q-1)
  fifthB : Held R 4 (q-1)

lemma LowRow.next (t : LowRow b q R) (i j) (m : Mark b q (after R i j)) :
    LowRow b q (after R i j) :=
  ⟨m,le_trans t.third (grown ..),le_trans t.fifth (grown ..),
    keep t.secondB i j,keep t.thirdB i j,keep t.fifthB i j⟩

lemma reached (s : Core H b R) (t : LowRow b q R)
    (hit : Held R 3 (q-1)) : Safe H R := by
  have h := lt_of_lt_of_le (stone_bound _ _ _ hit) (s.valid 3)
  refine safeFor_of_blackFour s.now (.inr (.inl ⟨1,((q-1:Nat):Int),?_⟩))
  intro i
  fin_cases i <;> simp only [mul_zero,add_zero]
  · exact cell t.secondB h
  · exact cell t.thirdB h
  · exact cell hit h
  · exact cell t.fifthB h

lemma below (hb : 3≤b) (t : Goals b R) (h3 : (R 2).length%2=0)
    (h4 : (R 3).length < 2*b-2) (h5 : (R 4).length%2=1) (i j) :
    Goals b (after R i j) :=
  ⟨aim t.x i j (by omega),aim t.y i j (by omega),keep t.z i j,
    aim t.y' i j (by omega),fun small => by
      have := grown R i j 2
      exact aim (t.z' (by omega)) i j (by omega)⟩

theorem low_row (hh : H%2=0) (hb : 3≤b) (hi : 2*b+2≤H)
    (even : q%2=0) (range : 4≤q ∧ q+2≤2*b)
    {R : B5} (s : Core H b R) (t : Goals b R) (low : LowRow b q R)
    (h2 : (R 1).length%2=0) (h3 : (R 2).length%2=0)
    (h4 : (R 3).length%2=0) (h5 : (R 4).length%2=1)
    (target : Aim R 3 (q-1)) : Safe H R := by
  by_cases hit : q-1 < (R 3).length
  · exact reached s low (target hit)
  have space : (R 3).length + 2 ≤ q := by omega
  have first := s.first
  refine safe_white_reply s.turn ⟨3,by unfold Legal; omega⟩ ?_
  intro i g
  have len : (R i).length < H := g
  by_cases cap : (R i).length+1=H
  · have eq : i=4 := by rcases fin5_cases i with rfl|rfl|rfl|rfl|rfl <;> omega
    subst i
    have lg : Legal H (play R 4 .white) 3 := by simp [Legal,play_len]; omega
    have step := s.stepAt g lg (.inr ⟨by decide,by decide,.inl cap⟩) (.inr (by omega))
      low.third low.fifth low.cut (by simp)
    refine ⟨3,lg,diagonal hh hb hi (R:=after R 4 3) step.1
      (below hb t h3 (by omega) h5 4 3) ?_ ?_ ?_⟩
    · simp [size]; omega
    · simp [size]; omega
    · unfold Right; simp [size]; omega
  · have lg : Legal H (play R i .white) i := by unfold Legal; rw [play_len_self]; omega
    have step := s.stepAt g lg (.inl rfl) (.inr (by omega))
      low.third low.fifth low.cut (fun _ => .inl space)
    refine ⟨i,lg,low_row hh hb hi even range (R:=after R i i) step.1
      (below hb t h3 (by omega) h5 i i) (low.next i i step.2) ?_ ?_ ?_ ?_
      (aim target i i (by omega))⟩
    all_goals rw [size]; split <;> omega
termination_by remaining H R
decreasing_by exact less s.valid g lg

end Phase5.Relay
