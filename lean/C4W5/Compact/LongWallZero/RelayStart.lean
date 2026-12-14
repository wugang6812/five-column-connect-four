import C4W5.Compact.LongWallZero.RelayLow

/-! With one stone on file four the cap of file two and an early move
    on file four can be handled by the very same low-row invariant. -/
namespace Phase5.Relay
open Connect4 (Player)
open Connect4.NarrowBoards C4W5
set_option maxHeartbeats 1000000
variable {b H k : Nat} {R : B5}

open Grid (after)
variable {q : Nat}

lemma enter_low (hh : H%2=0) (hb : 3≤b) (hi : 2*b+2≤H)
    (even : q%2=0) (range : 4≤q ∧ q+2≤2*b)
    (f : Front H b R) (low : LowRow b q R) (one : (R 3).length=1)
    {i j : Fin 5} (g : Legal H R i)
    (move : (i=3 ∧ j=1) ∨ (i=1 ∧ j=3 ∧ (R 1).length+1=H)) :
    Legal H (play R i .white) j ∧ Safe H (after R i j) := by
  have h2 := f.wall
  have h3 := f.center
  have h5 := f.right
  have v := f.s.valid 1
  have lg : Legal H (play R i .white) j := by
    rcases move with ⟨rfl,rfl⟩|⟨rfl,rfl,_⟩ <;> simp [Legal,play_len] <;> omega
  have cases : i=j ∨ (i≠0 ∧ j≠0 ∧ ((R i).length+1=H ∨ (R i).length=1)) := by
    rcases move with ⟨rfl,rfl⟩|⟨rfl,rfl,cap⟩ <;> simp <;> omega
  have step := f.s.stepAt g lg cases (.inr (by omega)) low.third low.fifth low.cut
    (fun _ => .inl (by omega))
  refine ⟨lg,low_row hh hb hi even range step.1 (below hb f.t h3 (by omega) h5 i j)
    (low.next i j step.2) ?_ ?_ ?_ ?_ ?_⟩
  all_goals rcases move with ⟨rfl,rfl⟩|⟨rfl,rfl,_⟩ <;> simp [size,Aim] <;> omega

theorem start (hh : H%2=0) (hb : 3≤b) (hi : 2*b+2≤H)
    (even : q%2=0) (range : 4≤q ∧ q+2≤2*b)
    {R : B5} (f : Front H b R) (low : LowRow b q R) (one : (R 3).length=1) :
    Safe H R := by
  have first := f.s.first
  have h3 := f.center
  have sh : (R 2).length < 2*b ∨ (R 3).length+1 < 2*b := .inr (by omega)
  refine safe_white_reply f.s.turn ⟨3,by unfold Legal; omega⟩ ?_
  intro i g
  by_cases early : i=3
  · subst i; exact ⟨1,enter_low hh hb hi even range f low one g (.inl ⟨rfl,rfl⟩)⟩
  have len : (R i).length < H := g
  by_cases cap : (R i).length+1=H
  · by_cases wall : i=1
    · subst i; exact ⟨3,enter_low hh hb hi even range f low one g (.inr ⟨rfl,rfl,cap⟩)⟩
    · have side : i=3 ∨ i=4 := by rcases fin5_cases i with rfl|rfl|rfl|rfl|rfl <;> omega
      exact ⟨1,right_cap hh hb hi f sh g cap side⟩
  · have lg : Legal H (play R i .white) i := by unfold Legal; rw [play_len_self]; omega
    have step := f.s.stepAt g lg (.inl rfl) sh low.third low.fifth low.cut
      (fun eq => False.elim (early eq))
    refine ⟨i,lg,start hh hb hi even range (R:=after R i i)
      (next hh hb hi f sh g lg) (low.next i i step.2) ?_⟩
    simp [size,Ne.symm early,one]
termination_by remaining H R
decreasing_by exact less f.s.valid g lg

end Phase5.Relay
