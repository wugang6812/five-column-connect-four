import C4W5.Base.Steps

/-! A forced win by pairing from the bottom of each remaining file.
    The responder may be either player. There are no restrictions on width
    or height. The distinguished file q has a winning reply. -/
namespace Phase5.Pair
open Connect4 (Player opponent)
open Connect4.NarrowBoards C4W5
variable {w H k : Nat} {R : Board w} {p : Player}

def both (p : Player) (R : Board w) (i : Fin w) :=
  play (play R i (opponent p)) i p

lemma done (yes : HasFour H R p) (no : ¬HasFour H R (opponent p)) : WinFor H p k R := by
  cases k with
  | zero => exact ⟨yes,no⟩
  | succ _ => exact ⟨no,.inl yes⟩

lemma take (tm : toMove R=p) (i : Fin w) (g : Legal H R i)
    (s : WinFor H p k (play R i p)) : WinFor H p (k+1) R := by
  refine ⟨?_,.inr ⟨?_,?_⟩⟩
  · intro bad
    have t := hasFour_play_mono bad i p
    cases k with
    | zero => exact s.2 t
    | succ _ => exact s.1 t
  · intro full; have := full i; unfold Legal at g; omega
  · rw [tm,ite_eq_left rfl]; exact ⟨i,g,s⟩

lemma all_moves (tm : toMove R=opponent p) (no : ¬HasFour H R (opponent p))
    (openFile : ∃ i, Legal H R i)
    (s : ∀ i, Legal H R i → WinFor H p k (play R i (opponent p))) :
    WinFor H p (k+1) R := by
  refine ⟨no,.inr ⟨?_,?_⟩⟩
  · obtain ⟨i,g⟩ := openFile
    intro full; have := full i; unfold Legal at g; omega
  · have ne : opponent p ≠ p := Ne.symm (player_ne_opponent p)
    rw [tm,ite_eq_right ne]; exact s

lemma one_more {i : Fin w} {c : Player} (g : Legal H R i)
    (even : (H-(R i).length)%2=0) : Legal H (play R i c) i := by
  unfold Legal at *
  rw [play_eq,List.length_append]
  simp; omega

/-- I only has to persist after a complete pair outside q. The budget
    counts every cell outside q, plus the two moves needed in q. -/
theorem force {k : Nat} {R : Board w} {I : Board w → Prop} {q : Fin w}
    (clear : ∀ B, I B → ¬HasFour H B (opponent p))
    (live : ∀ B, I B → Legal H B q)
    (close : ∀ B, I B → ∀ i, Legal H B i →
      ¬HasFour H (both p B i) (opponent p) ∧
      (i=q → HasFour H (both p B i) p) ∧ (i≠q → I (both p B i)))
    (f : Valid H R) (tm : toMove R=opponent p)
    (ev : ∀ i, (H-(R i).length)%2=0) (inv : I R)
    (budget : remaining H R + 2 ≤ k + (H-(R q).length)) :
    WinFor H p k R := by
  have lg := live R inv
  have room : H-(R q).length ≤ remaining H R := by
    let T : Board w := Function.update R q (R q ++ List.replicate (H-(R q).length) p)
    have sum : totalStones T = totalStones R + (H-(R q).length) := by
      have lens (i : Fin w) : (T i).length = (R i).length +
          (if i=q then H-(R q).length else 0) := by
        by_cases h : i=q
        · subst i; simp [T]
        · simp [T,h]
      unfold totalStones
      rw [Finset.sum_congr rfl (fun i _ => lens i),Finset.sum_add_distrib]; simp
    have valid : Valid H T := by
      intro i
      by_cases h : i=q
      · subst i; have := f q; simp [T]; omega
      · simpa [T,h] using f i
    have := valid_totalStones valid
    unfold remaining; omega
  match k with
  | 0 | 1 => omega
  | k+2 =>
    apply all_moves tm (clear _ inv) ⟨q,lg⟩
    intro i h
    have g := one_more (c:=opponent p) h (ev i)
    apply take (by rw [toMove_play,tm,Connect4.opponent_involutive]) i g
    obtain ⟨safe,win,next⟩ := close _ inv i h
    by_cases eq : i=q
    · exact done (win eq) safe
    have f1 := play_valid (p:=opponent p) f h
    have f2 : Valid H (both p R i) := play_valid f1 g
    refine force (k:=k) clear live close f2 ?_ ?_ (next eq) ?_
    · rw [toMove_play,toMove_play,Connect4.opponent_involutive,tm]
    · intro j
      by_cases same : j=i
      · subst j; have ei := ev i
        simp only [play_eq,List.length_append,List.length_cons,List.length_nil]
        omega
      · rw [play_ne _ _ _ _ same,play_ne _ _ _ _ same]; exact ev j
    · have a := remaining_play_lt (p:=opponent p) f h
      have b := remaining_play_lt (p:=p) f1 g
      rw [play_ne _ _ _ _ (Ne.symm eq),play_ne _ _ _ _ (Ne.symm eq)]
      omega
termination_by k

end Phase5.Pair
