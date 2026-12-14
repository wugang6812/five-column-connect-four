import C4W5.Compact.LongWallZero.CoverClaim
import C4W5.Compact.LongWallZero.CoverMoves

/-! At the second cover of file one, a sharp uniform constraint. -/
namespace Phase5
open Connect4 (Player)
open Connect4.NarrowBoards C4W5
set_option maxHeartbeats 750000
variable {a b u v d e H : Nat}

lemma again (b u v d e : Nat) : reply b u v d e 0 = P 2 b u v d e := by
  rw [reply,ask,P,play_ofCols_0,play_ofCols_0]
  rfl

theorem only (hh : H%2=0) (hb : 2≤b) (valid : Valid H (P 1 b u v d e))
    (small : d+2≤b ∨ e+2≤b) (j : Fin 5) :
    (Legal H (ask b u v d e) j ∧ Safe H (reply b u v d e j)) ↔ j=0 := by
  have bounds := fits.mp valid
  have hi : 4≤H := by omega
  constructor
  · rintro ⟨_,s⟩
    by_contra ne
    have short : (reply b u v d e j 0).length = 3 := by
      rw [reply,play_ne _ _ _ _ (Ne.symm ne),ask,play_eq]; rfl
    have y := (s 1).2
    have turn' : toMove (reply b u v d e j) = .white := by
      rw [reply,ask,toMove_play,toMove_play,turn]; rfl
    rw [turn'] at y
    rcases y with x|x|x
    · exact clean hb small ne x
    · have := x 0; omega
    · simp only [reduceCtorEq,↓reduceIte] at x
      exact (x 0 (by unfold Legal; omega)) (win hb hi ne)
  · rintro rfl
    rw [again]
    exact ⟨by simp [Legal,ask,P,play_ofCols_0]; omega,safe hh (by omega) (fits.mpr (by omega)) (.inl le_rfl)⟩

theorem sharp (k : Nat) (h : 2*k+6 ≤ H) :
    Legal H (ask (k+2) 0 k (k+1) (k+1)) 2 ∧
    HasFour H (reply (k+2) 0 k (k+1) (k+1) 2) .black ∧
    Safe H (reply (k+2) 0 k (k+1) (k+1) 2) := by
  have won : HasFour H (reply (k+2) 0 k (k+1) (k+1) 2) .black := by
    refine .inr (.inr (.inr ⟨1,2*(k:Int)+4,?_⟩))
    rw [reply,ask,P,play_ofCols_0,play_ofCols_2]
    intro i
    fin_cases i <;> norm_num [cellAtInt,wall_b,right_b,pair_b,stone_append,mid_b] <;>
      first | omega | (constructor; · omega)
    · change stone (mid k ++ [Player.black]) _ = _
      rw [stone_append, mid_len]
      split_ifs <;> first | omega | rfl
    · change stone (right (k+1)) _ = _
      rw [right_b]; omega
    · change stone (wb (k+1)) _ = _
      rw [pair_b]; omega
  refine ⟨by simp [Legal,ask,P,play_ofCols_0]; omega,won,safeFor_of_blackFour ?_ won⟩
  intro bad
  have bad' := hasFour_play_other (by decide : Player.white ≠ .black) bad
  have hh := hasFour_play_mono bad' 0 .black
  rw [← reply,again] at hh
  exact quiet _ _ _ _ _ _ _ .white hh

end Phase5
