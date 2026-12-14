import C4W5.Compact.LongWallZero.PairForce

/-! A two-ply reply criterion for forced wins, valid at every width.
    Every round must have a legal reply. No full-board draw is admitted. -/
namespace Phase5
open Connect4 (Player)
open Connect4.NarrowBoards C4W5

variable {w H : Nat} {R : Board w}

def Victory (H : Nat) (R : Board w) : Prop :=
  Safe H R ∧ ∀ k, remaining H R ≤ k → WinFor H .black k R

lemma victory_end (nw : ¬HasFour H R .white) (win : HasFour H R .black) :
    Victory H R := by
  refine ⟨?_,fun _ _ => Pair.done win nw⟩
  intro k
  cases k with
  | zero => exact nw
  | succ _ => exact ⟨nw,.inl win⟩

theorem victory_reply (valid : Valid H R) (tm : toMove R=.white)
    (openFile : ∃ i, Legal H R i)
    (reply : ∀ i, Legal H R i → ∃ j, Legal H (play R i .white) j ∧
      Victory H (play (play R i .white) j .black)) : Victory H R := by
  have safe : Safe H R := by
    apply safe_white_reply tm openFile
    intro i g
    obtain ⟨j,l,h⟩ := reply i g
    exact ⟨j,l,h.1⟩
  have dec : ∀ i j, Legal H R i → Legal H (play R i .white) j →
      remaining H (play (play R i .white) j .black)+2 ≤ remaining H R := by
    intro i j g l
    have u := remaining_play_lt (p:=.white) valid g
    have v := remaining_play_lt (p:=.black) (play_valid valid g) l
    omega
  refine ⟨safe,?_⟩
  intro k bound
  obtain ⟨i,g⟩ := openFile
  obtain ⟨j,l,_⟩ := reply i g
  have := dec i j g l
  obtain ⟨k,rfl⟩ : ∃ t, k=t+2 := ⟨k-2,by omega⟩
  apply Pair.all_moves tm (safe_noWhiteFour safe) ⟨i,g⟩
  intro c p
  obtain ⟨d,h,t⟩ := reply c p
  exact Pair.take (toMove_play_white tm c) d h (t.2 _ (by have := dec c d p h;omega))

end Phase5
