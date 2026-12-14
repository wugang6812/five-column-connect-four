import C4W5.Base.Steps

/-! A grid of ordinary covers with a selectable domain and separate exits
    before White's turn and after Black's reply. No monotonicity is assumed. -/
namespace Phase5.Grid
open Connect4 (Player)
open Connect4.NarrowBoards C4W5
variable {w H : Nat} {P B : Board w}

def extend (P : Board w) (n : Fin w → Nat) : Board w := fun i => P i ++ wb (n i)
def after (B : Board w) (i j : Fin w) := play (play B i .white) j .black

lemma raised (P : Board w) (n : Fin w → Nat) (i : Fin w) :
    after (extend P n) i i = extend P (Function.update n i (n i + 1)) := by
  funext j
  by_cases h : j=i
  · subst j; rw [after,play_eq,play_eq]; simp [extend,wb_succ]
  · rw [after,play_ne _ _ _ _ h,play_ne _ _ _ _ h]; simp [extend,h]

def Stage (H : Nat) (E I : Board w → Prop)
    (J : Board w → Fin w → Fin w → Board w → Prop) (P : Board w) : Prop :=
  ∀ n, let B := extend P n
       Valid H B → toMove B = .white → I B →
       E B ∨ (¬HasFour H B .white ∧ ∀ i, Legal H B i →
         ¬HasFour H (play B i .white) .white ∧
         (BoardFull H (play B i .white) ∨
          (Legal H (play B i .white) i ∧ I (after B i i)) ∨
          ∃ j, Legal H (play B i .white) j ∧ J B i j (after B i j)))

theorem phase {E I : Board w → Prop} {J : Board w → Fin w → Fin w → Board w → Prop}
    (exit : ∀ B, E B → Safe H B)
    (jump : ∀ B i j T, Valid H T → toMove T = .white → J B i j T → Safe H T)
    (stage : Stage H E I J P) (valid : Valid H P) (turn : toMove P = .white)
    (initial : I P) : Safe H P := by
  suffices step : ∀ t n, let B := extend P n
                         remaining H B ≤ t → Valid H B → toMove B = .white → I B → Safe H B by
    have zero : extend P (fun _ => 0) = P := by funext i; simp [extend,wb]
    specialize step (remaining H P) (fun _ => 0)
    rw [zero] at step
    exact step le_rfl valid turn initial
  intro t
  induction t using Nat.strong_induction_on with
  | _ t ih =>
    intro n B bound f tm dom
    rcases stage n f tm dom with e|⟨clear,next⟩
    · exact exit _ e
    apply safe_white_step tm clear
    intro i legal
    have f1 := play_valid (p:=.white) f legal
    have t1 := toMove_play_white tm i
    rcases next i legal with ⟨ok,full|⟨g,jumpin⟩|⟨j,g,jumpout⟩⟩
    · intro k
      cases k with
      | zero => exact ok
      | succ k => exact ⟨ok,.inr (.inl full)⟩
    · apply safe_black_step t1 g
      have first := remaining_play_lt (p:=.white) f legal
      have second := remaining_play_lt (p:=.black) f1 g
      have lt : remaining H (after B i i) < t := lt_of_lt_of_le (lt_trans second first) bound
      have sub := ih _ lt (Function.update n i (n i+1))
      dsimp only at sub
      rw [← raised] at sub
      exact sub le_rfl (play_valid f1 g) (toMove_play_black t1 i) jumpin
    · exact safe_black_step t1 g (jump B i j _ (play_valid f1 g) (toMove_play_black t1 j) jumpout)

/-- At depth zero a direct leaf is required. At positive depth only
    White filling a file may trigger a new phase. -/
def capTest (H : Nat) (E : Board w → Prop) : Nat → Board w → Prop
  | 0 => E
  | k+1 => Stage H E (fun _ => True)
      (fun B i _ T => (B i).length+1=H ∧ capTest H E k T)

theorem cap_sound {E : Board w → Prop} (exit : ∀ B, E B → Safe H B)
    {k : Nat} (test : capTest H E k P) (valid : Valid H P) (turn : toMove P = .white) :
    Safe H P := by
  induction k generalizing P with
  | zero => exact exit _ test
  | succ k ih =>
    rw [capTest] at test
    exact phase exit (fun _ _ _ _ f tm q => ih q.2 f tm) test valid turn trivial

end Phase5.Grid
