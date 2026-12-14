import C4W5.OddCompact.C4W5OddCompact

/-!
# Five-Column Odd-Height Connect Four Is a Draw (`C4W5.Odd.Main`)

Exports the backward-compatible `C4W5Gen` odd-height API backed by the decoupled
bit-packed `C4W5.OddCompact` proof (`C4W5.OddCompact.five_all_odd_draw`):
- `odd_black_nonloss`
- `odd_white_nonloss`
- `five_columns_odd_draw`
- `five_columns_odd_neither_player_wins`
- `five_columns_zero_draw`
- `five_columns_draw_of_even`

This odd-only assembly neither imports nor builds the even-height certificate tree.
-/

namespace C4W5Gen
open Connect4 (Player opponent)
open Connect4.NarrowBoards

/-- A height-zero board has no in-bounds cell, independently of the column words. -/
private theorem noFour_zero (b : Board 5) (p : Player) : ¬ HasFour 0 b p := by
  have noDir (x y dx dy : Int) : ¬ HasFourDir 0 b p x y dx dy := by
    intro hdir
    obtain ⟨_, _, hlo, hhi, _⟩ := cellAtInt_some (hdir (0 : Fin 4))
    omega
  intro hfour
  rcases hfour with ⟨x, y, h⟩ | ⟨x, y, h⟩ | ⟨x, y, h⟩ | ⟨x, y, h⟩
  · exact noDir x y 0 1 h
  · exact noDir x y 1 0 h
  · exact noDir x y 1 1 h
  · exact noDir x y 1 (-1) h

/-- **Odd-Height First-Player Non-Loss Theorem**:
    On five columns and every positive odd height `h`, Black does not lose from the empty board. -/
theorem odd_black_nonloss {h : Nat} (h1 : 1 ≤ h) (ho : h % 2 = 1) :
    CanAvoidLoss h .black (emptyBoard 5) := by
  have _ := h1
  have heq : 2 * (h / 2) + 1 = h := by omega
  rw [← heq]
  exact (C4W5.OddCompact.five_all_odd_draw (h / 2)).1

/-- **Odd-Height Second-Player Non-Loss Theorem**:
    On five columns and every positive odd height `h`, White does not lose from the empty board. -/
theorem odd_white_nonloss {h : Nat} (h1 : 1 ≤ h) (ho : h % 2 = 1) :
    CanAvoidLoss h .white (emptyBoard 5) := by
  have _ := h1
  have heq : 2 * (h / 2) + 1 = h := by omega
  rw [← heq]
  exact (C4W5.OddCompact.five_all_odd_draw (h / 2)).2

/-- **Main Odd-Height Theorem**:
    On five columns, Gravity Connect Four `5 × h` is a game-theoretic draw from the empty board
    for every positive odd height `h = 2m + 1` (`h ≥ 1`). -/
theorem five_columns_odd_draw {h : Nat} (h1 : 1 ≤ h) (ho : h % 2 = 1) :
    IsDraw h (emptyBoard 5) :=
  ⟨odd_black_nonloss h1 ho, odd_white_nonloss h1 ho⟩

/-- Neither player has a forced win at any horizon on `5 × (2m+1)`. -/
theorem five_columns_odd_neither_player_wins {h : Nat} (h1 : 1 ≤ h) (ho : h % 2 = 1) :
    (¬ ∃ k, WinFor h Player.black k (emptyBoard 5)) ∧
    (¬ ∃ k, WinFor h Player.white k (emptyBoard 5)) :=
  draw_excludes_forced_wins (five_columns_odd_draw h1 ho)

/-- Height `0` base case: the `5 × 0` board is already full with zero stones. -/
theorem five_columns_zero_draw : IsDraw 0 (emptyBoard 5) := by
  have hnf : ∀ p : Player, ¬ HasFour 0 (emptyBoard 5) p := noFour_zero (emptyBoard 5)
  have hfull : BoardFull 0 (emptyBoard 5) := fun _ => rfl
  have hsafe : ∀ p : Player, CanAvoidLoss 0 p (emptyBoard 5) := by
    intro p k
    cases k with
    | zero => exact hnf (opponent p)
    | succ _ => exact ⟨hnf (opponent p), Or.inr (Or.inl hfull)⟩
  exact ⟨hsafe .black, hsafe .white⟩

/-- **All-Heights Unification Combinator**:
    Combines `h = 0` (`five_columns_zero_draw`), positive odd heights (`five_columns_odd_draw`),
    and positive even heights (`heven`) to close `IsDraw h (emptyBoard 5)` for ALL `h : Nat`. -/
theorem five_columns_draw_of_even
    (heven : ∀ {h : Nat}, 2 ≤ h → h % 2 = 0 → IsDraw h (emptyBoard 5))
    (h : Nat) : IsDraw h (emptyBoard 5) := by
  by_cases h0 : h = 0
  · subst h0; exact five_columns_zero_draw
  · by_cases he : h % 2 = 0
    · exact heven (h := h) (by omega) he
    · exact five_columns_odd_draw (by omega) (by omega)

end C4W5Gen
