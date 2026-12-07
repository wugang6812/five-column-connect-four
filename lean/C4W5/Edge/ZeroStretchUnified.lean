import C4W5.Edge.QuickChecked
import C4W5.Allis.Strategy
import C4W5.Odd.Main

/-!
# Zero-Stretch Unified All-Heights Draw Theorem (`ZeroStretchUnified`)

Combines:
- `Grand.Quick.black_nonloss_five_columns` (zero-stretch edge-opening Black non-loss
  for every positive even height `H = 2m`, `m ≥ 1`),
- `FiveAllis.white_nonloss_five` (Allis pairing White non-loss for positive even heights),
- `C4W5Gen.five_columns_draw_of_even` (`h = 0` and all odd heights `h = 2m + 1`)

into a single all-heights theorem `five_columns_draw_zero_stretch : ∀ h : Nat, IsDraw h (emptyBoard 5)`
whose kernel dependency closure contains zero stretching lemmas and zero Paper 1 even-height
compact-zone / stretching certificates.
-/
namespace Grand.ZeroStretch
open Connect4 (Player)
open Connect4.NarrowBoards

/-- Every positive even height `5 × h` is a game-theoretic draw from the empty board,
    proved without stretching via the edge-opening zero-stretch certificate. -/
theorem five_columns_even_draw_zero_stretch {h : Nat} (h₂ : 2 ≤ h) (he : h % 2 = 0) :
    IsDraw h (emptyBoard 5) := by
  have hm : 1 ≤ h / 2 := by omega
  have heq : 2 * (h / 2) = h := by omega
  rw [← heq]
  exact ⟨Grand.Quick.black_nonloss_five_columns (h / 2) hm,
         FiveAllis.white_nonloss_five (h / 2) hm⟩

/-- **Zero-Stretch Unified All-Heights Theorem**:
    On five columns and EVERY height `h : Nat` (`h = 0, 1, 2, 3, ...`),
    Gravity Connect Four `5 × h` is a game-theoretic draw from the empty board. -/
theorem five_columns_draw_zero_stretch (h : Nat) : IsDraw h (emptyBoard 5) :=
  C4W5Gen.five_columns_draw_of_even five_columns_even_draw_zero_stretch h

/-- Neither player can force a win at any finite horizon on `5 × h` for any `h : Nat`. -/
theorem five_columns_neither_player_wins_zero_stretch (h : Nat) :
    (¬ ∃ k, WinFor h Player.black k (emptyBoard 5)) ∧
    (¬ ∃ k, WinFor h Player.white k (emptyBoard 5)) :=
  draw_excludes_forced_wins (five_columns_draw_zero_stretch h)

#print axioms five_columns_even_draw_zero_stretch
#print axioms five_columns_draw_zero_stretch
#print axioms five_columns_neither_player_wins_zero_stretch
end Grand.ZeroStretch
