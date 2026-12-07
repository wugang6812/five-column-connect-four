import C4W5.FiveColumnsUnified
import C4W5.Edge.All

open Connect4.NarrowBoards

-- Paper 1: unified draw proof (centre-opening + stretching lineage)
example : ∀ {h : Nat}, 2 ≤ h → h % 2 = 0 → IsDraw h (emptyBoard 5) :=
  @C4W5.five_columns_even_draw

example : ∀ h : Nat, IsDraw h (emptyBoard 5) :=
  C4W5.five_columns_draw

example : ∀ h : Nat,
    (¬ ∃ k, WinFor h Connect4.Player.black k (emptyBoard 5)) ∧
    (¬ ∃ k, WinFor h Connect4.Player.white k (emptyBoard 5)) :=
  C4W5.five_columns_neither_player_wins

-- v1.3.0 companion formalization: edge-opening zero-stretch, obstructions, optimal switches, Mealy
example : ∀ m : Nat, 1 ≤ m → CanAvoidLoss (2 * m) .black (emptyBoard 5) :=
  Grand.Quick.black_nonloss_five_columns

example : ∀ {m : Nat}, 1 ≤ m →
    (CanAvoidLoss (2 * m) .black (play (emptyBoard 5) 0 .black) ↔ m ≠ 2) :=
  @Grand.Quick.safe_edge_iff

example : ∀ {m : Nat}, 1 ≤ m →
    (IsDraw (2 * m) (play (emptyBoard 5) 0 .black) ↔ m ≠ 2) :=
  @Grand.Quick.draw_edge_iff

example : ∀ m : Nat, 3 ≤ m →
    ∃ f : Fin (18 * m - 29) → Grand.Passive.Seed, Function.Injective f ∧
      ∀ j, Grand.Obstructions.bounded m (f j) ∧
        ¬ CanAvoidLoss (2 * m) .black (Grand.Obstructions.capped m (f j)) :=
  Grand.Obstructions.distinct_white_winning_roots

example : ∀ b : Nat, Grand.Optimal.Uniform b ↔ 5 ≤ b :=
  Grand.Optimal.uniform_iff

example : ∀ m : Nat, 1 ≤ m → CanAvoidLoss (2 * m) .black (emptyBoard 5) :=
  Grand.Optimal.black_nonloss_five_columns

example : ∀ {H : Nat}, H % 2 = 0 → 6 ≤ H → ∀ i : Fin 5,
    C4W5.Safe H (C4W5.playList (emptyBoard 5) .black (Grand.Direct.roots i)) :=
  @Grand.Direct.five_roots

#print axioms C4W5.five_columns_even_draw
#print axioms C4W5.five_columns_draw
#print axioms C4W5.five_columns_neither_player_wins
#print axioms Grand.Quick.black_nonloss_five_columns
#print axioms Grand.Quick.safe_edge_iff
#print axioms Grand.Quick.draw_edge_iff
#print axioms Grand.Obstructions.distinct_white_winning_roots
#print axioms Grand.Optimal.uniform_iff
#print axioms Grand.Optimal.black_nonloss_five_columns
#print axioms Grand.Mealy.Data.compact_distinct
#print axioms Grand.Mealy.Data.compact_reachable
#print axioms Grand.Mealy.Data.five_distinct
#print axioms Grand.Mealy.Data.five_reachable
#print axioms Grand.Direct.five_roots
