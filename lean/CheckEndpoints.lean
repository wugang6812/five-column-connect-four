import C4W5.FiveColumnsUnified
import C4W5.Edge.All
import C4W5.Edge.ZeroStretchUnified
import C4W5.Edge.ObstructionReach
import C4W5.Edge.SmallSwitchOptimal
import C4W5.Edge.QuickCursorReceipt
import C4W5.Edge.CursorReceipt
import C4W5.Edge.ObstructionExact

open Connect4.NarrowBoards

-- Paper 1: unified draw proof (centre-opening + stretching lineage)
example : ∀ {H b : Nat}, H % 2 = 0 → 5 ≤ b → 2 * b + 2 ≤ H → C4W5.Safe H (C4W5.G b) :=
  @C4W5.Compact.LongWallZero.from_G

example : C4W5.Compact.StretchFamilies :=
  C4W5.Compact.stretch_families

example : ∀ {h : Nat}, 2 ≤ h → h % 2 = 0 → IsDraw h (emptyBoard 5) :=
  @C4W5.five_columns_even_draw

example : ∀ h : Nat, IsDraw h (emptyBoard 5) :=
  C4W5.five_columns_draw

example : ∀ h : Nat,
    (¬ ∃ k, WinFor h Connect4.Player.black k (emptyBoard 5)) ∧
    (¬ ∃ k, WinFor h Connect4.Player.white k (emptyBoard 5)) :=
  C4W5.five_columns_neither_player_wins

-- v1.5.0 decoupled bit-packed odd-height proof (C4W5.OddCompact + 71-row TinyFive)
example : ∀ m : Nat, IsDraw (2 * m + 1) (emptyBoard 5) :=
  C4W5.OddCompact.five_all_odd_draw

example : ∀ {h : Nat}, 1 ≤ h → h % 2 = 1 → IsDraw h (emptyBoard 5) :=
  @C4W5Gen.five_columns_odd_draw

example : ∀ {h : Nat}, 1 ≤ h → h % 2 = 1 → CanAvoidLoss h Connect4.Player.black (emptyBoard 5) :=
  @C4W5Gen.odd_black_nonloss

example : ∀ {h : Nat}, 1 ≤ h → h % 2 = 1 → CanAvoidLoss h Connect4.Player.white (emptyBoard 5) :=
  @C4W5Gen.odd_white_nonloss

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

-- v1.3.1 upgrades: zero-stretch unified draw, pure-cover reachability, per-height switch optima,
-- formal Myhill-Nerode minimality, and end-to-end strategy-bank <-> Mealy simulation bridge
example : ∀ {h : Nat}, 2 ≤ h → h % 2 = 0 → IsDraw h (emptyBoard 5) :=
  @Grand.ZeroStretch.five_columns_even_draw_zero_stretch

example : ∀ h : Nat, IsDraw h (emptyBoard 5) :=
  Grand.ZeroStretch.five_columns_draw_zero_stretch

example : ∀ h : Nat,
    (¬ ∃ k, WinFor h Connect4.Player.black k (emptyBoard 5)) ∧
    (¬ ∃ k, WinFor h Connect4.Player.white k (emptyBoard 5)) :=
  Grand.ZeroStretch.five_columns_neither_player_wins_zero_stretch

example : ∀ {m : Nat} {B : Board 5},
    Grand.Obstructions.PureCoverState m B → ∀ p : Connect4.Player, ¬ HasFour (2 * m) B p :=
  @Grand.Obstructions.pure_cover_no_four

example : ∀ (m : Nat), 1 ≤ m → ∀ (s : Grand.Passive.Seed), Grand.Obstructions.bounded m s →
    ∃ moves : List (Fin 5),
      Grand.Obstructions.PureCoverPlay (2 * m) (play (emptyBoard 5) 2 .black) moves
        (Grand.Obstructions.capped m s) :=
  Grand.Obstructions.capped_reachable

example : ∀ (m : Nat), 1 ≤ m → ∀ (s : Grand.Passive.Seed), Grand.Obstructions.bounded m s →
    ∃ moves : List (Fin 5),
      Grand.Obstructions.LegalPlay (2 * m) (emptyBoard 5) (2 :: moves) (Grand.Obstructions.capped m s) ∧
      Valid (2 * m) (Grand.Obstructions.capped m s) ∧
      toMove (Grand.Obstructions.capped m s) = .black ∧
      ¬ HasFour (2 * m) (Grand.Obstructions.capped m s) .white ∧
      ¬ HasFour (2 * m) (Grand.Obstructions.capped m s) .black :=
  Grand.Obstructions.capped_reachable_from_empty

example : ∀ b : Nat,
    (∃ c : Fin 5, Grand.Switch.CanWithCredit 2 b (play (emptyBoard 5) c .black)) ↔ 0 ≤ b :=
  Grand.SwitchSmall.Data.optimal_h2

example : ∀ b : Nat,
    Grand.Switch.CanWithCredit 2 b (play (emptyBoard 5) 0 .black) ↔ 1 ≤ b :=
  Grand.SwitchSmall.Data.optimal_h2_edge

example : ∀ b : Nat,
    (∃ c : Fin 5, Grand.Switch.CanWithCredit 4 b (play (emptyBoard 5) c .black)) ↔ 2 ≤ b :=
  Grand.SwitchSmall.Data.optimal_h4

example : ∀ b : Nat,
    (∃ c : Fin 5, Grand.Switch.CanWithCredit 6 b (play (emptyBoard 5) c .black)) ↔ 4 ≤ b :=
  Grand.SwitchSmall.Data.optimal_h6

example : ∀ b : Nat,
    (∃ c : Fin 5, Grand.Switch.CanWithCredit 8 b (play (emptyBoard 5) c .black)) ↔ 5 ≤ b :=
  Grand.SwitchSmall.Data.optimal_h8

example : ∀ {row parent : Nat → Nat} {roots : List Nat} {N : Nat},
    Grand.Mealy.Good row parent roots N →
    ∀ {α : Type _} (isStop : α → Bool) (out : α → Fin 5 → Nat) (next : α → Fin 5 → α) (init : Nat → α),
    (∀ r ∈ roots, ∀ ws, Grand.Mealy.machineTrace isStop out next ws (init r) = Grand.Mealy.trace row ws r) →
    ∃ f : Fin N → {q : α // isStop q = false}, Function.Injective f :=
  @Grand.Mealy.minimal_injection_of_good

example : ∀ {row parent : Nat → Nat} {roots : List Nat} {N : Nat},
    Grand.Mealy.Good row parent roots N →
    ∀ {α : Type _} [Fintype α] (isStop : α → Bool) (out : α → Fin 5 → Nat) (next : α → Fin 5 → α) (init : Nat → α),
    (∀ r ∈ roots, ∀ ws, Grand.Mealy.machineTrace isStop out next ws (init r) = Grand.Mealy.trace row ws r) →
    N ≤ Fintype.card {q : α // isStop q = false} :=
  @Grand.Mealy.minimal_card_of_good

example : ∀ {α : Type _} [Fintype α]
    (isStop : α → Bool) (out : α → Fin 5 → Nat) (next : α → Fin 5 → α) (init : Nat → α),
    (∀ r ∈ Grand.Mealy.Data.compactRoots, ∀ ws,
      Grand.Mealy.machineTrace isStop out next ws (init r) = Grand.Mealy.trace Grand.Mealy.Data.compactRow ws r) →
    49869 ≤ Fintype.card {q : α // isStop q = false} :=
  @Grand.Mealy.compact_minimal

example : ∀ {α : Type _} [Fintype α]
    (isStop : α → Bool) (out : α → Fin 5 → Nat) (next : α → Fin 5 → α) (init : Nat → α),
    (∀ r ∈ Grand.Mealy.Data.fiveRoots, ∀ ws,
      Grand.Mealy.machineTrace isStop out next ws (init r) = Grand.Mealy.trace Grand.Mealy.Data.fiveRow ws r) →
    77223 ≤ Fintype.card {q : α // isStop q = false} :=
  @Grand.Mealy.five_minimal

example : ∀ {k width : Nat} {high : Bool} {bank : C4W5.PackedBank.Bank} {marks : Grand.Cursor.Marks}
    {row : Nat → Nat} {N : Nat},
    Grand.Cursor.Bridge.alignedB bank marks = true →
    Grand.Cursor.Linked k width high bank marks row N →
    ∀ (ws : List (Fin 5)) (p : C4W5.Pos) (l : C4W5.Lab5),
      Grand.Cursor.Bridge.bankTrace k width high true bank ws (p, l) =
      Grand.Mealy.trace row ws (Grand.Cursor.reader k width bank marks p l) :=
  @Grand.Cursor.Bridge.bankTrace_eq_mealy_credit

example : ∀ {k width : Nat} {high : Bool} {bank : C4W5.PackedBank.Bank} {marks : Grand.Cursor.Marks}
    {row : Nat → Nat} {N : Nat},
    Grand.Cursor.Bridge.alignedB bank marks = true →
    Grand.Cursor.Bridge.LinkedQuick k width high bank marks row N →
    ∀ (ws : List (Fin 5)) (p : C4W5.Pos) (l : C4W5.Lab5),
      Grand.Cursor.Bridge.bankTrace k width high false bank ws (p, l) =
      Grand.Mealy.trace row ws (Grand.Cursor.Bridge.readerQuick k width bank marks p l) :=
  @Grand.Cursor.Bridge.bankTrace_eq_mealy_quick

example : ∀ r ∈ Grand.Mealy.Data.compactRoots, ∀ ws,
    Grand.Cursor.QuickData.compactBankTrace r ws = Grand.Mealy.trace Grand.Mealy.Data.compactRow ws r :=
  Grand.Cursor.QuickData.compact_all_roots_trace_eq

example : ∀ {α : Type _} [Fintype α]
    (isStop : α → Bool) (out : α → Fin 5 → Nat) (next : α → Fin 5 → α) (init : Nat → α),
    (∀ r ∈ Grand.Mealy.Data.compactRoots, ∀ ws,
      Grand.Mealy.machineTrace isStop out next ws (init r) = Grand.Cursor.QuickData.compactBankTrace r ws) →
    49869 ≤ Fintype.card {q : α // isStop q = false} :=
  @Grand.Cursor.QuickData.compact_strategy_minimal

example : ∀ r ∈ Grand.Mealy.Data.fiveRoots, ∀ ws,
    Grand.Cursor.Data.fiveBankTrace r ws = Grand.Mealy.trace Grand.Mealy.Data.fiveRow ws r :=
  Grand.Cursor.Data.five_all_roots_trace_eq

example : ∀ {α : Type _} [Fintype α]
    (isStop : α → Bool) (out : α → Fin 5 → Nat) (next : α → Fin 5 → α) (init : Nat → α),
    (∀ r ∈ Grand.Mealy.Data.fiveRoots, ∀ ws,
      Grand.Mealy.machineTrace isStop out next ws (init r) = Grand.Cursor.Data.fiveBankTrace r ws) →
    77223 ≤ Fintype.card {q : α // isStop q = false} :=
  @Grand.Cursor.Data.five_strategy_minimal

-- v1.3.2 pure-analytic exact `= 18m - 29` obstruction upper bound & cardinality theorem
example : ∀ (m : Nat), 3 ≤ m → ∀ (s : Grand.Passive.Seed), Grand.Obstructions.bounded m s →
    ¬ Grand.Obstructions.known m s → ¬ Grand.Obstructions.known m (Grand.Obstructions.rev s) →
    Grand.Obstructions.EasyCase m s ∨ Grand.Obstructions.Small3 s ∨
      Grand.Obstructions.SmallB2 s ∨ Grand.Obstructions.SmallB2 (Grand.Obstructions.rev s) ∨
      Grand.Obstructions.GroupBLt m s ∨ Grand.Obstructions.GroupBLt m (Grand.Obstructions.rev s) ∨
      Grand.Obstructions.GroupBGt m s ∨ Grand.Obstructions.GroupBGt m (Grand.Obstructions.rev s) :=
  Grand.Obstructions.partition_non_known

example : ∀ {m : Nat}, 3 ≤ m → ∀ {s : Grand.Passive.Seed}, Grand.Obstructions.bounded m s →
    Grand.Obstructions.EasyCase m s → CanAvoidLoss (2 * m) .black (Grand.Obstructions.capped m s) :=
  @Grand.Obstructions.easy_case_safe

example : ∀ {m : Nat}, 3 ≤ m → ∀ {s : Grand.Passive.Seed}, Grand.Obstructions.Small3 s →
    CanAvoidLoss (2 * m) .black (Grand.Obstructions.capped m s) :=
  @Grand.Obstructions.small3_safe

example : ∀ {m : Nat}, 4 ≤ m → ∀ {s : Grand.Passive.Seed}, Grand.Obstructions.bounded m s →
    (s.a ≤ 1 ∧ 2 ≤ s.b ∧ s.b < s.d ∧ s.d < m ∧ (s.c = 1 ∨ (s.c = 2 ∧ s.a = 1 ∧ 3 ≤ s.d))) →
    CanAvoidLoss (2 * m) .black (Grand.Obstructions.capped m s) :=
  @Grand.Obstructions.bltd_safe

example : ∀ {m : Nat}, 3 ≤ m → ∀ {s : Grand.Passive.Seed},
    (s = ⟨0, 2, 1, 1⟩ ∨ s = ⟨1, 2, 1, 1⟩) →
    CanAvoidLoss (2 * m) .black (Grand.Obstructions.capped m s) :=
  @Grand.Obstructions.small_b2_safe

example : ∀ {m : Nat}, 4 ≤ m → ∀ {s : Grand.Passive.Seed}, Grand.Obstructions.bounded m s →
    (s.a ≤ 1 ∧ 3 ≤ s.b ∧ s.b < m ∧ 1 ≤ s.d ∧ s.d < s.b ∧ (s.c = 1 ∨ (s.c = 2 ∧ s.a = 1 ∧ 3 ≤ s.d))) →
    CanAvoidLoss (2 * m) .black (Grand.Obstructions.capped m s) :=
  @Grand.Obstructions.bgtd_safe

example : ∀ (m : Nat), 3 ≤ m → ∀ (s : Grand.Passive.Seed), Grand.Obstructions.bounded m s →
    ¬ Grand.Obstructions.known m s → ¬ Grand.Obstructions.known m (Grand.Obstructions.rev s) →
    CanAvoidLoss (2 * m) .black (Grand.Obstructions.capped m s) :=
  Grand.Obstructions.non_known_safe

example : ∀ (m : Nat), 3 ≤ m → ∀ (s : Grand.Passive.Seed), Grand.Obstructions.bounded m s →
    (¬ CanAvoidLoss (2 * m) .black (Grand.Obstructions.capped m s) ↔
      ∃ j : Fin (18 * m - 29), Grand.Obstructions.roots m j.val = s) :=
  Grand.Obstructions.white_winning_iff_roots

open Classical in
example : ∀ (m : Nat), 3 ≤ m →
    Fintype.card { s : Fin (m + 1) × Fin (m + 1) × Fin (m + 1) × Fin (m + 1) //
      ¬ CanAvoidLoss (2 * m) .black (Grand.Obstructions.capped m ⟨s.1, s.2.1, s.2.2.1, s.2.2.2⟩) } =
    18 * m - 29 :=
  Grand.Obstructions.exact_white_winning_roots_card

#print axioms C4W5.Compact.LongWallZero.from_G
#print axioms C4W5.Compact.stretch_families
#print axioms C4W5.five_columns_even_draw
#print axioms C4W5.five_columns_draw
#print axioms C4W5.five_columns_neither_player_wins
#print axioms C4W5.OddCompact.five_all_odd_draw
#print axioms C4W5Gen.five_columns_odd_draw
#print axioms C4W5Gen.odd_black_nonloss
#print axioms C4W5Gen.odd_white_nonloss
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
#print axioms Grand.ZeroStretch.five_columns_draw_zero_stretch
#print axioms Grand.ZeroStretch.five_columns_even_draw_zero_stretch
#print axioms Grand.ZeroStretch.five_columns_neither_player_wins_zero_stretch
#print axioms Grand.Obstructions.pure_cover_no_four
#print axioms Grand.Obstructions.capped_reachable
#print axioms Grand.Obstructions.capped_reachable_from_empty
#print axioms Grand.SwitchSmall.Data.optimal_h2
#print axioms Grand.SwitchSmall.Data.optimal_h2_edge
#print axioms Grand.SwitchSmall.Data.optimal_h4
#print axioms Grand.SwitchSmall.Data.optimal_h6
#print axioms Grand.SwitchSmall.Data.optimal_h8
#print axioms Grand.Mealy.minimal_injection_of_good
#print axioms Grand.Mealy.minimal_card_of_good
#print axioms Grand.Mealy.compact_minimal
#print axioms Grand.Mealy.five_minimal
#print axioms Grand.Cursor.Bridge.bankTrace_eq_mealy_credit
#print axioms Grand.Cursor.Bridge.bankTrace_eq_mealy_quick
#print axioms Grand.Cursor.QuickData.compact_all_roots_trace_eq
#print axioms Grand.Cursor.QuickData.compact_strategy_minimal
#print axioms Grand.Cursor.Data.five_all_roots_trace_eq
#print axioms Grand.Cursor.Data.five_strategy_minimal
#print axioms Grand.Obstructions.partition_non_known
#print axioms Grand.Obstructions.easy_case_safe
#print axioms Grand.Obstructions.small3_safe
#print axioms Grand.Obstructions.bltd_safe
#print axioms Grand.Obstructions.small_b2_safe
#print axioms Grand.Obstructions.bgtd_safe
#print axioms Grand.Obstructions.non_known_safe
#print axioms Grand.Obstructions.white_winning_iff_roots
#print axioms Grand.Obstructions.exact_white_winning_roots_card
