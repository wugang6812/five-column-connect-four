import C4W5.OddCompact.BlindRoof
import C4W5.OddCompact.Small
import C4W5.OddCompact.TinyFive
import C4W5.OddCompact.Cert.SevenAtFive
import C4W5.OddCompact.Cert.NineCenter
import C4W5.OddCompact.Cert.WingSides

/-!
# Compact 5-Column All-Odd-Height Draw Contract Interface

Accepts the 10 compact `D = 4, L = 5` blind roof books (`OddBlindBooks`) and
assembles the unconditional all-odd-height draw theorem on 5 columns:

`five_all_odd_draw_of (books : OddBlindBooks) (m : Nat) :`
`  Connect4.NarrowBoards.IsDraw (2 * m + 1) (Connect4.NarrowBoards.emptyBoard 5)`

Zero 7-column dependencies, zero sealed lookup tables, standard axioms only.
-/

namespace C4W5.OddCompact
open Connect4 (Player opponent)
open Connect4.NarrowBoards C4W5 C4W5Gen

set_option maxHeartbeats 7000000

/-- Contract bundle of the 10 compact `D = 4, L = 5` blind roof books. -/
structure OddBlindBooks : Prop where
  blackB1 : BlindBook4 .black rootBlackB1
  whiteB2 : BlindBook4 .white rootWhiteB2
  whiteB0 : BlindBook4 .white rootWhiteB0
  b1202   : BlindBook4 .white (fourth 0 2)
  b1211   : BlindBook4 .white (fourth 1 1)
  b1242   : BlindBook4 .white (fourth 4 2)
  b122211 : BlindBook4 .white (play (fifth 2 2 1) 1 .white)
  b123102 : BlindBook4 .white (play (fifth 3 1 0) 2 .white)
  b123133 : BlindBook4 .white (play (fifth 3 1 3) 3 .white)
  b123142 : BlindBook4 .white (play (fifth 3 1 4) 2 .white)

/-! ### 1. Black Non-Loss for All Odd Heights -/

theorem odd_black_ge5_of (b : BlindBook4 .black rootBlackB1)
    {H : Nat} (odd : H % 2 = 1) (h5 : 5 ≤ H) :
    CanAvoidLoss H .black (emptyBoard 5) :=
  blindBook4_defend_move (j := 1) h5 odd (by decide +kernel) (empty_clear .white)
    (by change 0 < H; omega)
    (by decide +kernel) (by decide +kernel) b

theorem odd_black_all_of (b : BlindBook4 .black rootBlackB1) (m : Nat) :
    CanAvoidLoss (2 * m + 1) .black (emptyBoard 5) := by
  by_cases h : m < 2
  · exact small_black (by omega) (by omega)
  · exact odd_black_ge5_of b (by omega) (by omega)

/-! ### 2. White Outer Columns (`B0`, `B2`, `B4`) for All Odd `H ≥ 5` -/

theorem odd_white_b2_ge5_of (b : BlindBook4 .white rootWhiteB2)
    {H : Nat} (odd : H % 2 = 1) (h5 : 5 ≤ H) :
    CanAvoidLoss H .white (play (emptyBoard 5) 2 .black) :=
  blindBook4_defend_move (j := 1) h5 odd (first_turn 2) (first_safe_black 2)
    (by change 0 < H; omega)
    (by decide +kernel) (by decide +kernel) b

theorem odd_white_b0_ge5_of (b : BlindBook4 .white rootWhiteB0)
    {H : Nat} (odd : H % 2 = 1) (h5 : 5 ≤ H) :
    CanAvoidLoss H .white (play (emptyBoard 5) 0 .black) :=
  blindBook4_defend_move (j := 3) h5 odd (first_turn 0) (first_safe_black 0)
    (by change 0 < H; omega)
    (by decide +kernel) (by decide +kernel) b

theorem odd_white_b4_ge5_of (b : BlindBook4 .white rootWhiteB0)
    {H : Nat} (odd : H % 2 = 1) (h5 : 5 ≤ H) :
    CanAvoidLoss H .white (play (emptyBoard 5) 4 .black) := by
  have hm := canAvoidLoss_mirror .white (odd_white_b0_ge5_of b odd h5)
  rwa [mirror_first] at hm

/-! ### 3. White `B1` Branch Assembly for All Odd `H ≥ 9` and All Odd `H ≥ 5` -/

private theorem short_answer {H : Nat} {R : Board 5} {j : Fin 5}
    (lo : 5 ≤ H) (odd : H % 2 = 1)
    (t : toMove R = .white) (v : Valid 4 R) (safe : ¬HasFour 4 R .black)
    (s : ∀ c, (play R j .white c).length ≤ 4)
    (top : ∀ c, (play R j .white c).length = 4 → stone (play R j .white c) 3 = some .white)
    (book : BlindBook4 .white (play R j .white)) :
    CanAvoidLoss H .white R :=
  blindBook4_defend_move lo odd t
    (fun x => safe (four_under v x))
    (by unfold Legal; have := v j; omega) s top book

private theorem won_third_of (books : OddBlindBooks) {H : Nat} (lo : 5 ≤ H) (odd : H % 2 = 1) :
    CanAvoidLoss H .white (third 0) ∧
    CanAvoidLoss H .white (third 1) ∧
    CanAvoidLoss H .white (third 4) := by
  refine ⟨short_answer (j := 2) lo odd ?_ ?_ ?_ ?_ ?_ books.b1202,
    short_answer (j := 1) lo odd ?_ ?_ ?_ ?_ ?_ books.b1211,
    short_answer (j := 2) lo odd ?_ ?_ ?_ ?_ ?_ books.b1242⟩
  all_goals first | apply hasFourBool_false_sound; decide +kernel
                  | unfold Valid; decide +kernel
                  | decide +kernel

private theorem won_fifth_of (books : OddBlindBooks) {H : Nat} (lo : 5 ≤ H) (odd : H % 2 = 1) :
    CanAvoidLoss H .white (fifth 2 2 1) ∧
    CanAvoidLoss H .white (fifth 3 1 0) ∧
    CanAvoidLoss H .white (fifth 3 1 3) ∧
    CanAvoidLoss H .white (fifth 3 1 4) := by
  refine ⟨short_answer (j := 1) lo odd ?_ ?_ ?_ ?_ ?_ books.b122211,
    short_answer (j := 2) lo odd ?_ ?_ ?_ ?_ ?_ books.b123102,
    short_answer (j := 3) lo odd ?_ ?_ ?_ ?_ ?_ books.b123133,
    short_answer (j := 2) lo odd ?_ ?_ ?_ ?_ ?_ books.b123142⟩
  all_goals first | apply hasFourBool_false_sound; decide +kernel
                  | unfold Valid; decide +kernel
                  | decide +kernel

private theorem after_third {H : Nat} (lo : 5 ≤ H) (i j : Fin 5)
    (s : ∀ c, CanAvoidLoss H .white (fifth i j c)) :
    CanAvoidLoss H .white (third i) := by
  have v : Valid 3 (third i) := by fin_cases i <;> unfold Valid <;> decide +kernel
  have a : ¬HasFour 3 (third i) .black := by
    fin_cases i <;> apply hasFourBool_false_sound <;> decide +kernel
  have b : ¬HasFour H (third i) .black := fun e => a (four_under v e)
  have t : toMove (third i) = .white := by rw [third, toMove_play]; decide +kernel
  refine canAvoidLoss_of_move b t (j := j) (by unfold Legal; have := v j; omega) ?_
  exact canAvoidLoss_of_opp_all (fun x => b (erase_other_black x))
    (by rw [toMove_play, t]) (fun c _ => s c)

theorem b1_white_ge9_of (books : OddBlindBooks) {H : Nat} (odd : H % 2 = 1) (hi : 9 ≤ H) :
    CanAvoidLoss H .white (play (emptyBoard 5) 1 .black) := by
  have lo : 5 ≤ H := by omega
  obtain ⟨a, b, c⟩ := won_third_of books lo odd
  obtain ⟨d, e, f, k⟩ := won_fifth_of books lo odd
  obtain ⟨u, v, w⟩ := high_three odd hi
  have z : ¬HasFour H (first 1) .black := first_safe_black 1
  refine canAvoidLoss_of_move z (first_turn 1) (j := 2)
    (by change 0 < H; omega)
    (canAvoidLoss_of_opp_all (fun x => z (erase_other_black x)) (by decide +kernel) ?_)
  intro i _
  change CanAvoidLoss H .white (third i)
  fin_cases i
  · exact a
  · exact b
  · apply after_third lo 2 2
    intro x
    fin_cases x
    · exact side_left odd hi
    · exact d
    · exact u
    · exact v
    · exact side_right odd hi
  · apply after_third lo 3 1
    intro x
    fin_cases x
    · exact e
    · exact center_all odd hi
    · exact w
    · exact f
    · exact k
  · exact c

theorem b1_white_all_odd_of (books : OddBlindBooks) (m : Nat) (hm : 2 ≤ m) :
    CanAvoidLoss (2 * m + 1) .white (play (emptyBoard 5) 1 .black) := by
  by_cases h5 : m = 2
  · subst h5; exact b1_white_five
  by_cases h7 : m = 3
  · subst h7; exact b1_white_seven
  exact b1_white_ge9_of books (by omega) (by omega)

/-! ### 4. Full Unconditional All-Odd-Height Draw Assembly -/

theorem odd_white_all_of (books : OddBlindBooks) (m : Nat) :
    CanAvoidLoss (2 * m + 1) .white (emptyBoard 5) := by
  by_cases h : m < 2
  · exact small_white (by omega) (by omega)
  · have hm : 2 ≤ m := by omega
    have odd : (2 * m + 1) % 2 = 1 := by omega
    have h5 : 5 ≤ 2 * m + 1 := by omega
    apply canAvoidLoss_of_opp_all (empty_clear .black) (by decide +kernel)
    intro c _
    fin_cases c
    · exact odd_white_b0_ge5_of books.whiteB0 odd h5
    · exact b1_white_all_odd_of books m hm
    · exact odd_white_b2_ge5_of books.whiteB2 odd h5
    · have r := canAvoidLoss_mirror .white (b1_white_all_odd_of books m hm)
      rwa [mirror_first] at r
    · exact odd_white_b4_ge5_of books.whiteB0 odd h5

theorem five_all_odd_draw_of (books : OddBlindBooks) (m : Nat) :
    Connect4.NarrowBoards.IsDraw (2 * m + 1) (Connect4.NarrowBoards.emptyBoard 5) :=
  ⟨odd_black_all_of books.blackB1 m, odd_white_all_of books m⟩

end C4W5.OddCompact
