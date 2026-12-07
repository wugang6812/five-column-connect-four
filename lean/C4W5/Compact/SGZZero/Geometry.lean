import C4W5.Compact.SGZZero.Check
import C4W5.Compact.SG5Zero.LongThreat
import C4W5.Theory.Zone
import C4W5.Theory.ZoneL

/-!
# `SGZZero` Geometry, `CfgSpec`, and `D ≥ 8` Stability

Bridges the bitmask geometry in `Cfg` (`W0`, `W1`, `wAt0`, `wAt1`, `TL`, `B`) to real 5-column
Connect-4 boards truncated at `Z = cfg.N + D` (`D` even, `D = 0` when `!cfg.stretch`) inside any
even height `H = 2m ≥ Z + 2`.
-/

namespace C4W5.Compact.SGZZero
open Connect4 (Player opponent)
open Connect4.NarrowBoards
open C4W5

set_option linter.deprecated false

/-! ## `Nat.testBit` helpers -/

theorem testBit_lowBits (h k : Nat) : (lowBits h).testBit k = decide (k < h) := by
  unfold lowBits
  change ((1 <<< h) - 1).testBit k = decide (k < h)
  rw [Nat.shiftLeft_eq, Nat.one_mul]
  exact Nat.testBit_two_pow_sub_one h k

theorem testBit_one_shl (p k : Nat) : (Nat.shiftLeft 1 p).testBit k = decide (p = k) := by
  change (1 <<< p).testBit k = decide (p = k)
  rw [Nat.shiftLeft_eq, Nat.one_mul, Nat.testBit_two_pow]

theorem testBit_land_eq_self {m w : Nat} (h : Nat.land m w = m) (k : Nat)
    (hm : m.testBit k = true) : w.testBit k = true := by
  have := congrArg (fun x => x.testBit k) h
  change (m &&& w).testBit k = m.testBit k at this
  rw [Nat.testBit_and, hm, Bool.true_and] at this
  exact this

theorem testBit_land_eq_zero {m b : Nat} (h : Nat.land m b = 0) (k : Nat)
    (hm : m.testBit k = true) : b.testBit k = false := by
  have := congrArg (fun x => x.testBit k) h
  change (m &&& b).testBit k = (0 : Nat).testBit k at this
  rw [Nat.testBit_and, Nat.zero_testBit, hm, Bool.true_and] at this
  exact this

theorem exists_testBit_of_land_ne_zero {a b : Nat} (h : Nat.land a b ≠ 0) :
    ∃ k, a.testBit k = true ∧ b.testBit k = true := by
  by_contra hno
  apply h
  apply Nat.eq_of_testBit_eq
  intro k
  change (a &&& b).testBit k = (0 : Nat).testBit k
  rw [Nat.testBit_and, Nat.zero_testBit]
  cases ha : a.testBit k <;> cases hb : b.testBit k
  · rfl
  · rfl
  · rfl
  · exact absurd ⟨k, ha, hb⟩ hno

theorem testBit_lt_of_lt_pow {x h k : Nat} (hx : x < Nat.shiftLeft 1 h) (hk : h ≤ k) :
    x.testBit k = false := by
  change x < 1 <<< h at hx
  rw [Nat.shiftLeft_eq, Nat.one_mul] at hx
  exact Nat.testBit_lt_two_pow (lt_of_lt_of_le hx (Nat.pow_le_pow_right (by omega) hk))

theorem testBit_42 (k : Nat) : (42 : Nat).testBit k = (decide (k < 6) && decide (k % 2 = 1)) := by
  match k with
  | 0 | 1 | 2 | 3 | 4 | 5 => decide
  | k + 6 =>
    have hlt : 42 < 2 ^ (k + 6) :=
      lt_of_lt_of_le (by omega : 42 < 2 ^ 6) (Nat.pow_le_pow_right (by omega) (by omega))
    rw [Nat.testBit_lt_two_pow hlt]
    simp

theorem testBit_colWord0 (h0 k : Nat) :
    (colWord0 h0).testBit k = (decide (k < h0) && decide (k < 6) && decide (k % 2 = 1)) := by
  unfold colWord0
  change (42 &&& lowBits h0).testBit k = _
  rw [Nat.testBit_and, testBit_42, testBit_lowBits]
  cases decide (k < h0) <;> cases decide (k < 6) <;> cases decide (k % 2 = 1) <;> rfl

theorem nat_beq_true_of_eq {a b : Nat} (h : a = b) : Nat.beq a b = true := by
  subst h; exact Nat.beq_refl a

theorem listAnyW0_false_mem {w : Nat} {L : List Nat} (h : listAnyW0 w L = false)
    {m : Nat} (hm : m ∈ L) : Nat.land m w ≠ m := by
  induction L with
  | nil => cases hm
  | cons a rest ih =>
    unfold listAnyW0 at h
    split at h
    · cases h
    · next hne =>
      rcases List.mem_cons.mp hm with rfl | hrest
      · intro heq; exact hne (nat_beq_true_of_eq heq)
      · exact ih h hrest

theorem listAnyW1_false_mem {w ex : Nat} {L : List Nat} (h : listAnyW1 w ex L = false)
    {m : Nat} (hm : m ∈ L) (hsub : Nat.land m w = m) : Nat.land ex m = 0 := by
  induction L with
  | nil => cases hm
  | cons a rest ih =>
    unfold listAnyW1 at h
    split at h
    · next heq =>
      split at h
      · cases h
      · next hzero =>
        rcases List.mem_cons.mp hm with rfl | hrest
        · have hb : Nat.beq (Nat.land ex m) 0 = true := by
            cases h' : Nat.beq (Nat.land ex m) 0
            · exfalso; apply hzero; rw [h']; rfl
            · rfl
          exact Nat.eq_of_beq_eq_true hb
        · exact ih h hrest
    · next hne =>
      rcases List.mem_cons.mp hm with rfl | hrest
      · exact absurd (nat_beq_true_of_eq hsub) hne
      · exact ih h hrest

theorem listAllDanger0_true_mem {b ze : Nat} {L : List Nat} (h : listAllDanger0 b ze L = true)
    {m : Nat} (hm : m ∈ L) (hb : Nat.land m b = 0) : Nat.land m ze ≠ 0 := by
  induction L with
  | nil => cases hm
  | cons a rest ih =>
    unfold listAllDanger0 at h
    split at h
    · next h0 =>
      split at h
      · cases h
      · next hne =>
        rcases List.mem_cons.mp hm with rfl | hrest
        · intro heq; exact hne (nat_beq_true_of_eq heq)
        · exact ih h hrest
    · next hne =>
      rcases List.mem_cons.mp hm with rfl | hrest
      · exact absurd (nat_beq_true_of_eq hb) hne
      · exact ih h hrest

theorem listAllDanger1_true_mem {b ex ze : Nat} {L : List Nat} (h : listAllDanger1 b ex ze L = true)
    {m : Nat} (hm : m ∈ L) (hb : Nat.land m b = 0) (hex : Nat.land ex m ≠ 0) : Nat.land m ze ≠ 0 := by
  induction L with
  | nil => cases hm
  | cons a rest ih =>
    unfold listAllDanger1 at h
    split at h
    · next h0 =>
      split at h
      · next hex' =>
        split at h
        · cases h
        · next hne =>
          rcases List.mem_cons.mp hm with rfl | hrest
          · intro heq; exact hne (nat_beq_true_of_eq heq)
          · exact ih h hrest
      · next hex0 =>
        rcases List.mem_cons.mp hm with rfl | hrest
        · exfalso; apply hex0
          have h' : Nat.beq (Nat.land ex m) 0 = false := by
            cases h'' : Nat.beq (Nat.land ex m) 0
            · rfl
            · exact absurd (Nat.eq_of_beq_eq_true h'') hex
          rw [h']; rfl
        · exact ih h hrest
    · next hne =>
      rcases List.mem_cons.mp hm with rfl | hrest
      · exact absurd (nat_beq_true_of_eq hb) hne
      · exact ih h hrest

/-! ## `decodeKey r.key = r` for well-formed records -/

theorem nat_blt_eq_decide (n m : Nat) : Nat.blt n m = decide (n < m) := by
  by_cases hlt : n < m
  · rw [decide_eq_true hlt]; exact Nat.blt_eq.mpr hlt
  · rw [decide_eq_false hlt]
    cases h : Nat.blt n m
    · rfl
    · exact absurd (Nat.blt_eq.mp h) hlt

theorem colHeight16_colKey {b h : Nat} (hh : h ≤ 16) (hb : b < Nat.shiftLeft 1 h) :
    colHeight16 (colKey b h) = h := by
  change b < 1 <<< h at hb
  rw [Nat.shiftLeft_eq, Nat.one_mul] at hb
  unfold colHeight16 colKey lowBits
  rw [force_eq]
  have hv : Nat.add (Nat.add (Nat.sub (Nat.shiftLeft 1 h) 1) b) 1 = 2 ^ h + b := by
    change ((1 <<< h) - 1 + b) + 1 = 2 ^ h + b
    rw [Nat.shiftLeft_eq, Nat.one_mul]
    have : 1 ≤ 2 ^ h := Nat.one_le_two_pow
    omega
  rw [hv]
  simp only [nat_blt_eq_decide, decide_eq_true_eq]
  match h with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 | 14 | 15 | 16 =>
    repeat (first | rw [if_pos (by omega)] | rw [if_neg (by omega)])
  | _ + 17 => omega

theorem colKey_lt {b h bound : Nat} (hpow : 2 ^ h ≤ bound) (hb : b < Nat.shiftLeft 1 h) :
    colKey b h < 2 * bound := by
  change b < 1 <<< h at hb
  rw [Nat.shiftLeft_eq, Nat.one_mul] at hb
  unfold colKey lowBits
  change ((1 <<< h) - 1) + b < 2 * bound
  rw [Nat.shiftLeft_eq, Nat.one_mul]
  omega

theorem testBit_one (a : Nat) : (1 : Nat).testBit a = decide (a = 0) := by
  cases a with
  | zero => rfl
  | succ a =>
    have hlt : 1 < 2 ^ (a + 1) := by
      have : 1 ≤ 2 ^ a := Nat.one_le_two_pow
      rw [Nat.pow_succ]; omega
    simp [Nat.testBit_lt_two_pow hlt]

theorem decodeKey_recKey (r : Rec)
    (hh0 : r.h0 ≤ 6) (he0 : r.h0 % 2 = 0) (hb0 : r.b0 = colWord0 r.h0)
    (hh1 : r.h1 ≤ 3) (hh2 : r.h2 ≤ 16) (hh3 : r.h3 ≤ 16) (hh4 : r.h4 ≤ 16)
    (hb1 : r.b1 < Nat.shiftLeft 1 r.h1) (hb2 : r.b2 < Nat.shiftLeft 1 r.h2)
    (hb3 : r.b3 < Nat.shiftLeft 1 r.h3) (hb4 : r.b4 < Nat.shiftLeft 1 r.h4)
    (hq : ∀ i, r.q.testBit i = true → i = 2 ∨ i = 3 ∨ i = 4)
    (hd : ∀ i, r.d.testBit i = true → i = 2 ∨ i = 4)
    (ht : ∀ i, r.tags.testBit i = true → i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4) :
    decodeKey r.key = r := by
  have hc1_lt : colKey r.b1 r.h1 < 16 :=
    colKey_lt (Nat.pow_le_pow_right (by omega) hh1) hb1
  have hc2_lt : colKey r.b2 r.h2 < 131072 :=
    colKey_lt (Nat.pow_le_pow_right (by omega) hh2) hb2
  have hc3_lt : colKey r.b3 r.h3 < 131072 :=
    colKey_lt (Nat.pow_le_pow_right (by omega) hh3) hb3
  have hc4_lt : colKey r.b4 r.h4 < 131072 :=
    colKey_lt (Nat.pow_le_pow_right (by omega) hh4) hb4
  let qbits := Nat.lor (Nat.land (Nat.shiftRight r.q 2) 1)
    (Nat.lor (Nat.shiftLeft (Nat.land (Nat.shiftRight r.q 3) 1) 1)
             (Nat.shiftLeft (Nat.land (Nat.shiftRight r.q 4) 1) 2))
  let dbits := Nat.lor (Nat.land (Nat.shiftRight r.d 2) 1)
    (Nat.shiftLeft (Nat.land (Nat.shiftRight r.d 4) 1) 1)
  let tbits := Nat.land (Nat.shiftRight r.tags 1) 15
  have hqb_lt : qbits < 8 := by
    change ((r.q >>> 2 &&& 1) ||| (((r.q >>> 3 &&& 1) <<< 1) ||| ((r.q >>> 4 &&& 1) <<< 2))) < 8
    have a0 : r.q >>> 2 &&& 1 ≤ 1 := Nat.and_le_right
    have a1 : r.q >>> 3 &&& 1 ≤ 1 := Nat.and_le_right
    have a2 : r.q >>> 4 &&& 1 ≤ 1 := Nat.and_le_right
    have haux : ∀ x y z : Nat, x ≤ 1 → y ≤ 1 → z ≤ 1 → (x ||| ((y <<< 1) ||| (z <<< 2))) < 8 := by
      intro x y z hx hy hz
      rcases (by omega : x = 0 ∨ x = 1) with rfl | rfl <;>
      rcases (by omega : y = 0 ∨ y = 1) with rfl | rfl <;>
      rcases (by omega : z = 0 ∨ z = 1) with rfl | rfl <;> decide
    exact haux _ _ _ a0 a1 a2
  have hdb_lt : dbits < 4 := by
    change ((r.d >>> 2 &&& 1) ||| ((r.d >>> 4 &&& 1) <<< 1)) < 4
    have a0 : r.d >>> 2 &&& 1 ≤ 1 := Nat.and_le_right
    have a1 : r.d >>> 4 &&& 1 ≤ 1 := Nat.and_le_right
    have haux : ∀ x y : Nat, x ≤ 1 → y ≤ 1 → (x ||| (y <<< 1)) < 4 := by
      intro x y hx hy
      rcases (by omega : x = 0 ∨ x = 1) with rfl | rfl <;>
      rcases (by omega : y = 0 ∨ y = 1) with rfl | rfl <;> decide
    exact haux _ _ a0 a1
  have htb_lt : tbits < 16 := by
    change (r.tags >>> 1 &&& 15) < 16
    have : r.tags >>> 1 &&& 15 ≤ 15 := Nat.and_le_right
    omega
  let dt := Nat.lor (Nat.shiftLeft dbits 4) tbits
  have hdt_lt : dt < 64 := by
    change (dbits <<< 4 ||| tbits) < 2 ^ 6
    exact Nat.or_lt_two_pow (by rw [Nat.shiftLeft_eq]; omega) (by omega)
  let qdt := Nat.lor (Nat.shiftLeft qbits 6) dt
  have hqdt_lt : qdt < 512 := by
    change (qbits <<< 6 ||| dt) < 2 ^ 9
    exact Nat.or_lt_two_pow (by rw [Nat.shiftLeft_eq]; omega) (by omega)
  have lor_shl_land : ∀ (a b n : Nat), b < 2 ^ n → Nat.land (Nat.lor (Nat.shiftLeft a n) b) (2 ^ n - 1) = b := by
    intro a b n hb
    apply Nat.eq_of_testBit_eq; intro k
    change (((a <<< n) ||| b) &&& (2 ^ n - 1)).testBit k = b.testBit k
    rw [Nat.testBit_and, Nat.testBit_or, Nat.testBit_shiftLeft, Nat.testBit_two_pow_sub_one]
    by_cases hk : k < n
    · simp [hk, show ¬ n ≤ k by omega]
    · have hle : 2 ^ n ≤ 2 ^ k := Nat.pow_le_pow_right (by omega) (by omega)
      simp [hk, Nat.testBit_lt_two_pow (lt_of_lt_of_le hb hle)]
  have lor_shl_shr : ∀ (a b n : Nat), b < 2 ^ n → Nat.shiftRight (Nat.lor (Nat.shiftLeft a n) b) n = a := by
    intro a b n hb
    apply Nat.eq_of_testBit_eq; intro k
    change (((a <<< n) ||| b) >>> n).testBit k = a.testBit k
    rw [Nat.testBit_shiftRight, Nat.testBit_or, Nat.testBit_shiftLeft]
    have hge : n ≤ n + k := by omega
    have hlt : b.testBit (n + k) = false :=
      Nat.testBit_lt_two_pow (lt_of_lt_of_le hb (Nat.pow_le_pow_right (by omega) hge))
    simp [hge, hlt]
  have e_qdt : Nat.land r.key 511 = qdt := by
    unfold Rec.key; exact lor_shl_land _ qdt 9 hqdt_lt
  have e_k1 : Nat.shiftRight r.key 9 =
      Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft
        (Nat.lor (Nat.shiftLeft (Nat.shiftRight r.h0 1) 4) (colKey r.b1 r.h1)) 17)
        (colKey r.b2 r.h2)) 17) (colKey r.b3 r.h3)) 17) (colKey r.b4 r.h4) := by
    unfold Rec.key; exact lor_shl_shr _ qdt 9 hqdt_lt
  have e_c4 : Nat.land (Nat.shiftRight r.key 9) 131071 = colKey r.b4 r.h4 := by
    rw [e_k1]; exact lor_shl_land _ _ 17 hc4_lt
  have e_k2 : Nat.shiftRight (Nat.shiftRight r.key 9) 17 =
      Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft
        (Nat.lor (Nat.shiftLeft (Nat.shiftRight r.h0 1) 4) (colKey r.b1 r.h1)) 17)
        (colKey r.b2 r.h2)) 17) (colKey r.b3 r.h3) := by
    rw [e_k1]; exact lor_shl_shr _ _ 17 hc4_lt
  have e_c3 : Nat.land (Nat.shiftRight (Nat.shiftRight r.key 9) 17) 131071 = colKey r.b3 r.h3 := by
    rw [e_k2]; exact lor_shl_land _ _ 17 hc3_lt
  have e_k3 : Nat.shiftRight (Nat.shiftRight (Nat.shiftRight r.key 9) 17) 17 =
      Nat.lor (Nat.shiftLeft
        (Nat.lor (Nat.shiftLeft (Nat.shiftRight r.h0 1) 4) (colKey r.b1 r.h1)) 17)
        (colKey r.b2 r.h2) := by
    rw [e_k2]; exact lor_shl_shr _ _ 17 hc3_lt
  have e_c2 : Nat.land (Nat.shiftRight (Nat.shiftRight (Nat.shiftRight r.key 9) 17) 17) 131071 = colKey r.b2 r.h2 := by
    rw [e_k3]; exact lor_shl_land _ _ 17 hc2_lt
  have e_k4 : Nat.shiftRight (Nat.shiftRight (Nat.shiftRight (Nat.shiftRight r.key 9) 17) 17) 17 =
      Nat.lor (Nat.shiftLeft (Nat.shiftRight r.h0 1) 4) (colKey r.b1 r.h1) := by
    rw [e_k3]; exact lor_shl_shr _ _ 17 hc2_lt
  have e_c1 : Nat.land (Nat.shiftRight (Nat.shiftRight (Nat.shiftRight (Nat.shiftRight r.key 9) 17) 17) 17) 15 = colKey r.b1 r.h1 := by
    rw [e_k4]; exact lor_shl_land _ _ 4 hc1_lt
  have e_h0h : Nat.shiftRight (Nat.shiftRight (Nat.shiftRight (Nat.shiftRight (Nat.shiftRight r.key 9) 17) 17) 17) 4 = Nat.shiftRight r.h0 1 := by
    rw [e_k4]; exact lor_shl_shr _ _ 4 hc1_lt
  have e_h0 : Nat.shiftLeft (Nat.shiftRight r.h0 1) 1 = r.h0 := by
    change (r.h0 >>> 1) <<< 1 = r.h0
    rw [Nat.shiftRight_eq_div_pow, Nat.shiftLeft_eq]; omega
  have e_qbits : Nat.shiftRight qdt 6 = qbits := lor_shl_shr qbits dt 6 hdt_lt
  have e_dbits : Nat.land (Nat.shiftRight qdt 4) 3 = dbits := by
    apply Nat.eq_of_testBit_eq; intro k
    change ((((qbits <<< 6) ||| ((dbits <<< 4) ||| tbits)) >>> 4) &&& 3).testBit k = dbits.testBit k
    rw [Nat.testBit_and, Nat.testBit_shiftRight, Nat.testBit_or, Nat.testBit_or,
      Nat.testBit_shiftLeft, Nat.testBit_shiftLeft]
    by_cases hk : k < 2
    · have ht0 : tbits.testBit (4 + k) = false :=
        Nat.testBit_lt_two_pow (lt_of_lt_of_le (by omega : tbits < 2 ^ 4) (Nat.pow_le_pow_right (by omega : 0 < 2) (by omega)))
      have h3 : (3 : Nat).testBit k = true := by match k with | 0 | 1 => decide | _ + 2 => omega
      simp [hk, ht0, h3, show ¬ 6 ≤ 4 + k by omega]
    · have h3 : (3 : Nat).testBit k = false :=
        Nat.testBit_lt_two_pow (lt_of_lt_of_le (by omega : 3 < 2 ^ 2) (Nat.pow_le_pow_right (by omega : 0 < 2) (by omega)))
      have hd0 : dbits.testBit k = false :=
        Nat.testBit_lt_two_pow (lt_of_lt_of_le (by omega : dbits < 2 ^ 2) (Nat.pow_le_pow_right (by omega : 0 < 2) (by omega)))
      simp [h3, hd0]
  have e_tbits : Nat.land qdt 15 = tbits := by
    apply Nat.eq_of_testBit_eq; intro k
    change (((qbits <<< 6) ||| ((dbits <<< 4) ||| tbits)) &&& 15).testBit k = tbits.testBit k
    rw [Nat.testBit_and, Nat.testBit_or, Nat.testBit_or, Nat.testBit_shiftLeft, Nat.testBit_shiftLeft]
    by_cases hk : k < 4
    · have h15 : (15 : Nat).testBit k = true := by match k with | 0 | 1 | 2 | 3 => decide | _ + 4 => omega
      simp [h15, show ¬ 6 ≤ k by omega, show ¬ 4 ≤ k by omega]
    · have h15 : (15 : Nat).testBit k = false :=
        Nat.testBit_lt_two_pow (lt_of_lt_of_le (by omega : 15 < 2 ^ 4) (Nat.pow_le_pow_right (by omega : 0 < 2) (by omega)))
      have ht0 : tbits.testBit k = false :=
        Nat.testBit_lt_two_pow (lt_of_lt_of_le (by omega : tbits < 2 ^ 4) (Nat.pow_le_pow_right (by omega : 0 < 2) (by omega)))
      simp [h15, ht0]
  have e_q : Nat.lor (Nat.shiftLeft (Nat.land qbits 1) 2)
      (Nat.lor (Nat.shiftLeft (Nat.land (Nat.shiftRight qbits 1) 1) 3)
               (Nat.shiftLeft (Nat.land (Nat.shiftRight qbits 2) 1) 4)) = r.q := by
    apply Nat.eq_of_testBit_eq; intro k
    change (((qbits &&& 1) <<< 2) ||| (((qbits >>> 1 &&& 1) <<< 3) ||| ((qbits >>> 2 &&& 1) <<< 4))).testBit k = r.q.testBit k
    have hq_tb : ∀ m : Nat, qbits.testBit m =
        ((r.q.testBit 2 && decide (m = 0)) || ((r.q.testBit 3 && decide (m = 1)) || (r.q.testBit 4 && decide (m = 2)))) := by
      intro m
      change ((r.q >>> 2 &&& 1) ||| (((r.q >>> 3 &&& 1) <<< 1) ||| ((r.q >>> 4 &&& 1) <<< 2))).testBit m = _
      simp only [Nat.testBit_or, Nat.testBit_shiftLeft, Nat.testBit_and, Nat.testBit_shiftRight, testBit_one]
      match m with
      | 0 | 1 | 2 => simp
      | m + 3 => simp
    by_cases hk : k = 2 ∨ k = 3 ∨ k = 4
    · rcases hk with rfl | rfl | rfl <;>
        (simp only [Nat.testBit_or, Nat.testBit_shiftLeft, Nat.testBit_and, Nat.testBit_shiftRight, testBit_one, hq_tb]; simp)
    · have hrf : r.q.testBit k = false := by
        cases h' : r.q.testBit k
        · rfl
        · exact absurd (hq k h') hk
      rw [hrf]
      simp only [Nat.testBit_or, Nat.testBit_shiftLeft, Nat.testBit_and, Nat.testBit_shiftRight, testBit_one]
      match k with
      | 0 | 1 => simp
      | 2 | 3 | 4 => omega
      | k + 5 => simp
  have e_d : Nat.lor (Nat.shiftLeft (Nat.land dbits 1) 2)
      (Nat.shiftLeft (Nat.land (Nat.shiftRight dbits 1) 1) 4) = r.d := by
    apply Nat.eq_of_testBit_eq; intro k
    change (((dbits &&& 1) <<< 2) ||| ((dbits >>> 1 &&& 1) <<< 4)).testBit k = r.d.testBit k
    have hd_tb : ∀ m : Nat, dbits.testBit m =
        ((r.d.testBit 2 && decide (m = 0)) || (r.d.testBit 4 && decide (m = 1))) := by
      intro m
      change ((r.d >>> 2 &&& 1) ||| ((r.d >>> 4 &&& 1) <<< 1)).testBit m = _
      simp only [Nat.testBit_or, Nat.testBit_shiftLeft, Nat.testBit_and, Nat.testBit_shiftRight, testBit_one]
      match m with
      | 0 | 1 => simp
      | m + 2 => simp
    by_cases hk : k = 2 ∨ k = 4
    · rcases hk with rfl | rfl <;>
        (simp only [Nat.testBit_or, Nat.testBit_shiftLeft, Nat.testBit_and, Nat.testBit_shiftRight, testBit_one, hd_tb]; simp)
    · have hrf : r.d.testBit k = false := by
        cases h' : r.d.testBit k
        · rfl
        · exact absurd (hd k h') hk
      rw [hrf]
      simp only [Nat.testBit_or, Nat.testBit_shiftLeft, Nat.testBit_and, Nat.testBit_shiftRight, testBit_one]
      match k with
      | 0 | 1 | 3 => simp
      | 2 | 4 => omega
      | k + 5 => simp
  have e_tags : Nat.shiftLeft tbits 1 = r.tags := by
    apply Nat.eq_of_testBit_eq; intro k
    change (((r.tags >>> 1) &&& 15) <<< 1).testBit k = r.tags.testBit k
    rw [Nat.testBit_shiftLeft]
    match k with
    | 0 =>
      have h0f : r.tags.testBit 0 = false := by
        cases h' : r.tags.testBit 0; rfl; have := ht 0 h'; omega
      rw [h0f]; simp
    | 1 | 2 | 3 | 4 =>
      simp only [Nat.testBit_and, Nat.testBit_shiftRight, show (15 : Nat).testBit 0 = true by decide,
        show (15 : Nat).testBit 1 = true by decide, show (15 : Nat).testBit 2 = true by decide,
        show (15 : Nat).testBit 3 = true by decide]; simp
    | k + 5 =>
      have h15 : (15 : Nat).testBit (k + 4) = false :=
        Nat.testBit_lt_two_pow (lt_of_lt_of_le (by omega : 15 < 2 ^ 4) (Nat.pow_le_pow_right (by omega) (by omega)))
      have hrf : r.tags.testBit (k + 5) = false := by
        cases h' : r.tags.testBit (k + 5); rfl; have := ht (k + 5) h'; omega
      rw [hrf]; simp [Nat.testBit_and, h15]
  unfold decodeKey
  simp only [force_eq]
  rw [e_qdt, e_c4, e_c3, e_c2, e_c1, e_h0h, e_h0, e_qbits, e_dbits, e_tbits, e_q, e_d, e_tags]
  rw [colHeight16_colKey (by omega) hb1, colHeight16_colKey hh2 hb2,
      colHeight16_colKey hh3 hb3, colHeight16_colKey hh4 hb4]
  have sub_ck : ∀ b h, Nat.sub (colKey b h) (lowBits h) = b := fun b h => by
    unfold colKey; change (lowBits h + b) - lowBits h = b; omega
  rw [sub_ck, sub_ck, sub_ck, sub_ck, ← hb0]

/-! ## Line projection & `CfgSpec` finite geometry certificate -/

theorem cfg_low_1 (cfg : Cfg) : cfg.low 1 = cfg.N - 3 := rfl

/-- Project one cell `(i, r)` of a non-vertical line at gap `D` for White-line checks. -/
def projCellW (cfg : Cfg) (D i r : Nat) : Nat × Bool × Bool :=
  let wallLen := cfg.low 1 + D
  if i == 1 && r < wallLen then
    let isWhite := r + 1 < wallLen && r % 2 == 0
    (0, isWhite, r == 0)
  else if (i == 0 && 6 ≤ r) || (cfg.stretch && 2 ≤ i && cfg.K i ≤ r && r < cfg.K i + D) then
    (0, true, false)
  else
    let y := if i == 1 || (cfg.stretch && 2 ≤ i && cfg.K i + D ≤ r) then r - D else r
    (1 <<< (17 * i + y), true, false)

/-- Project a non-vertical 4-cell line `(x, y) + j*(1, dy)` (`0 ≤ y + j*dy < cfg.N + D`) for White. -/
def projLineW (cfg : Cfg) (D x : Nat) (y dy : Int) : Nat × Bool × Bool :=
  let step (j : Nat) (acc : Nat × Bool × Bool) : Nat × Bool × Bool :=
    let r := (y + (j : Int) * dy).toNat
    let (bm, mw, e0) := projCellW cfg D (x + j) r
    (acc.1 ||| bm, acc.2.1 && mw, acc.2.2 || e0)
  step 3 (step 2 (step 1 (step 0 (0, true, false))))

def lineInBounds (H x : Nat) (y dy : Int) : Bool :=
  let ok (j : Nat) : Bool :=
    let r := y + (j : Int) * dy
    decide (x + j < 5 ∧ 0 ≤ r ∧ r < (H : Int))
  ok 0 && ok 1 && ok 2 && ok 3

def checkWAtD (cfg : Cfg) (D : Nat) : Bool :=
  let H := cfg.N + D
  ([0, 1] : List Nat).all fun x =>
    ([0, 1, -1] : List Int).all fun dy =>
      (List.range H).all fun y =>
        if !lineInBounds H x (y : Int) dy then true
        else
          let (m, mayW, e0) := projLineW cfg D x (y : Int) dy
          if !mayW || m == 0 then true
          else if e0 then cfg.W0.contains m else cfg.W1.contains m

/-- Project a cell `(i, r)` for a static Black line (`TL`). -/
def projCellB (cfg : Cfg) (D i r : Nat) : Option Nat :=
  let wallLen := cfg.low 1 + D
  if i == 1 && r < wallLen then
    if r % 2 == 1 || r + 1 == wallLen then some 0 else none
  else if (i == 0 && 6 ≤ r) || (cfg.stretch && 2 ≤ i && cfg.K i ≤ r && r < cfg.K i + D) then
    none
  else
    let y := if i == 1 || (cfg.stretch && 2 ≤ i && cfg.K i + D ≤ r) then r - D else r
    some (1 <<< (17 * i + y))

def checkTLEntry (cfg : Cfg) (e : Nat × Nat × Nat × Int × Bool) : Bool :=
  let (m, x0, y0, dy, isTop) := e
  (x0 == 0 || x0 == 1) && (dy == 0 || dy == 1 || dy == -1) &&
  let splitOK : Bool :=
    ([0, 1, 2, 3] : List Nat).all fun j =>
      let xi := x0 + j
      let yi : Int := (y0 : Int) + (j : Int) * dy
      decide (0 ≤ yi ∧ yi < (cfg.N : Int)) &&
      if !cfg.stretch then true
      else if !isTop then
        if xi == 0 then decide (yi < 6)
        else if xi == 1 then decide (yi < (cfg.low 1 : Int))
        else decide (yi < (cfg.K xi : Int))
      else
        if xi == 0 then false
        else if xi == 1 then decide (0 ≤ yi)
        else decide ((cfg.K xi : Int) ≤ yi)
  let maskAt0 : Option Nat :=
    ([0, 1, 2, 3] : List Nat).foldl (fun acc j =>
      match acc with
      | none => none
      | some cur =>
        let xi := x0 + j
        let yi := ((y0 : Int) + (j : Int) * dy).toNat
        match projCellB cfg 0 xi yi with
        | none => none
        | some bm => some (cur ||| bm)) (some 0)
  splitOK && (maskAt0 == some m)

def validVertBMasks (cfg : Cfg) : List Nat :=
  let std :=
    ([0, 1, 2, 3, 4] : List Nat).flatMap fun i =>
      (List.range cfg.N).filterMap fun r =>
        if cfg.low i ≤ r && r + 3 < cfg.low i + cfg.size i &&
           !(cfg.stretch && 2 ≤ i && r < cfg.K i && cfg.K i ≤ r + 3) then
          some (15 <<< (17 * i + r))
        else none
  ((1 <<< (17 + cfg.N - 3)) ||| (1 <<< (17 + cfg.N - 2))) :: std

def mkCellsMask (cfg : Cfg) (i : Nat) : Nat :=
  (List.range (cfg.size i)).foldl (fun acc h => acc ||| (1 <<< (17 * i + cfg.low i + h))) 0

def mkEvenMask (cfg : Cfg) (i : Nat) : Nat :=
  (List.range (cfg.size i)).foldl (fun acc h =>
    let r := cfg.low i + h
    if r % 2 == 0 then acc ||| (1 <<< (17 * i + r)) else acc) 0

def checkCfgSpec (cfg : Cfg) : Bool :=
  (if cfg.stretch then cfg.N == 16 else cfg.N == 14) &&
  (cfg.nTL == cfg.TL.length) &&
  (cfg.nB == cfg.B.length) &&
  (cfg.allMask == (1 <<< 85) - 1) &&
  (cfg.floorMask == ((1 <<< 0) ||| (1 <<< 34) ||| (1 <<< 51) ||| (1 <<< 68))) &&
  (cfg.nonFirstMask == (cfg.allMask ^^^ (if cfg.stretch then ((1 <<< 41) ||| (1 <<< 59) ||| (1 <<< 75)) else 0))) &&
  ([0, 1, 2, 3, 4] : List Nat).all (fun i =>
    cfg.cellsM i == mkCellsMask cfg i &&
    cfg.evenM i == mkEvenMask cfg i &&
    cfg.oddM i == (cfg.cellsM i ^^^ cfg.evenM i)) &&
  ([0, 1, 2, 3, 4] : List Nat).all (fun i =>
    (List.range (cfg.size i)).all (fun h =>
      let bit := 1 <<< (cfg.colOff i + h)
      cfg.W0.all (fun m => (m &&& bit == 0) || (cfg.wAt0 i h).contains m) &&
      cfg.W1.all (fun m => (m &&& bit == 0) || (cfg.wAt1 i h).contains m))) &&
  (if cfg.stretch then [0, 2, 4, 6, 8] else [0]).all (checkWAtD cfg) &&
  cfg.TL.all (checkTLEntry cfg) &&
  (let vms := validVertBMasks cfg
   let tlms := cfg.TL.map (fun e => e.1)
   cfg.B.all (fun m => tlms.contains m || vms.contains m))

/-! ## `D ≥ 8` stability for `projLineW` -/

theorem projCellW_low_eq8 {cfg : Cfg} (hst : cfg.stretch = true) (hN : cfg.N = 16)
    {D i r : Nat} (hD : 8 ≤ D) (hr : r ≤ 10) :
    projCellW cfg D i r = projCellW cfg 8 i r := by
  unfold projCellW
  rw [cfg_low_1, hN]
  unfold Cfg.K
  simp only [hst]
  have hrltD : r < 16 - 3 + D := by omega
  have hrlt8 : r < 16 - 3 + 8 := by omega
  have hr1D : r + 1 < 16 - 3 + D := by omega
  have hr18 : r + 1 < 16 - 3 + 8 := by omega
  match i with
  | 0 => simp
  | 1 => simp [hrltD, hrlt8, hr1D, hr18]
  | 2 =>
    have hltD : r < 7 + D := by omega
    have hlt8 : r < 7 + 8 := by omega
    have hgeD : ¬ 7 + D ≤ r := by omega
    have hge8 : ¬ 7 + 8 ≤ r := by omega
    simp [hltD, hlt8, hgeD, hge8]
  | 3 =>
    have hltD : r < 8 + D := by omega
    have hlt8 : r < 8 + 8 := by omega
    have hgeD : ¬ 8 + D ≤ r := by omega
    have hge8 : ¬ 8 + 8 ≤ r := by omega
    simp [hltD, hlt8, hgeD, hge8]
  | k + 4 =>
    have hltD : r < 7 + D := by omega
    have hlt8 : r < 7 + 8 := by omega
    have hgeD : ¬ 7 + D ≤ r := by omega
    have hge8 : ¬ 7 + 8 ≤ r := by omega
    simp [hltD, hlt8, hgeD, hge8]

theorem projCellW_high_eq8 {cfg : Cfg} (hst : cfg.stretch = true) (hN : cfg.N = 16)
    {D i r : Nat} (hD : 8 ≤ D) (hDe : D % 2 = 0) (hr : 4 + D ≤ r) :
    projCellW cfg D i r = projCellW cfg 8 i (r - (D - 8)) := by
  unfold projCellW
  rw [cfg_low_1, hN]
  unfold Cfg.K
  simp only [hst]
  set r' := r - (D - 8)
  have hr'_def : r' + (D - 8) = r := by omega
  have hr'_ge12 : 12 ≤ r' := by omega
  have hpar : r % 2 = r' % 2 := by omega
  have hne0 : r ≠ 0 := by omega
  have hne0' : r' ≠ 0 := by omega
  have hsubD : r - D = r' - 8 := by omega
  match i with
  | 0 =>
    have h6 : 6 ≤ r := by omega
    have h6' : 6 ≤ r' := by omega
    simp [h6, h6']
  | 1 =>
    have hlt_iff : (r < 16 - 3 + D) ↔ (r' < 16 - 3 + 8) := by omega
    have hlt1_iff : (r + 1 < 16 - 3 + D) ↔ (r' + 1 < 16 - 3 + 8) := by omega
    by_cases hlt : r < 16 - 3 + D
    · have hlt' : r' < 16 - 3 + 8 := hlt_iff.mp hlt
      have hb0 : (r == 0) = false := beq_eq_false_iff_ne.mpr hne0
      have hb0' : (r' == 0) = false := beq_eq_false_iff_ne.mpr hne0'
      simp only [beq_self_eq_true, Bool.true_and, decide_eq_true hlt, decide_eq_true hlt',
        ite_true, hb0, hb0', hpar, hlt1_iff]
    · have hlt' : ¬ r' < 16 - 3 + 8 := fun h => hlt (hlt_iff.mpr h)
      simp [hlt, hlt', hsubD]
  | 2 =>
    have hgeK : 7 ≤ r := by omega
    have hgeK' : 7 ≤ r' := by omega
    by_cases hgap : r < 7 + D
    · have hgap' : r' < 7 + 8 := by omega
      simp [hgeK, hgeK', hgap, hgap']
    · have hgap' : ¬ r' < 7 + 8 := by omega
      have htop : 7 + D ≤ r := by omega
      have htop' : 7 + 8 ≤ r' := by omega
      simp [hgeK, hgeK', hgap, hgap', htop, htop', hsubD]
  | 3 =>
    have hgeK : 8 ≤ r := by omega
    have hgeK' : 8 ≤ r' := by omega
    by_cases hgap : r < 8 + D
    · have hgap' : r' < 8 + 8 := by omega
      simp [hgeK, hgeK', hgap, hgap']
    · have hgap' : ¬ r' < 8 + 8 := by omega
      have htop : 8 + D ≤ r := by omega
      have htop' : 8 + 8 ≤ r' := by omega
      simp [hgeK, hgeK', hgap, hgap', htop, htop', hsubD]
  | k + 4 =>
    have hgeK : 7 ≤ r := by omega
    have hgeK' : 7 ≤ r' := by omega
    by_cases hgap : r < 7 + D
    · have hgap' : r' < 7 + 8 := by omega
      simp [hgeK, hgeK', hgap, hgap']
    · have hgap' : ¬ r' < 7 + 8 := by omega
      have htop : 7 + D ≤ r := by omega
      have htop' : 7 + 8 ≤ r' := by omega
      simp [hgeK, hgeK', hgap, hgap', htop, htop', hsubD]

theorem projLineW_in_W {cfg : Cfg} (hspec : checkCfgSpec cfg = true)
    {D : Nat} (hDe : D % 2 = 0) (hDfix : cfg.stretch = false → D = 0)
    {x : Nat} (hx : x = 0 ∨ x = 1) {y dy : Int} (hdy : dy ∈ ([0, 1, -1] : List Int))
    (hin : ∀ j : Fin 4, 0 ≤ y + (j : Int) * dy ∧ y + (j : Int) * dy < ((cfg.N + D : Nat) : Int))
    (hanchor : (∃ ja : Fin 4, y + (ja : Int) * dy ≤ 7) ∨ (∃ ja : Fin 4, ((7 + D : Nat) : Int) ≤ y + (ja : Int) * dy)) :
    let res := projLineW cfg D x y dy
    res.2.1 = true → res.1 ≠ 0 →
      (res.2.2 = true → res.1 ∈ cfg.W0) ∧ (res.2.2 = false → res.1 ∈ cfg.W1) := by
  unfold checkCfgSpec at hspec
  simp only [Bool.and_eq_true, beq_iff_eq] at hspec
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hN_b, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, hW_all⟩, _⟩, _⟩ := hspec
  have useCheckD : ∀ (D0 : Nat), D0 ∈ (if cfg.stretch then [0, 2, 4, 6, 8] else [0]) →
      ∀ (y0 : Int), (∀ j : Fin 4, 0 ≤ y0 + (j : Int) * dy ∧ y0 + (j : Int) * dy < ((cfg.N + D0 : Nat) : Int)) →
      (projLineW cfg D0 x y0 dy).2.1 = true → (projLineW cfg D0 x y0 dy).1 ≠ 0 →
        ((projLineW cfg D0 x y0 dy).2.2 = true → (projLineW cfg D0 x y0 dy).1 ∈ cfg.W0) ∧
        ((projLineW cfg D0 x y0 dy).2.2 = false → (projLineW cfg D0 x y0 dy).1 ∈ cfg.W1) := by
    intro D0 hD0 y0 hin0 hmw hnz
    have hchk := List.all_eq_true.mp hW_all D0 hD0
    unfold checkWAtD at hchk
    have hx_mem : x ∈ ([0, 1] : List Nat) := by rcases hx with rfl | rfl <;> decide
    have h1 := List.all_eq_true.mp hchk x hx_mem
    have h2 := List.all_eq_true.mp h1 dy hdy
    have hy0_bounds := hin0 0
    simp only [Fin.val_zero, Nat.cast_zero, zero_mul, add_zero] at hy0_bounds
    have hy0_nat : y0.toNat ∈ List.range (cfg.N + D0) := List.mem_range.mpr (by omega)
    have h3 := List.all_eq_true.mp h2 y0.toNat hy0_nat
    have hy0_eq : (y0.toNat : Int) = y0 := Int.toNat_of_nonneg hy0_bounds.1
    rw [hy0_eq] at h3
    have hlib : lineInBounds (cfg.N + D0) x y0 dy = true := by
      unfold lineInBounds
      have h0 := hin0 0; have h1' := hin0 1; have h2' := hin0 2; have h3' := hin0 3
      have v3 : ((3 : Fin 4).val : Int) = 3 := rfl
      simp only [Fin.val_zero, Fin.val_one, Fin.val_two] at h0 h1' h2'
      rw [v3] at h3'
      have hx0 : x + 0 < 5 := by rcases hx with rfl | rfl <;> decide
      have hx1 : x + 1 < 5 := by rcases hx with rfl | rfl <;> decide
      have hx2 : x + 2 < 5 := by rcases hx with rfl | rfl <;> decide
      have hx3 : x + 3 < 5 := by rcases hx with rfl | rfl <;> decide
      simp only [Bool.and_eq_true, decide_eq_true_eq]
      exact ⟨⟨⟨⟨hx0, h0.1, h0.2⟩, ⟨hx1, h1'.1, h1'.2⟩⟩,
              ⟨hx2, h2'.1, h2'.2⟩⟩, ⟨hx3, h3'.1, h3'.2⟩⟩
    rw [hlib] at h3
    have hcond : (!(projLineW cfg D0 x y0 dy).2.1 || (projLineW cfg D0 x y0 dy).1 == 0) = false := by
      simp [hmw, hnz]
    dsimp only at h3
    rw [hcond] at h3
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h3
    constructor
    · intro he0; rw [he0] at h3; exact List.contains_iff_mem.mp h3
    · intro he0; rw [he0] at h3; exact List.contains_iff_mem.mp h3
  cases hst : cfg.stretch
  · have hD0 : D = 0 := hDfix hst
    subst hD0
    exact useCheckD 0 (by simp [hst]) y hin
  · rw [hst] at hN_b
    simp only [ite_true, beq_iff_eq] at hN_b
    by_cases hDle : D ≤ 8
    · have hDmem : D ∈ (if cfg.stretch then [0, 2, 4, 6, 8] else [0]) := by
        rw [hst]; simp; omega
      exact useCheckD D hDmem y hin
    · have hD8 : 8 ≤ D := by omega
      have hdy_cases : dy = 0 ∨ dy = 1 ∨ dy = -1 := by
        simp only [List.mem_cons, List.mem_nil_iff, or_false] at hdy; exact hdy
      rcases hanchor with ⟨ja, hlow⟩ | ⟨ja, hhigh⟩
      · have hall_le10 : ∀ j : Fin 4, y + (j : Int) * dy ≤ 10 := by
          intro j; have := j.isLt; have := ja.isLt
          rcases hdy_cases with rfl | rfl | rfl <;> omega
        have hc : ∀ j : Nat, j < 4 → projCellW cfg D (x + j) (y + (j : Int) * dy).toNat =
            projCellW cfg 8 (x + j) (y + (j : Int) * dy).toNat := fun j hj => by
          have hle := hall_le10 ⟨j, hj⟩
          dsimp at hle
          exact projCellW_low_eq8 hst hN_b hD8 (by omega)
        have heq : projLineW cfg D x y dy = projLineW cfg 8 x y dy := by
          unfold projLineW; dsimp only
          rw [hc 0 (by omega), hc 1 (by omega), hc 2 (by omega), hc 3 (by omega)]
        have hin8 : ∀ j : Fin 4, 0 ≤ y + (j : Int) * dy ∧ y + (j : Int) * dy < ((cfg.N + 8 : Nat) : Int) := by
          intro j; exact ⟨(hin j).1, by have := hall_le10 j; omega⟩
        dsimp only; rw [heq]
        exact useCheckD 8 (by simp [hst]) y hin8
      · have hall_ge : ∀ j : Fin 4, ((4 + D : Nat) : Int) ≤ y + (j : Int) * dy := by
          intro j; have := j.isLt; have := ja.isLt
          rcases hdy_cases with rfl | rfl | rfl <;> omega
        set y' : Int := y - ((D - 8 : Nat) : Int)
        have hc : ∀ j : Nat, j < 4 → projCellW cfg D (x + j) (y + (j : Int) * dy).toNat =
            projCellW cfg 8 (x + j) (y' + (j : Int) * dy).toNat := by
          intro j hj
          have hge := hall_ge ⟨j, hj⟩
          dsimp at hge
          have hsub : (y + (j : Int) * dy).toNat - (D - 8) = (y' + (j : Int) * dy).toNat := by omega
          rw [projCellW_high_eq8 hst hN_b hD8 hDe (by omega), hsub]
        have heq : projLineW cfg D x y dy = projLineW cfg 8 x y' dy := by
          unfold projLineW; dsimp only
          rw [hc 0 (by omega), hc 1 (by omega), hc 2 (by omega), hc 3 (by omega)]
        have hin8 : ∀ j : Fin 4, 0 ≤ y' + (j : Int) * dy ∧ y' + (j : Int) * dy < ((cfg.N + 8 : Nat) : Int) := by
          intro j; have := hall_ge j; have := (hin j).2; omega
        dsimp only; rw [heq]
        exact useCheckD 8 (by simp [hst]) y' hin8

#print axioms projLineW_in_W
#print axioms decodeKey_recKey

end C4W5.Compact.SGZZero
