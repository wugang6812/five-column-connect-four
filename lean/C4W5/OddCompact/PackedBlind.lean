import C4W5.OddCompact.BlindRoof

/-!
# PackedBlind: 128-Bit `Nat`-Packed `BlkTree` Kernel for 5-Column Odd-Height Blind DAGs

Compact bit-packed checker and soundness proof for `D = 4, L = 5` blind certificates
targeting `C4W5.OddCompact.BlindBook4 tgt root` uniformly for both `.black` and `.white`.

Every opp-to-move DAG entry is packed into a single 128-bit `Nat` slot (64 entries per
`BlkTree` leaf):
- bits `0..79`: five 16-bit `ReplyCode`s (`r0..r4`), one per attacker move `0..4`,
- bits `80..94`: five 3-bit heights `h0..h4`,
- bits `96..124`: 29-bit attacker bitboard `a` (stride `6`, rows `0..4`).

The 28-bit defender bitboard `d` (rows `0..3`) is derived directly via
`deriveD h a = fillVis5 h ^^^ (a &&& visMask)` and checked by equality on `.ref` lookup.
Deduplicated forcing-threat `lineStep` continuations are stored in a 20-bit/slot auxiliary
`BlkTree`, decoded via pure native `Nat` bitwise arithmetic inside `decide +kernel`.

Kernel-verified via `decide +kernel`; uses only standard Lean foundational logic.
-/

namespace C4W5.OddCompact.PackedBlind
open Connect4 (Player opponent opponent_involutive)
open Connect4.NarrowBoards C4W5 C4W5.OddCompact

set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

/-! ### 1. Five-Column Heights & 30-Bit `Nat` Bitboard Representation (Stride `6`) -/

structure H5 where
  h0 : Nat
  h1 : Nat
  h2 : Nat
  h3 : Nat
  h4 : Nat

def H5.beq (x y : H5) : Bool :=
  x.h0 == y.h0 && x.h1 == y.h1 && x.h2 == y.h2 && x.h3 == y.h3 && x.h4 == y.h4

lemma H5.beq_eq_true (x y : H5) : x.beq y = true ↔ x = y := by
  cases x; cases y
  simp [H5.beq, and_assoc]

def H5.get (h : H5) : Nat → Nat
  | 0 => h.h0
  | 1 => h.h1
  | 2 => h.h2
  | 3 => h.h3
  | 4 => h.h4
  | _ => 0

def H5.bump (h : H5) : Nat → H5
  | 0 => { h with h0 := h.h0 + 1 }
  | 1 => { h with h1 := h.h1 + 1 }
  | 2 => { h with h2 := h.h2 + 1 }
  | 3 => { h with h3 := h.h3 + 1 }
  | 4 => { h with h4 := h.h4 + 1 }
  | _ => h

lemma H5.get_bump_eq (h : H5) (c : Fin 5) : (h.bump c.val).get c.val = h.get c.val + 1 := by
  fin_cases c <;> rfl

lemma H5.get_bump_ne (h : H5) (c u : Fin 5) (hne : u ≠ c) : (h.bump c.val).get u.val = h.get u.val := by
  fin_cases c <;> fin_cases u <;> first | exact absurd rfl hne | rfl

/-- Rows `0..3` in all 5 columns (stride `6`): `0x0F3CF3CF`. -/
def visMask : Nat := 0x0F3CF3CF

/-- Rows `1..3` in all 5 columns (stride `6`): `0x0E38E38E`. -/
def nonBotVis : Nat := 0x0E38E38E

def add5 (bb c r : Nat) : Nat := bb ||| (1 <<< (6 * c + r))

def addVis5 (bb c r : Nat) : Nat := if Nat.blt r 4 then add5 bb c r else bb

def isFull5 (h : H5) : Bool :=
  Nat.ble 5 h.h0 && Nat.ble 5 h.h1 && Nat.ble 5 h.h2 && Nat.ble 5 h.h3 && Nat.ble 5 h.h4

/-- Exact correspondence between a `Board 5` and `(h, d, a)`:
    `d` tracks defender stones in rows `0..3`; `a` tracks attacker stones in rows `0..4`. -/
structure Match5 (tgt : Player) (V : Board 5) (h : H5) (d a : Nat) : Prop where
  len : ∀ c : Fin 5, (V c).length = h.get c.val
  bound : ∀ c : Fin 5, h.get c.val ≤ 5
  dbit : ∀ k : Nat, d.testBit k = true ↔
    ∃ (c : Fin 5) (r : Nat), r < 4 ∧ k = 6 * c.val + r ∧ stone (V c) r = some tgt
  abit : ∀ k : Nat, a.testBit k = true ↔
    ∃ (c : Fin 5) (r : Nat), r < 5 ∧ k = 6 * c.val + r ∧ stone (V c) r = some (opponent tgt)

private lemma cell_inj {c1 c2 : Fin 5} {r1 r2 : Nat} (hr1 : r1 < 5) (hr2 : r2 < 5)
    (heq : 6 * c1.val + r1 = 6 * c2.val + r2) : c1 = c2 ∧ r1 = r2 := by
  have hc1 := c1.isLt; have hc2 := c2.isLt
  exact ⟨Fin.ext (by omega), by omega⟩

private lemma testBit_add5 (bb c r k : Nat) :
    (add5 bb c r).testBit k = true ↔ bb.testBit k = true ∨ k = 6 * c + r := by
  unfold add5
  rw [Nat.testBit_or, Bool.or_eq_true, Nat.testBit_shiftLeft]
  by_cases hle : 6 * c + r ≤ k
  · have he : k - (6 * c + r) = 0 ↔ k = 6 * c + r := by omega
    simp [hle, Nat.testBit_one_eq_true_iff_self_eq_zero, he]
  · have hne : k ≠ 6 * c + r := by omega
    simp [hle, hne]

private lemma land_ne_zero_of_testBit {x m k : Nat}
    (hx : x.testBit k = true) (hm : m.testBit k = true) : (x &&& m != 0) = true := by
  simp only [bne_iff_ne, ne_eq]
  intro h0
  have ht : (x &&& m).testBit k = true := by rw [Nat.testBit_and, hx, hm]; rfl
  rw [h0, Nat.zero_testBit] at ht; cases ht

private lemma land_eq_mask_of_forall {x m : Nat}
    (h : ∀ k, m.testBit k = true → x.testBit k = true) : ((x &&& m) == m) = true := by
  rw [beq_iff_eq]
  apply Nat.eq_of_testBit_eq
  intro k
  rw [Nat.testBit_and]
  cases hm : m.testBit k
  · simp
  · simp [h k hm]

private lemma testBit_of_land_ne_zero {x m : Nat} (h : (x &&& m != 0) = true) :
    ∃ k, x.testBit k = true ∧ m.testBit k = true := by
  simp only [bne_iff_ne, ne_eq] at h
  by_contra hall
  apply h
  apply Nat.eq_of_testBit_eq
  intro k
  rw [Nat.zero_testBit, Nat.testBit_and]
  cases hx : x.testBit k <;> cases hm : m.testBit k <;> simp_all

private lemma testBit_of_land_eq_mask {x m k : Nat}
    (h : ((x &&& m) == m) = true) (hm : m.testBit k = true) : x.testBit k = true := by
  rw [beq_iff_eq] at h
  have ht : (x &&& m).testBit k = true := by rw [h]; exact hm
  rw [Nat.testBit_and, Bool.and_eq_true] at ht
  exact ht.1

private lemma testBit_mono_addVis5 {d c r k : Nat} (hb : d.testBit k = true) :
    (addVis5 d c r).testBit k = true := by
  unfold addVis5
  split
  · rw [testBit_add5]; exact .inl hb
  · exact hb

private lemma land_ne_zero_mono {d c r m : Nat} (h : (d &&& m != 0) = true) :
    ((addVis5 d c r) &&& m != 0) = true := by
  obtain ⟨k, hd, hm⟩ := testBit_of_land_ne_zero h
  exact land_ne_zero_of_testBit (testBit_mono_addVis5 hd) hm

private lemma land_eq_mask_mono {d c r m : Nat} (h : ((d &&& m) == m) = true) :
    (((addVis5 d c r) &&& m) == m) = true :=
  land_eq_mask_of_forall fun _ hm => testBit_mono_addVis5 (testBit_of_land_eq_mask h hm)

private lemma stone_play_same_iff {col : List Player} {p : Player} {r : Nat} :
    stone (col ++ [p]) r = some p ↔ stone col r = some p ∨ r = col.length := by
  rw [stone_append]
  by_cases hlt : r < col.length
  · rw [ite_eq_left hlt]; constructor
    · intro h; exact .inl h
    · rintro (h | h); exact h; omega
  · rw [ite_eq_right hlt]
    by_cases heq : r = col.length
    · rw [ite_eq_left heq]; simp [heq]
    · rw [ite_eq_right heq]; simp [heq]
      intro hs; have := stone_bound _ _ _ hs; omega

private lemma stone_play_other_iff {col : List Player} {p q : Player} (hne : p ≠ q) {r : Nat} :
    stone (col ++ [p]) r = some q ↔ stone col r = some q := by
  rw [stone_append]
  by_cases hlt : r < col.length
  · rw [ite_eq_left hlt]
  · rw [ite_eq_right hlt]
    by_cases heq : r = col.length
    · rw [ite_eq_left heq]; constructor
      · intro h; exact (hne (Option.some.inj h)).elim
      · intro h; have := stone_bound _ _ _ h; omega
    · rw [ite_eq_right heq]; constructor
      · intro h; cases h
      · intro h; have := stone_bound _ _ _ h; omega

lemma Match5.empty (tgt : Player) : Match5 tgt (emptyBoard 5) ⟨0, 0, 0, 0, 0⟩ 0 0 := by
  refine ⟨fun c => by fin_cases c <;> rfl, fun c => by fin_cases c <;> decide, ?_, ?_⟩
  · intro k; simp only [Nat.zero_testBit, Bool.false_eq_true, false_iff]
    rintro ⟨c, r, _, _, hs⟩; have := stone_bound _ _ _ hs; simp [emptyBoard] at this
  · intro k; simp only [Nat.zero_testBit, Bool.false_eq_true, false_iff]
    rintro ⟨c, r, _, _, hs⟩; have := stone_bound _ _ _ hs; simp [emptyBoard] at this

lemma Match5.play_def {tgt : Player} {V : Board 5} {h : H5} {d a : Nat}
    (hm : Match5 tgt V h d a) (c : Fin 5) (hlt : h.get c.val < 5) :
    Match5 tgt (play V c tgt) (h.bump c.val) (addVis5 d c.val (h.get c.val)) a := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro u
    by_cases e : u = c
    · subst u; simp [play_eq, hm.len c, H5.get_bump_eq]
    · rw [play_ne _ _ _ _ e, H5.get_bump_ne h c u e]; exact hm.len u
  · intro u
    by_cases e : u = c
    · subst u; rw [H5.get_bump_eq]; omega
    · rw [H5.get_bump_ne h c u e]; exact hm.bound u
  · intro k
    unfold addVis5
    by_cases hr4 : h.get c.val < 4
    · have hbl : Nat.blt (h.get c.val) 4 = true := Nat.blt_eq.mpr hr4
      simp only [hbl, ↓reduceIte, testBit_add5, hm.dbit]
      constructor
      · rintro (⟨u, r, hr, hk, hs⟩ | rfl)
        · refine ⟨u, r, hr, hk, ?_⟩
          by_cases e : u = c
          · subst u; rw [play_eq, stone_play_same_iff]; exact .inl hs
          · rwa [play_ne _ _ _ _ e]
        · exact ⟨c, h.get c.val, hr4, rfl, by rw [play_eq, stone_play_same_iff, hm.len c]; exact .inr rfl⟩
      · rintro ⟨u, r, hr, hk, hs⟩
        by_cases e : u = c
        · subst u; rw [play_eq, stone_play_same_iff, hm.len c] at hs
          rcases hs with hs | rfl
          · exact .inl ⟨c, r, hr, hk, hs⟩
          · exact .inr hk
        · rw [play_ne _ _ _ _ e] at hs; exact .inl ⟨u, r, hr, hk, hs⟩
    · have hbl : Nat.blt (h.get c.val) 4 = false := by
        cases hb : Nat.blt (h.get c.val) 4
        · rfl
        · exact absurd (Nat.blt_eq.mp hb) hr4
      simp only [hbl, Bool.false_eq_true, ↓reduceIte, hm.dbit]
      constructor
      · rintro ⟨u, r, hr, hk, hs⟩
        refine ⟨u, r, hr, hk, ?_⟩
        by_cases e : u = c
        · subst u; rw [play_eq, stone_play_same_iff]; exact .inl hs
        · rwa [play_ne _ _ _ _ e]
      · rintro ⟨u, r, hr, hk, hs⟩
        by_cases e : u = c
        · subst u; rw [play_eq, stone_play_same_iff, hm.len c] at hs
          rcases hs with hs | heq
          · exact ⟨c, r, hr, hk, hs⟩
          · omega
        · rw [play_ne _ _ _ _ e] at hs; exact ⟨u, r, hr, hk, hs⟩
  · intro k
    rw [hm.abit]
    have hne : tgt ≠ opponent tgt := player_ne_opponent tgt
    constructor
    · rintro ⟨u, r, hr, hk, hs⟩
      refine ⟨u, r, hr, hk, ?_⟩
      by_cases e : u = c
      · subst u; rw [play_eq, stone_play_other_iff hne]; exact hs
      · rwa [play_ne _ _ _ _ e]
    · rintro ⟨u, r, hr, hk, hs⟩
      by_cases e : u = c
      · subst u; rw [play_eq, stone_play_other_iff hne] at hs; exact ⟨c, r, hr, hk, hs⟩
      · rw [play_ne _ _ _ _ e] at hs; exact ⟨u, r, hr, hk, hs⟩

lemma Match5.play_opp {tgt : Player} {V : Board 5} {h : H5} {d a : Nat}
    (hm : Match5 tgt V h d a) (c : Fin 5) (hlt : h.get c.val < 5) :
    Match5 tgt (play V c (opponent tgt)) (h.bump c.val) d (add5 a c.val (h.get c.val)) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro u
    by_cases e : u = c
    · subst u; simp [play_eq, hm.len c, H5.get_bump_eq]
    · rw [play_ne _ _ _ _ e, H5.get_bump_ne h c u e]; exact hm.len u
  · intro u
    by_cases e : u = c
    · subst u; rw [H5.get_bump_eq]; omega
    · rw [H5.get_bump_ne h c u e]; exact hm.bound u
  · intro k
    rw [hm.dbit]
    have hne : opponent tgt ≠ tgt := opponent_ne_player tgt
    constructor
    · rintro ⟨u, r, hr, hk, hs⟩
      refine ⟨u, r, hr, hk, ?_⟩
      by_cases e : u = c
      · subst u; rw [play_eq, stone_play_other_iff hne]; exact hs
      · rwa [play_ne _ _ _ _ e]
    · rintro ⟨u, r, hr, hk, hs⟩
      by_cases e : u = c
      · subst u; rw [play_eq, stone_play_other_iff hne] at hs; exact ⟨c, r, hr, hk, hs⟩
      · rw [play_ne _ _ _ _ e] at hs; exact ⟨u, r, hr, hk, hs⟩
  · intro k
    rw [testBit_add5, hm.abit]
    constructor
    · rintro (⟨u, r, hr, hk, hs⟩ | rfl)
      · refine ⟨u, r, hr, hk, ?_⟩
        by_cases e : u = c
        · subst u; rw [play_eq, stone_play_same_iff]; exact .inl hs
        · rwa [play_ne _ _ _ _ e]
      · exact ⟨c, h.get c.val, hlt, rfl, by rw [play_eq, stone_play_same_iff, hm.len c]; exact .inr rfl⟩
    · rintro ⟨u, r, hr, hk, hs⟩
      by_cases e : u = c
      · subst u; rw [play_eq, stone_play_same_iff, hm.len c] at hs
        rcases hs with hs | rfl
        · exact .inl ⟨c, r, hr, hk, hs⟩
        · exact .inr hk
      · rw [play_ne _ _ _ _ e] at hs; exact .inl ⟨u, r, hr, hk, hs⟩

lemma Match5.dbit_cell {tgt : Player} {V : Board 5} {h : H5} {d a : Nat}
    (hm : Match5 tgt V h d a) (c : Fin 5) {r : Nat} (hr : r < 4) :
    d.testBit (6 * c.val + r) = true ↔ stone (V c) r = some tgt := by
  rw [hm.dbit]
  constructor
  · rintro ⟨u, r', hr', heq, hs⟩
    obtain ⟨rfl, rfl⟩ := cell_inj (by omega) (by omega) heq
    exact hs
  · intro hs; exact ⟨c, r, hr, rfl, hs⟩

lemma Match5.abit_cell {tgt : Player} {V : Board 5} {h : H5} {d a : Nat}
    (hm : Match5 tgt V h d a) (c : Fin 5) {r : Nat} (hr : r < 5) :
    a.testBit (6 * c.val + r) = true ↔ stone (V c) r = some (opponent tgt) := by
  rw [hm.abit]
  constructor
  · rintro ⟨u, r', hr', heq, hs⟩
    obtain ⟨rfl, rfl⟩ := cell_inj hr hr' heq
    exact hs
  · intro hs; exact ⟨c, r, hr, rfl, hs⟩

/-! ### Compact Bitmask Verification Helpers -/

private def allLt : Nat → (Nat → Bool) → Bool
  | 0, _ => true
  | n + 1, p => allLt n p && p n

private lemma allLt_sound {n : Nat} {p : Nat → Bool} (h : allLt n p = true) :
    ∀ j < n, p j = true := by
  induction n with
  | zero => intro j hj; omega
  | succ n ih =>
    unfold allLt at h; simp only [Bool.and_eq_true] at h
    intro j hj
    by_cases he : j = n
    · subst he; exact h.2
    · exact ih h.1 j (by omega)

private def visBit (k : Nat) : Bool := Nat.blt (k / 6) 5 && Nat.blt (k % 6) 4

private def nonBotVisBit (k : Nat) : Bool :=
  Nat.blt (k / 6) 5 && Nat.ble 1 (k % 6) && Nat.blt (k % 6) 4

lemma visMask_testBit (k : Nat) :
    visMask.testBit k = true ↔ ∃ (c : Fin 5) (r : Nat), r < 4 ∧ k = 6 * c.val + r := by
  have h30 : allLt 30 (fun j => visMask.testBit j == visBit j) = true := by decide +kernel
  by_cases hk : k < 30
  · have heq := beq_iff_eq.mp (allLt_sound h30 k hk)
    rw [heq]; unfold visBit; simp only [Bool.and_eq_true, Nat.blt_eq]
    constructor
    · rintro ⟨hc, hr⟩; exact ⟨⟨k / 6, hc⟩, k % 6, hr, by dsimp; omega⟩
    · rintro ⟨c, r, hr, rfl⟩; have := c.isLt; exact ⟨by omega, by omega⟩
  · constructor
    · intro hb
      have hlt : visMask < 2 ^ k :=
        Nat.lt_of_lt_of_le (by decide +kernel : visMask < 2 ^ 30) (Nat.pow_le_pow_right (by omega) (by omega))
      rw [Nat.testBit_lt_two_pow hlt] at hb; cases hb
    · rintro ⟨c, r, hr, rfl⟩; have := c.isLt; omega

lemma nonBotVis_testBit (k : Nat) :
    nonBotVis.testBit k = true ↔ ∃ (c : Fin 5) (r : Nat), 1 ≤ r ∧ r < 4 ∧ k = 6 * c.val + r := by
  have h30 : allLt 30 (fun j => nonBotVis.testBit j == nonBotVisBit j) = true := by decide +kernel
  by_cases hk : k < 30
  · have heq := beq_iff_eq.mp (allLt_sound h30 k hk)
    rw [heq]; unfold nonBotVisBit; simp only [Bool.and_eq_true, Nat.blt_eq, Nat.ble_eq]
    constructor
    · rintro ⟨⟨hc, hr1⟩, hr4⟩; exact ⟨⟨k / 6, hc⟩, k % 6, hr1, hr4, by dsimp; omega⟩
    · rintro ⟨c, r, hr1, hr4, rfl⟩; have := c.isLt; exact ⟨⟨by omega, by omega⟩, by omega⟩
  · constructor
    · intro hb
      have hlt : nonBotVis < 2 ^ k :=
        Nat.lt_of_lt_of_le (by decide +kernel : nonBotVis < 2 ^ 30) (Nat.pow_le_pow_right (by omega) (by omega))
      rw [Nat.testBit_lt_two_pow hlt] at hb; cases hb
    · rintro ⟨c, r, _, hr4, rfl⟩; have := c.isLt; omega

lemma Match5.av_bit {tgt : Player} {V : Board 5} {h : H5} {d a : Nat}
    (hm : Match5 tgt V h d a) (k : Nat) :
    (a &&& visMask).testBit k = true ↔
      ∃ (c : Fin 5) (r : Nat), r < 4 ∧ k = 6 * c.val + r ∧ stone (V c) r = some (opponent tgt) := by
  rw [Nat.testBit_and, Bool.and_eq_true, hm.abit, visMask_testBit]
  constructor
  · rintro ⟨⟨c, r, hr5, hk, hs⟩, ⟨c', r', hr4, hk'⟩⟩
    obtain ⟨rfl, rfl⟩ := cell_inj hr5 (by omega) (hk.symm.trans hk')
    exact ⟨c, r, hr4, hk, hs⟩
  · rintro ⟨c, r, hr4, hk, hs⟩
    exact ⟨⟨c, r, by omega, hk, hs⟩, ⟨c, r, hr4, hk⟩⟩

lemma Match5.dv_eq_d {tgt : Player} {V : Board 5} {h : H5} {d a : Nat}
    (hm : Match5 tgt V h d a) : d &&& visMask = d := by
  apply Nat.eq_of_testBit_eq
  intro k
  rw [Nat.testBit_and]
  cases hd : d.testBit k
  · simp
  · obtain ⟨c, r, hr4, hk, _⟩ := (hm.dbit k).mp hd
    have hv : visMask.testBit k = true := (visMask_testBit k).mpr ⟨c, r, hr4, hk⟩
    simp [hv]

lemma isFull5_iff {tgt : Player} {V : Board 5} {h : H5} {d a : Nat}
    (hm : Match5 tgt V h d a) : isFull5 h = true ↔ Full5 V := by
  simp only [isFull5, Bool.and_eq_true, Nat.ble_eq]
  constructor
  · rintro ⟨⟨⟨⟨h0, h1⟩, h2⟩, h3⟩, h4⟩ c
    rw [hm.len c]
    fin_cases c <;> simp [H5.get] <;> omega
  · intro hfull
    refine ⟨⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩, ?_⟩
    · have := hfull 0; rw [hm.len 0] at this; exact this
    · have := hfull 1; rw [hm.len 1] at this; exact this
    · have := hfull 2; rw [hm.len 2] at this; exact this
    · have := hfull 3; rw [hm.len 3] at this; exact this
    · have := hfull 4; rw [hm.len 4] at this; exact this

/-! ### 2. Visible 4-in-a-Row Bitboard Check (`hasFourVis`) -/

def lineHit (v shift : Nat) : Bool :=
  let m := v &&& (v >>> shift)
  (m &&& (m >>> (2 * shift))) != 0

def hasFourVis (bb : Nat) : Bool :=
  let v := bb &&& visMask
  lineHit v 1 || lineHit v 6 || lineHit v 7 || lineHit v 5

private lemma lineHit_eq_true_iff (v shift : Nat) :
    lineHit v shift = true ↔
      ∃ k : Nat, v.testBit k = true ∧ v.testBit (k + shift) = true ∧
        v.testBit (k + 2 * shift) = true ∧ v.testBit (k + 3 * shift) = true := by
  unfold lineHit
  simp only [bne_iff_ne, ne_eq]
  constructor
  · intro hne
    have hex : ∃ k, ((v &&& (v >>> shift)) &&& ((v &&& (v >>> shift)) >>> (2 * shift))).testBit k = true := by
      by_contra hall
      apply hne
      apply Nat.eq_of_testBit_eq
      intro k
      rw [Nat.zero_testBit]
      cases hb : ((v &&& (v >>> shift)) &&& ((v &&& (v >>> shift)) >>> (2 * shift))).testBit k
      · rfl
      · exact (hall ⟨k, hb⟩).elim
    obtain ⟨k, hk⟩ := hex
    simp only [Nat.testBit_and, Nat.testBit_shiftRight, Bool.and_eq_true] at hk
    refine ⟨k, hk.1.1, ?_, ?_, ?_⟩
    · simpa [Nat.add_comm] using hk.1.2
    · simpa [Nat.add_comm] using hk.2.1
    · have h4 : shift + (2 * shift + k) = k + 3 * shift := by omega
      simpa [h4] using hk.2.2
  · rintro ⟨k, h0, h1, h2, h3⟩ hzero
    have htk : ((v &&& (v >>> shift)) &&& ((v &&& (v >>> shift)) >>> (2 * shift))).testBit k = true := by
      simp only [Nat.testBit_and, Nat.testBit_shiftRight, Bool.and_eq_true]
      refine ⟨⟨h0, ?_⟩, ⟨?_, ?_⟩⟩
      · simpa [Nat.add_comm] using h1
      · simpa [Nat.add_comm] using h2
      · have h4 : shift + (2 * shift + k) = k + 3 * shift := by omega
        simpa [h4] using h3
    rw [hzero, Nat.zero_testBit] at htk
    cases htk

private def strideStepOk (d dc : Nat) (up : Bool) (dr : Nat) : Bool :=
  allLt 5 fun c0 => allLt 4 fun r0 => allLt 5 fun c1 => allLt 4 fun r1 =>
    !(6 * c0 + r0 + d == 6 * c1 + r1) ||
      (c1 == c0 + dc && (if up then r1 == r0 + dr else r0 == r1 + dr))

private lemma strideStepOk_sound {d dc dr : Nat} {up : Bool}
    (hok : strideStepOk d dc up dr = true)
    {c0 c1 : Fin 5} {r0 r1 : Nat} (hr0 : r0 < 4) (hr1 : r1 < 4)
    (heq : 6 * c0.val + r0 + d = 6 * c1.val + r1) :
    c1.val = c0.val + dc ∧ (if up then r1 = r0 + dr else r0 = r1 + dr) := by
  have h1 := allLt_sound (allLt_sound (allLt_sound (allLt_sound hok c0.val c0.isLt) r0 hr0) c1.val c1.isLt) r1 hr1
  rw [beq_iff_eq.mpr heq] at h1
  simp only [Bool.not_true, Bool.false_or, Bool.and_eq_true, beq_iff_eq] at h1
  cases up <;> simpa using h1

private lemma stride6_vert {c0 c1 c2 c3 : Fin 5} {r0 r1 r2 r3 k : Nat}
    (hr0 : r0 < 4) (hr1 : r1 < 4) (hr2 : r2 < 4) (hr3 : r3 < 4)
    (h0 : k = 6 * c0.val + r0) (h1 : k + 1 = 6 * c1.val + r1)
    (h2 : k + 2 = 6 * c2.val + r2) (h3 : k + 3 = 6 * c3.val + r3) :
    c1 = c0 ∧ c2 = c0 ∧ c3 = c0 ∧ r0 = 0 ∧ r1 = 1 ∧ r2 = 2 ∧ r3 = 3 := by
  have ok : strideStepOk 1 0 true 1 = true := by decide +kernel
  obtain ⟨ec1, er1⟩ := strideStepOk_sound ok hr0 hr1 (by rw [← h0, h1])
  obtain ⟨ec2, er2⟩ := strideStepOk_sound ok hr1 hr2 (by rw [← h1, Nat.add_assoc, h2])
  obtain ⟨ec3, er3⟩ := strideStepOk_sound ok hr2 hr3 (by rw [← h2, Nat.add_assoc, h3])
  simp only [Nat.add_zero, ↓reduceIte] at ec1 ec2 ec3 er1 er2 er3
  have hr0z : r0 = 0 := by cases r0 with | zero => rfl | succ n => subst er3 er2 er1; exact absurd hr3 (Nat.not_lt.mpr (Nat.add_le_add_right (Nat.succ_le_succ (Nat.zero_le n)) 3))
  exact ⟨Fin.ext ec1, Fin.ext (ec2.trans ec1), Fin.ext (ec3.trans (ec2.trans ec1)),
    hr0z, by rw [er1, hr0z], by rw [er2, er1, hr0z], by rw [er3, er2, er1, hr0z]⟩

private lemma stride6_horiz {c0 c1 c2 c3 : Fin 5} {r0 r1 r2 r3 k : Nat}
    (hr0 : r0 < 4) (hr1 : r1 < 4) (hr2 : r2 < 4) (hr3 : r3 < 4)
    (h0 : k = 6 * c0.val + r0) (h1 : k + 6 = 6 * c1.val + r1)
    (h2 : k + 12 = 6 * c2.val + r2) (h3 : k + 18 = 6 * c3.val + r3) :
    c1.val = c0.val + 1 ∧ c2.val = c0.val + 2 ∧ c3.val = c0.val + 3 ∧
    r1 = r0 ∧ r2 = r0 ∧ r3 = r0 := by
  have ok : strideStepOk 6 1 true 0 = true := by decide +kernel
  obtain ⟨ec1, er1⟩ := strideStepOk_sound ok hr0 hr1 (by rw [← h0, h1])
  obtain ⟨ec2, er2⟩ := strideStepOk_sound ok hr1 hr2 (by rw [← h1, Nat.add_assoc, h2])
  obtain ⟨ec3, er3⟩ := strideStepOk_sound ok hr2 hr3 (by rw [← h2, Nat.add_assoc, h3])
  simp only [Nat.add_zero, ↓reduceIte] at er1 er2 er3
  exact ⟨ec1, by rw [ec2, ec1], by rw [ec3, ec2, ec1], er1, er2.trans er1, er3.trans (er2.trans er1)⟩

private lemma stride6_diagU {c0 c1 c2 c3 : Fin 5} {r0 r1 r2 r3 k : Nat}
    (hr0 : r0 < 4) (hr1 : r1 < 4) (hr2 : r2 < 4) (hr3 : r3 < 4)
    (h0 : k = 6 * c0.val + r0) (h1 : k + 7 = 6 * c1.val + r1)
    (h2 : k + 14 = 6 * c2.val + r2) (h3 : k + 21 = 6 * c3.val + r3) :
    c1.val = c0.val + 1 ∧ c2.val = c0.val + 2 ∧ c3.val = c0.val + 3 ∧
    r0 = 0 ∧ r1 = 1 ∧ r2 = 2 ∧ r3 = 3 := by
  have ok : strideStepOk 7 1 true 1 = true := by decide +kernel
  obtain ⟨ec1, er1⟩ := strideStepOk_sound ok hr0 hr1 (by rw [← h0, h1])
  obtain ⟨ec2, er2⟩ := strideStepOk_sound ok hr1 hr2 (by rw [← h1, Nat.add_assoc, h2])
  obtain ⟨ec3, er3⟩ := strideStepOk_sound ok hr2 hr3 (by rw [← h2, Nat.add_assoc, h3])
  simp only [↓reduceIte] at er1 er2 er3
  have hr0z : r0 = 0 := by cases r0 with | zero => rfl | succ n => subst er3 er2 er1; exact absurd hr3 (Nat.not_lt.mpr (Nat.add_le_add_right (Nat.succ_le_succ (Nat.zero_le n)) 3))
  exact ⟨ec1, by rw [ec2, ec1], by rw [ec3, ec2, ec1],
    hr0z, by rw [er1, hr0z], by rw [er2, er1, hr0z], by rw [er3, er2, er1, hr0z]⟩

private lemma stride6_diagD {c0 c1 c2 c3 : Fin 5} {r0 r1 r2 r3 k : Nat}
    (hr0 : r0 < 4) (hr1 : r1 < 4) (hr2 : r2 < 4) (hr3 : r3 < 4)
    (h0 : k = 6 * c0.val + r0) (h1 : k + 5 = 6 * c1.val + r1)
    (h2 : k + 10 = 6 * c2.val + r2) (h3 : k + 15 = 6 * c3.val + r3) :
    c1.val = c0.val + 1 ∧ c2.val = c0.val + 2 ∧ c3.val = c0.val + 3 ∧
    r0 = 3 ∧ r1 = 2 ∧ r2 = 1 ∧ r3 = 0 := by
  have ok : strideStepOk 5 1 false 1 = true := by decide +kernel
  obtain ⟨ec1, er1⟩ := strideStepOk_sound ok hr0 hr1 (by rw [← h0, h1])
  obtain ⟨ec2, er2⟩ := strideStepOk_sound ok hr1 hr2 (by rw [← h1, Nat.add_assoc, h2])
  obtain ⟨ec3, er3⟩ := strideStepOk_sound ok hr2 hr3 (by rw [← h2, Nat.add_assoc, h3])
  simp only [Bool.false_eq_true, ↓reduceIte] at er1 er2 er3
  have hr3z : r3 = 0 := by cases r3 with | zero => rfl | succ n => subst er1 er2 er3; exact absurd hr0 (Nat.not_lt.mpr (Nat.add_le_add_right (Nat.succ_le_succ (Nat.zero_le n)) 3))
  exact ⟨ec1, by rw [ec2, ec1], by rw [ec3, ec2, ec1],
    by rw [er1, er2, er3, hr3z], by rw [er2, er3, hr3z], by rw [er3, hr3z], hr3z⟩

private lemma mk_cellAtInt {V : Board 5} {q : Player} {c : Fin 5} {r : Nat}
    (hr : r < 4) (hs : stone (V c) r = some q) {x y : Int} (hx : x = c.val) (hy : y = r) :
    cellAtInt 4 V x y = some q := by
  rw [hx, hy, cellAtInt_fin (h := 4) V c r (Int.natCast_nonneg r) (Int.ofNat_lt.mpr hr)]
  simpa using hs

private lemma cellAtInt_step {V : Board 5} {q : Player} {x y dx dy : Int}
    (df : HasFourDir 4 V q x y dx dy) (m : Fin 4)
    {cn rn : Nat} (hcn : cn < 5)
    (hx : x + (m : Int) * dx = cn) (hy : y + (m : Int) * dy = rn) :
    stone (V ⟨cn, hcn⟩) rn = some q := by
  obtain ⟨c, hxc, _, _, hs⟩ := cellAtInt_some (df m)
  have hceq : c.val = cn := Int.ofNat.inj (hxc.symm.trans hx)
  have ec : c = ⟨cn, hcn⟩ := Fin.ext hceq
  have er : (y + (m : Int) * dy).toNat = rn := by rw [hy]; rfl
  rwa [ec, er] at hs

private lemma fin_val_of_int_add {c0n : Nat} {m : Fin 4} {cm : Fin 5}
    (h : (c0n : Int) + (m : Int) * 1 = cm.val) : cm.val = c0n + m.val := by
  have h1 : ((c0n + m.val : Nat) : Int) = (cm.val : Int) := by simpa [Nat.cast_add] using h
  exact (Int.ofNat.inj h1).symm

private lemma diag_rm_eq (r0n : Nat) (up : Bool) (hr3 : up = false → 3 ≤ r0n) (m : Fin 4) :
    (r0n : Int) + (m : Int) * (if up then 1 else -1) =
      ((if up then r0n + m.val else r0n - m.val : Nat) : Int) := by
  cases up
  · have hle : m.val ≤ r0n := Nat.le_trans (Nat.le_of_lt_succ m.isLt) (hr3 rfl)
    simp only [Bool.false_eq_true, ↓reduceIte]
    rw [Int.ofNat_sub hle]; simp [sub_eq_add_neg]
  · simp [Nat.cast_add]

private lemma diag_rm_toNat (r0n : Nat) (up : Bool) (hr3 : up = false → 3 ≤ r0n) (m : Fin 4) :
    ((r0n : Int) + (m : Int) * (if up then 1 else -1)).toNat =
      if up then r0n + m.val else r0n - m.val := by
  rw [diag_rm_eq r0n up hr3 m]; rfl

private lemma diag_rm_lt4_int {r0n : Nat} {up : Bool} (hr3 : up = false → 3 ≤ r0n) (m : Fin 4)
    (h : (if up then r0n + m.val else r0n - m.val) < 4) :
    (r0n : Int) + (m : Int) * (if up then 1 else -1) < 4 := by
  rw [diag_rm_eq r0n up hr3 m]; exact Int.ofNat_lt.mpr h

private lemma diag_rm_ge4_int {r0n : Nat} {up : Bool} (hr3 : up = false → 3 ≤ r0n) (m : Fin 4)
    (h : ¬(if up then r0n + m.val else r0n - m.val) < 4) :
    (4 : Int) ≤ (r0n : Int) + (m : Int) * (if up then 1 else -1) := by
  rw [diag_rm_eq r0n up hr3 m]; exact Int.ofNat_le.mpr (Nat.le_of_not_lt h)

private lemma diag_rm_eq4_int {r0n : Nat} {up : Bool} (hr3 : up = false → 3 ≤ r0n) (m : Fin 4)
    (h : (if up then r0n + m.val else r0n - m.val) = 4) :
    (r0n : Int) + (m : Int) * (if up then 1 else -1) = 4 := by
  rw [diag_rm_eq r0n up hr3 m, h]; rfl

private lemma diag_rm_lt4_of_int {r0n : Nat} {up : Bool} (hr3 : up = false → 3 ≤ r0n) (m : Fin 4)
    (h : (r0n : Int) + (m : Int) * (if up then 1 else -1) < 4) :
    (if up then r0n + m.val else r0n - m.val) < 4 := by
  rw [diag_rm_eq r0n up hr3 m] at h; exact Int.ofNat_lt.mp h

private lemma diag_x01 {x : Int} {c0 c3 : Fin 5}
    (hx0 : x = c0.val) (hx3 : x + 3 = c3.val) : x = 0 ∨ x = 1 := by
  rw [hx0] at hx3
  have hlt : c0.val + 3 < 5 := by
    have he : ((c0.val + 3 : Nat) : Int) = (c3.val : Int) := by simpa [Nat.cast_add] using hx3
    rw [Int.ofNat.inj he]; exact c3.isLt
  fin_cases c0
  · exact .inl hx0
  · exact .inr hx0
  · exact absurd hlt (by decide)
  · exact absurd hlt (by decide)
  · exact absurd hlt (by decide)

private lemma nat_le_lt4 {n : Nat} (h : n < 4) : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 := by
  match n with
  | 0 => exact .inl rfl
  | 1 => exact .inr (.inl rfl)
  | 2 => exact .inr (.inr (.inl rfl))
  | 3 => exact .inr (.inr (.inr rfl))
  | _ + 4 => exact absurd h (by omega)

private lemma int_03 {y : Int} (h0 : 0 ≤ y) (h4 : y < 4) :
    y = 0 ∨ y = 1 ∨ y = 2 ∨ y = 3 := by
  have hy : y = (y.toNat : Int) := (Int.toNat_of_nonneg h0).symm
  rw [hy] at h4 ⊢
  rcases nat_le_lt4 (Int.ofNat_lt.mp h4) with e | e | e | e <;> simp [e]

private lemma diag_y_pair {y dy : Int} {k k_hi : Fin 4}
    (hdy : dy = 0 ∨ dy = 1 ∨ dy = -1)
    (hy0 : 0 ≤ y) (hy3 : 0 ≤ y + 3 * dy)
    (hyhi : 4 ≤ y + (k_hi : Int) * dy) (hylt : y + (k : Int) * dy < 4) :
    (dy = 1 ∧ (y = 1 ∨ y = 2 ∨ y = 3)) ∨ (dy = -1 ∧ (y = 4 ∨ y = 5 ∨ y = 6)) := by
  have hy : y = (y.toNat : Int) := (Int.toNat_of_nonneg hy0).symm
  rcases hdy with rfl | rfl | rfl
  · simp at hyhi hylt; exact absurd (Int.lt_of_le_of_lt hyhi hylt) (by decide)
  · left; refine ⟨rfl, ?_⟩
    have hlt4 : y < 4 := Int.lt_of_le_of_lt (Int.le_add_of_nonneg_right (by simp)) hylt
    rcases int_03 hy0 hlt4 with rfl | rfl | rfl | rfl
    · fin_cases k_hi <;> exact absurd hyhi (by decide)
    · exact .inl rfl
    · exact .inr (.inl rfl)
    · exact .inr (.inr rfl)
  · right; refine ⟨rfl, ?_⟩
    have hge4 : 4 ≤ y := by
      have : (k_hi : Int) * (-1) ≤ 0 := by fin_cases k_hi <;> decide
      omega
    have hlt7 : y < 7 := by
      have : -(3 : Int) ≤ (k : Int) * (-1) := by fin_cases k <;> decide
      omega
    have hlo : 0 ≤ y - 4 := Int.sub_nonneg.mpr hge4
    have hhi : y - 4 < 3 := by omega
    rcases int_03 hlo (Int.lt_trans hhi (by decide)) with e | e | e | e
    · exact .inl (by omega)
    · exact .inr (.inl (by omega))
    · exact .inr (.inr (by omega))
    · rw [e] at hhi; exact absurd hhi (by decide)

private lemma diag_y_freeze {y dy : Int} {k k_hi : Fin 4}
    (hdy : dy = 0 ∨ dy = 1 ∨ dy = -1)
    (hy0 : 0 ≤ y) (hy3 : 0 ≤ y + 3 * dy)
    (hyhi : 5 ≤ y + (k_hi : Int) * dy) (hylt : y + (k : Int) * dy < 4) :
    (dy = 1 ∧ (y = 2 ∨ y = 3)) ∨ (dy = -1 ∧ (y = 5 ∨ y = 6)) := by
  have hy4 : 4 ≤ y + (k_hi : Int) * dy := Int.le_trans (by decide : (4 : Int) ≤ 5) hyhi
  rcases diag_y_pair hdy hy0 hy3 hy4 hylt with ⟨rfl, rfl | rfl | rfl⟩ | ⟨rfl, rfl | rfl | rfl⟩
  · fin_cases k_hi <;> exact absurd hyhi (by decide)
  · exact .inl ⟨rfl, .inl rfl⟩
  · exact .inl ⟨rfl, .inr rfl⟩
  · fin_cases k_hi <;> exact absurd hyhi (by decide)
  · exact .inr ⟨rfl, .inl rfl⟩
  · exact .inr ⟨rfl, .inr rfl⟩

private lemma low_vert_bounds {x y : Int} {c0 : Fin 5}
    (hx0 : x = c0.val) (hy0l : 0 ≤ y) (hy3u : y + 3 < 4) :
    y = 0 ∧ (x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 ∨ x = 4) := by
  refine ⟨?_, ?_⟩
  · rcases int_03 hy0l (Int.lt_of_le_of_lt (by omega) hy3u) with rfl | rfl | rfl | rfl
    · rfl
    · exact absurd hy3u (by decide)
    · exact absurd hy3u (by decide)
    · exact absurd hy3u (by decide)
  · fin_cases c0
    · exact .inl hx0
    · exact .inr (.inl hx0)
    · exact .inr (.inr (.inl hx0))
    · exact .inr (.inr (.inr (.inl hx0)))
    · exact .inr (.inr (.inr (.inr hx0)))

private lemma low_horiz_bounds {x y : Int} {c0 c3 : Fin 5}
    (hx0 : x = c0.val) (hx3 : x + 3 = c3.val) (hy0l : 0 ≤ y) (hy0u : y < 4) :
    (x = 0 ∨ x = 1) ∧ (y = 0 ∨ y = 1 ∨ y = 2 ∨ y = 3) :=
  ⟨diag_x01 hx0 hx3, int_03 hy0l hy0u⟩

private lemma low_diagU_bounds {x y : Int} {c0 c3 : Fin 5}
    (hx0 : x = c0.val) (hx3 : x + 3 = c3.val) (hy0l : 0 ≤ y) (hy3u : y + 3 < 4) :
    y = 0 ∧ (x = 0 ∨ x = 1) :=
  ⟨(low_vert_bounds hx0 hy0l hy3u).1, diag_x01 hx0 hx3⟩

private lemma low_diagD_bounds {x y : Int} {c0 c3 : Fin 5}
    (hx0 : x = c0.val) (hx3 : x + 3 = c3.val) (hy0u : y < 4) (hy3l : 0 ≤ y - 3) :
    y = 3 ∧ (x = 0 ∨ x = 1) := by
  refine ⟨?_, diag_x01 hx0 hx3⟩
  have h0 : 0 ≤ y := by omega
  rcases int_03 h0 hy0u with rfl | rfl | rfl | rfl
  · exact absurd hy3l (by decide)
  · exact absurd hy3l (by decide)
  · exact absurd hy3l (by decide)
  · rfl

lemma hasFourVis_iff {V : Board 5} {q : Player} {bb : Nat}
    (hbit : ∀ k : Nat, (bb &&& visMask).testBit k = true ↔
      ∃ (c : Fin 5) (r : Nat), r < 4 ∧ k = 6 * c.val + r ∧ stone (V c) r = some q) :
    hasFourVis bb = true ↔ HasFour 4 V q := by
  unfold hasFourVis HasFour
  simp only [Bool.or_eq_true, lineHit_eq_true_iff]
  constructor
  · rintro (((⟨k, b0, b1, b2, b3⟩ | ⟨k, b0, b1, b2, b3⟩) | ⟨k, b0, b1, b2, b3⟩) | ⟨k, b0, b1, b2, b3⟩)
    · obtain ⟨c0, r0, hr0, hk0, s0⟩ := (hbit _).mp b0
      obtain ⟨c1, r1, hr1, hk1, s1⟩ := (hbit _).mp b1
      obtain ⟨c2, r2, hr2, hk2, s2⟩ := (hbit _).mp b2
      obtain ⟨c3, r3, hr3, hk3, s3⟩ := (hbit _).mp b3
      obtain ⟨ec1, ec2, ec3, rfl, rfl, rfl, rfl⟩ := stride6_vert hr0 hr1 hr2 hr3 hk0 hk1 hk2 hk3
      subst c1 c2 c3
      refine .inl ⟨c0.val, 0, fun j => ?_⟩
      fin_cases j
      · exact mk_cellAtInt (by decide) s0 (by simp) (by decide)
      · exact mk_cellAtInt (by decide) s1 (by simp) (by decide)
      · exact mk_cellAtInt (by decide) s2 (by simp) (by decide)
      · exact mk_cellAtInt (by decide) s3 (by simp) (by decide)
    · obtain ⟨c0, r0, hr0, hk0, s0⟩ := (hbit _).mp b0
      obtain ⟨c1, r1, hr1, hk1, s1⟩ := (hbit _).mp b1
      obtain ⟨c2, r2, hr2, hk2, s2⟩ := (hbit _).mp b2
      obtain ⟨c3, r3, hr3, hk3, s3⟩ := (hbit _).mp b3
      obtain ⟨ec1, ec2, ec3, er1, er2, er3⟩ := stride6_horiz hr0 hr1 hr2 hr3 hk0 hk1 hk2 hk3
      subst r1 r2 r3
      refine .inr (.inl ⟨c0.val, r0, fun j => ?_⟩)
      fin_cases j
      · exact mk_cellAtInt hr0 s0 (by simp) (by simp)
      · exact mk_cellAtInt hr0 s1 (by simp [ec1]) (by simp)
      · exact mk_cellAtInt hr0 s2 (by simp [ec2]) (by simp)
      · exact mk_cellAtInt hr0 s3 (by simp [ec3]) (by simp)
    · obtain ⟨c0, r0, hr0, hk0, s0⟩ := (hbit _).mp b0
      obtain ⟨c1, r1, hr1, hk1, s1⟩ := (hbit _).mp b1
      obtain ⟨c2, r2, hr2, hk2, s2⟩ := (hbit _).mp b2
      obtain ⟨c3, r3, hr3, hk3, s3⟩ := (hbit _).mp b3
      obtain ⟨ec1, ec2, ec3, rfl, rfl, rfl, rfl⟩ := stride6_diagU hr0 hr1 hr2 hr3 hk0 hk1 hk2 hk3
      refine .inr (.inr (.inl ⟨c0.val, 0, fun j => ?_⟩))
      fin_cases j
      · exact mk_cellAtInt (by decide) s0 (by simp) (by decide)
      · exact mk_cellAtInt (by decide) s1 (by simp [ec1]) (by decide)
      · exact mk_cellAtInt (by decide) s2 (by simp [ec2]) (by decide)
      · exact mk_cellAtInt (by decide) s3 (by simp [ec3]) (by decide)
    · obtain ⟨c0, r0, hr0, hk0, s0⟩ := (hbit _).mp b0
      obtain ⟨c1, r1, hr1, hk1, s1⟩ := (hbit _).mp b1
      obtain ⟨c2, r2, hr2, hk2, s2⟩ := (hbit _).mp b2
      obtain ⟨c3, r3, hr3, hk3, s3⟩ := (hbit _).mp b3
      obtain ⟨ec1, ec2, ec3, rfl, rfl, rfl, rfl⟩ := stride6_diagD hr0 hr1 hr2 hr3 hk0 hk1 hk2 hk3
      refine .inr (.inr (.inr ⟨c0.val, 3, fun j => ?_⟩))
      fin_cases j
      · exact mk_cellAtInt (by decide) s0 (by simp) (by decide)
      · exact mk_cellAtInt (by decide) s1 (by simp [ec1]) (by decide)
      · exact mk_cellAtInt (by decide) s2 (by simp [ec2]) (by decide)
      · exact mk_cellAtInt (by decide) s3 (by simp [ec3]) (by decide)
  · rintro (⟨x, y, df⟩ | ⟨x, y, df⟩ | ⟨x, y, df⟩ | ⟨x, y, df⟩)
    · obtain ⟨c0, hx0, hy0l, _, _⟩ := cellAtInt_some (df 0)
      obtain ⟨_, _, _, hy3u, _⟩ := cellAtInt_some (df 3)
      have hx : x = c0.val := by simpa using hx0
      have hy : y = 0 := by have h3 : ((3 : Fin 4) : Int) = 3 := rfl; rw [h3] at hy3u; simp at hy0l; omega
      subst hx hy
      have hc0 := c0.isLt
      left; left; left
      refine ⟨6 * c0.val,
        (hbit _).mpr ⟨⟨c0.val, hc0⟩, 0, by decide, by simp, cellAtInt_step df 0 hc0 (by simp) (by decide)⟩,
        (hbit _).mpr ⟨⟨c0.val, hc0⟩, 1, by decide, by simp, cellAtInt_step df 1 hc0 (by simp) (by decide)⟩,
        (hbit _).mpr ⟨⟨c0.val, hc0⟩, 2, by decide, by simp, cellAtInt_step df 2 hc0 (by simp) (by decide)⟩,
        (hbit _).mpr ⟨⟨c0.val, hc0⟩, 3, by decide, by simp, cellAtInt_step df 3 hc0 (by simp) (by decide)⟩⟩
    · obtain ⟨c0, hx0, hy0l, hy0u, _⟩ := cellAtInt_some (df 0)
      obtain ⟨c3, hx3, _, _, _⟩ := cellAtInt_some (df 3)
      have hx : x = c0.val := by simpa using hx0
      have hc3 := c3.isLt
      have hc0lt : c0.val + 3 < 5 := by have h3 : ((3 : Fin 4) : Int) = 3 := rfl; rw [h3] at hx3; omega
      have h0 : c0.val < 5 := c0.isLt
      have h1 : c0.val + 1 < 5 := Nat.lt_of_le_of_lt (Nat.add_le_add_left (by decide : 1 ≤ 3) _) hc0lt
      have h2 : c0.val + 2 < 5 := Nat.lt_of_le_of_lt (Nat.add_le_add_left (by decide : 2 ≤ 3) _) hc0lt
      have hr : y.toNat < 4 := by simp at hy0l hy0u; omega
      have hy : y = (y.toNat : Int) := by simp at hy0l; omega
      subst hx
      rw [hy] at df
      left; left; right
      refine ⟨6 * c0.val + y.toNat,
        (hbit _).mpr ⟨⟨c0.val, h0⟩, y.toNat, hr, rfl, cellAtInt_step df 0 h0 (by simp) (by simp)⟩,
        (hbit _).mpr ⟨⟨c0.val + 1, h1⟩, y.toNat, hr, by dsimp; rw [Nat.mul_add, Nat.add_right_comm], cellAtInt_step df 1 h1 (by simp) (by simp)⟩,
        (hbit _).mpr ⟨⟨c0.val + 2, h2⟩, y.toNat, hr, by dsimp; rw [Nat.mul_add, Nat.add_right_comm], cellAtInt_step df 2 h2 (by simp) (by simp)⟩,
        (hbit _).mpr ⟨⟨c0.val + 3, hc0lt⟩, y.toNat, hr, by dsimp; rw [Nat.mul_add, Nat.add_right_comm], cellAtInt_step df 3 hc0lt (by simp) (by simp)⟩⟩
    · obtain ⟨c0, hx0, hy0l, _, _⟩ := cellAtInt_some (df 0)
      obtain ⟨c3, hx3, _, hy3u, _⟩ := cellAtInt_some (df 3)
      have hx : x = c0.val := by simpa using hx0
      have hc3 := c3.isLt
      have h3 : ((3 : Fin 4) : Int) = 3 := rfl
      rw [h3] at hx3 hy3u
      have hc0lt : c0.val + 3 < 5 := by omega
      have h0 : c0.val < 5 := c0.isLt
      have h1 : c0.val + 1 < 5 := Nat.lt_of_le_of_lt (Nat.add_le_add_left (by decide : 1 ≤ 3) _) hc0lt
      have h2 : c0.val + 2 < 5 := Nat.lt_of_le_of_lt (Nat.add_le_add_left (by decide : 2 ≤ 3) _) hc0lt
      have hy : y = 0 := by simp at hy0l; omega
      subst hx hy
      left; right
      refine ⟨6 * c0.val,
        (hbit _).mpr ⟨⟨c0.val, h0⟩, 0, by decide, by simp, cellAtInt_step df 0 h0 (by simp) (by decide)⟩,
        (hbit _).mpr ⟨⟨c0.val + 1, h1⟩, 1, by decide, by dsimp; rw [Nat.mul_add, Nat.add_assoc], cellAtInt_step df 1 h1 (by simp) (by decide)⟩,
        (hbit _).mpr ⟨⟨c0.val + 2, h2⟩, 2, by decide, by dsimp; rw [Nat.mul_add, Nat.add_assoc], cellAtInt_step df 2 h2 (by simp) (by decide)⟩,
        (hbit _).mpr ⟨⟨c0.val + 3, hc0lt⟩, 3, by decide, by dsimp; rw [Nat.mul_add, Nat.add_assoc], cellAtInt_step df 3 hc0lt (by simp) (by decide)⟩⟩
    · obtain ⟨c0, hx0, _, hy0u, _⟩ := cellAtInt_some (df 0)
      obtain ⟨c3, hx3, hy3l, _, _⟩ := cellAtInt_some (df 3)
      have hx : x = c0.val := by simpa using hx0
      have hc3 := c3.isLt
      have h3 : ((3 : Fin 4) : Int) = 3 := rfl
      rw [h3] at hx3 hy3l
      have hc0lt : c0.val + 3 < 5 := by omega
      have h0 : c0.val < 5 := c0.isLt
      have h1 : c0.val + 1 < 5 := Nat.lt_of_le_of_lt (Nat.add_le_add_left (by decide : 1 ≤ 3) _) hc0lt
      have h2 : c0.val + 2 < 5 := Nat.lt_of_le_of_lt (Nat.add_le_add_left (by decide : 2 ≤ 3) _) hc0lt
      have hy : y = 3 := by simp at hy0u; omega
      subst hx hy
      right
      refine ⟨6 * c0.val + 3,
        (hbit _).mpr ⟨⟨c0.val, h0⟩, 3, by decide, rfl, cellAtInt_step df 0 h0 (by simp) (by decide)⟩,
        (hbit _).mpr ⟨⟨c0.val + 1, h1⟩, 2, by decide, by dsimp; rw [Nat.mul_add, Nat.add_assoc], cellAtInt_step df 1 h1 (by simp) (by decide)⟩,
        (hbit _).mpr ⟨⟨c0.val + 2, h2⟩, 1, by decide, by dsimp; rw [Nat.mul_add, Nat.add_assoc], cellAtInt_step df 2 h2 (by simp) (by decide)⟩,
        (hbit _).mpr ⟨⟨c0.val + 3, hc0lt⟩, 0, by decide, by dsimp; rw [Nat.mul_add, Nat.add_assoc, Nat.add_zero], cellAtInt_step df 3 hc0lt (by simp) (by decide)⟩⟩

lemma Match5.hasFour_def_iff {tgt : Player} {V : Board 5} {h : H5} {d a : Nat}
    (hm : Match5 tgt V h d a) : hasFourVis d = true ↔ HasFour 4 V tgt := by
  apply hasFourVis_iff
  intro k; rw [hm.dv_eq_d]; exact hm.dbit k

lemma Match5.hasFour_opp_iff {tgt : Player} {V : Board 5} {h : H5} {d a : Nat}
    (hm : Match5 tgt V h d a) : hasFourVis a = true ↔ HasFour 4 V (opponent tgt) :=
  hasFourVis_iff hm.av_bit

/-! ### 3. Ultra-Fast Bitmask Clearance (`clearPair5` & `clearFreeze5`) -/

def gaps5 (d a : Nat) : Nat :=
  let av := a &&& visMask
  av &&& nonBotVis &&& (visMask ^^^ ((d <<< 1) &&& visMask))

lemma Match5.gaps_bit {tgt : Player} {V : Board 5} {h : H5} {d a : Nat}
    (hm : Match5 tgt V h d a) (c : Fin 5) {r : Nat} (hr1 : 1 ≤ r) (hr4 : r < 4) :
    (gaps5 d a).testBit (6 * c.val + r) = true ↔ Gap4 tgt V c r := by
  unfold gaps5 Gap4
  simp only [Nat.testBit_and, Nat.testBit_xor, Nat.testBit_shiftLeft, Bool.and_eq_true]
  have hv : visMask.testBit (6 * c.val + r) = true := (visMask_testBit _).mpr ⟨c, r, hr4, rfl⟩
  have hnb : nonBotVis.testBit (6 * c.val + r) = true := (nonBotVis_testBit _).mpr ⟨c, r, hr1, hr4, rfl⟩
  have h1le : 1 ≤ 6 * c.val + r := by omega
  have hsub : 6 * c.val + r - 1 = 6 * c.val + (r - 1) := by omega
  rw [hv, hnb, hsub]
  simp only [h1le, decide_true, Bool.true_and, Bool.and_true, Bool.true_bne, and_true]
  rw [hm.abit_cell c (by omega)]
  constructor
  · rintro ⟨ha, hnd⟩
    refine ⟨hr1, hr4, ha, fun hd => ?_⟩
    have := (hm.dbit_cell c (by omega)).mpr hd
    rw [this] at hnd; cases hnd
  · rintro ⟨_, _, ha, hnd⟩
    refine ⟨ha, ?_⟩
    cases hb : d.testBit (6 * c.val + (r - 1))
    · rfl
    · exact (hnd ((hm.dbit_cell c (by omega)).mp hb)).elim

def possHigh5 (h : H5) (d av a : Nat) (c r : Nat) : Bool :=
  let hc := h.get c
  Nat.ble 4 hc &&
  if r == 4 then d.testBit (6 * c + 3)
  else
    (if hc == 4 || (hc == 5 && a.testBit (6 * c + 4)) then r % 2 == 0 else true) &&
    (if hc == 5 && av.testBit (6 * c + 3) then r % 2 == 1 else true)

lemma possHigh5_of_possHigh4 {tgt : Player} {V : Board 5} {h : H5} {d a : Nat}
    (hm : Match5 tgt V h d a) (c : Fin 5) {r : Nat} (hr : 4 ≤ r)
    (hp : PossHigh4 tgt V c r) : possHigh5 h d (a &&& visMask) a c.val r = true := by
  rcases hp with ⟨hlen, h4, hgt⟩
  rw [hm.len c] at hlen
  unfold possHigh5
  simp only [Bool.and_eq_true, Nat.ble_eq]
  refine ⟨hlen, ?_⟩
  by_cases heq4 : r = 4
  · simp only [beq_iff_eq.mpr heq4, ↓reduceIte]
    exact (hm.dbit_cell c (by decide)).mpr (h4 heq4)
  · have hne4 : (r == 4) = false := beq_false_of_ne heq4
    simp only [hne4, Bool.false_eq_true, ↓reduceIte]
    obtain ⟨hlock, hodd⟩ := hgt (by omega)
    rw [Bool.and_eq_true]
    constructor
    · split
      · rename_i hcond
        simp only [Bool.or_eq_true, beq_iff_eq, Bool.and_eq_true] at hcond
        have hl : Locked4 tgt V c := by
          rcases hcond with h4c | ⟨_, ha4⟩
          · exact .inl (by rw [hm.len c]; exact h4c)
          · exact .inr ((hm.abit_cell c (by decide)).mp ha4)
        exact beq_iff_eq.mpr (hlock hl)
      · rfl
    · split
      · rename_i hcond
        simp only [beq_iff_eq] at hcond
        obtain ⟨h5c, ha3⟩ := hcond
        have hs3 : stone (V c) 3 = some (opponent tgt) := by
          obtain ⟨u, r', hr', heq, hs⟩ := (hm.av_bit _).mp ha3
          obtain ⟨rfl, rfl⟩ := cell_inj (by decide) (by omega) heq
          exact hs
        exact beq_iff_eq.mpr (hodd (by rw [hm.len c]; exact h5c) hs3)
      · rfl

def crossBadPair (h : H5) (d av a c0 r0 : Nat) (up : Bool) (lm : Nat) : Bool :=
  ((av &&& lm) == lm) &&
  (let r1 := if up then r0 + 1 else r0 - 1
   let r2 := if up then r0 + 2 else r0 - 2
   let r3 := if up then r0 + 3 else r0 - 3
   (Nat.blt r0 4 || possHigh5 h d av a c0 r0) &&
   (Nat.blt r1 4 || possHigh5 h d av a (c0 + 1) r1) &&
   (Nat.blt r2 4 || possHigh5 h d av a (c0 + 2) r2) &&
   (Nat.blt r3 4 || possHigh5 h d av a (c0 + 3) r3))

def clearPair5 (h : H5) (d a : Nat) : Bool :=
  !hasFourVis a &&
  let g := gaps5 d a
  if g == 0 then true
  else
    let av := a &&& visMask
    (g &&& 33026 == 0 || !crossBadPair h d av a 0 1 true 33026) &&
    (g &&& 516 == 0 || !crossBadPair h d av a 0 2 true 516) &&
    (g &&& 8 == 0 || !crossBadPair h d av a 0 3 true 8) &&
    (g &&& 2113664 == 0 || !crossBadPair h d av a 1 1 true 2113664) &&
    (g &&& 33024 == 0 || !crossBadPair h d av a 1 2 true 33024) &&
    (g &&& 512 == 0 || !crossBadPair h d av a 1 3 true 512) &&
    (g &&& 541184 == 0 || !crossBadPair h d av a 0 4 false 541184) &&
    (g &&& 1081344 == 0 || !crossBadPair h d av a 0 5 false 1081344) &&
    (g &&& 2097152 == 0 || !crossBadPair h d av a 0 6 false 2097152) &&
    (g &&& 34635776 == 0 || !crossBadPair h d av a 1 4 false 34635776) &&
    (g &&& 69206016 == 0 || !crossBadPair h d av a 1 5 false 69206016) &&
    (g &&& 134217728 == 0 || !crossBadPair h d av a 1 6 false 134217728)

def crossBadFreeze (d av c0 r0 : Nat) (up : Bool) (lm : Nat) : Bool :=
  ((av &&& lm) == lm) &&
  (let r1 := if up then r0 + 1 else r0 - 1
   let r2 := if up then r0 + 2 else r0 - 2
   let r3 := if up then r0 + 3 else r0 - 3
   (r0 != 4 || d.testBit (6 * c0 + 3)) &&
   (r1 != 4 || d.testBit (6 * (c0 + 1) + 3)) &&
   (r2 != 4 || d.testBit (6 * (c0 + 2) + 3)) &&
   (r3 != 4 || d.testBit (6 * (c0 + 3) + 3)))

def clearFreeze5 (d a : Nat) : Bool :=
  !hasFourVis a &&
  let g := gaps5 d a
  if g == 0 then true
  else
    let av := a &&& visMask
    (g &&& 516 == 0 || !crossBadFreeze d av 0 2 true 516) &&
    (g &&& 8 == 0 || !crossBadFreeze d av 0 3 true 8) &&
    (g &&& 33024 == 0 || !crossBadFreeze d av 1 2 true 33024) &&
    (g &&& 512 == 0 || !crossBadFreeze d av 1 3 true 512) &&
    (g &&& 1081344 == 0 || !crossBadFreeze d av 0 5 false 1081344) &&
    (g &&& 2097152 == 0 || !crossBadFreeze d av 0 6 false 2097152) &&
    (g &&& 69206016 == 0 || !crossBadFreeze d av 1 5 false 69206016) &&
    (g &&& 134217728 == 0 || !crossBadFreeze d av 1 6 false 134217728)

private def diagBit (c0n r0n : Nat) (up : Bool) (j : Nat) : Bool :=
  let f (m : Nat) : Bool :=
    let rm := if up then r0n + m else r0n - m
    Nat.blt rm 4 && (j == 6 * (c0n + m) + rm)
  f 0 || f 1 || f 2 || f 3

private def diagLmOk (c0n r0n lm : Nat) (up : Bool) : Bool :=
  Nat.blt lm (2 ^ 30) &&
  allLt 30 (fun j => lm.testBit j == diagBit c0n r0n up j)

private lemma diagBit_iff {c0n r0n : Nat} {up : Bool} {j : Nat} :
    diagBit c0n r0n up j = true ↔
      ∃ m : Fin 4,
        let rm := if up then r0n + m.val else r0n - m.val
        rm < 4 ∧ j = 6 * (c0n + m.val) + rm := by
  unfold diagBit
  simp only [Bool.or_eq_true, Bool.and_eq_true, Nat.blt_eq, beq_iff_eq]
  constructor
  · rintro (((h0 | h1) | h2) | h3)
    · exact ⟨0, h0⟩
    · exact ⟨1, h1⟩
    · exact ⟨2, h2⟩
    · exact ⟨3, h3⟩
  · rintro ⟨m, hm⟩
    fin_cases m
    · exact .inl (.inl (.inl hm))
    · exact .inl (.inl (.inr hm))
    · exact .inl (.inr hm)
    · exact .inr hm

private lemma diagLmOk_iff {c0n r0n lm : Nat} {up : Bool}
    (hc0 : c0n ≤ 1) (hok : diagLmOk c0n r0n lm up = true) :
    ∀ j : Nat, lm.testBit j = true ↔
      ∃ m : Fin 4,
        let rm := if up then r0n + m.val else r0n - m.val
        rm < 4 ∧ j = 6 * (c0n + m.val) + rm := by
  unfold diagLmOk at hok
  simp only [Bool.and_eq_true, Nat.blt_eq] at hok
  obtain ⟨hlt30, hall⟩ := hok
  intro j
  by_cases hj : j < 30
  · have heq := beq_iff_eq.mp (allLt_sound hall j hj)
    rw [heq]; exact diagBit_iff
  · constructor
    · intro hb
      have hlt : lm < 2 ^ j := Nat.lt_of_lt_of_le hlt30 (Nat.pow_le_pow_right (by omega) (by omega))
      rw [Nat.testBit_lt_two_pow hlt] at hb; cases hb
    · rintro ⟨m, hrm, rfl⟩; have := m.isLt; omega

private lemma clearPair5_no_four {tgt : Player} {V : Board 5} {h : H5} {d a : Nat}
    (hm : Match5 tgt V h d a) (hok : clearPair5 h d a = true) :
    ¬HasFour 4 V (opponent tgt) := by
  unfold clearPair5 at hok
  simp only [Bool.and_eq_true, Bool.not_eq_true'] at hok
  intro hf
  have := hm.hasFour_opp_iff.mpr hf
  rw [this] at hok; cases hok.1

lemma clearPair5_sound {tgt : Player} {V : Board 5} {h : H5} {d a : Nat}
    (hm : Match5 tgt V h d a) (hok : clearPair5 h d a = true) :
    ¬HasFour 4 V (opponent tgt) ∧ Clear4 tgt V := by
  refine ⟨clearPair5_no_four hm hok, ?_⟩
  intro x y dx dy lc k c hx hylt hgap
  unfold clearPair5 at hok
  simp only [Bool.and_eq_true, Bool.not_eq_true'] at hok
  have hok2 := hok.2
  have hgap_bit : (gaps5 d a).testBit (6 * c.val + (y + (k : Int) * dy).toNat) = true := by
    rcases hgap with ⟨hr1, hr4, hs, hnd⟩
    exact (hm.gaps_bit c hr1 hr4).mpr ⟨hr1, hr4, hs, hnd⟩
  by_cases hg0 : gaps5 d a = 0
  · rw [hg0, Nat.zero_testBit] at hgap_bit; cases hgap_bit
  · simp only [hg0, beq_iff_eq, ite_false, Bool.and_eq_true] at hok2
    rcases lc with ⟨⟨rfl, hdy⟩, ⟨k_hi, hy_hi⟩, all⟩
    obtain ⟨c0, hx0, hy0, _⟩ := all 0
    obtain ⟨c3, hx3, hy3, _⟩ := all 3
    simp only [Fin.val_zero, Nat.cast_zero, zero_mul, mul_one, add_zero] at hx0 hy0
    have h3v : ((3 : Fin 4) : Int) = 3 := rfl
    rw [h3v, mul_one] at hx3
    rw [h3v] at hy3
    have hx01 : x = 0 ∨ x = 1 := diag_x01 hx0 hx3
    have bad_diag (c0n r0n lm : Nat) (up : Bool)
        (hc0n : c0n ≤ 1) (hr3 : up = false → 3 ≤ r0n)
        (hxn : x = c0n) (hyn : y = r0n) (hdyn : dy = if up then 1 else -1)
        (hlmOk : diagLmOk c0n r0n lm up = true)
        (hchk : (gaps5 d a &&& lm == 0 || !crossBadPair h d (a &&& visMask) a c0n r0n up lm) = true) :
        False := by
      subst hxn hyn hdyn
      have hlm := diagLmOk_iff hc0n hlmOk
      have hgl : (gaps5 d a &&& lm != 0) = true := by
        have hck := fin_val_of_int_add hx
        have hrk := diag_rm_toNat r0n up hr3 k
        have hk4 := diag_rm_lt4_of_int hr3 k hylt
        apply land_ne_zero_of_testBit (k := 6 * (c0n + k.val) + (if up then r0n + k.val else r0n - k.val))
        · rw [← hck, ← hrk]; exact hgap_bit
        · exact (hlm _).mpr ⟨k, hk4, rfl⟩
      have hgl_f : (gaps5 d a &&& lm == 0) = false := by
        simp only [bne_iff_ne, ne_eq] at hgl; exact beq_false_of_ne hgl
      rw [hgl_f, Bool.false_or, Bool.not_eq_true'] at hchk
      have hav : (((a &&& visMask) &&& lm) == lm) = true := by
        apply land_eq_mask_of_forall
        intro j hj
        obtain ⟨m, hm4, rfl⟩ := (hlm j).mp hj
        obtain ⟨cm, hxm, _, hltm, _⟩ := all m
        have hcm := fin_val_of_int_add hxm
        have hrm := diag_rm_toNat r0n up hr3 m
        rw [← hcm, ← hrm]
        exact (hm.av_bit _).mpr ⟨cm, _, by rw [hrm]; exact hm4, rfl, hltm (diag_rm_lt4_int hr3 m hm4)⟩
      have hi_ok (m : Fin 4) :
          (Nat.blt (if up then r0n + m.val else r0n - m.val) 4 ||
           possHigh5 h d (a &&& visMask) a (c0n + m.val) (if up then r0n + m.val else r0n - m.val)) = true := by
        by_cases hlt4 : (if up then r0n + m.val else r0n - m.val) < 4
        · simp [Nat.blt_eq.mpr hlt4]
        · rw [Bool.or_eq_true]; right
          obtain ⟨cm, hxm, _, _, hgem⟩ := all m
          have hcm := fin_val_of_int_add hxm
          have hrm := diag_rm_toNat r0n up hr3 m
          rw [← hcm, ← hrm]
          exact possHigh5_of_possHigh4 hm cm (by rw [hrm]; exact Nat.le_of_not_lt hlt4) (hgem (diag_rm_ge4_int hr3 m hlt4))
      have hbad : crossBadPair h d (a &&& visMask) a c0n r0n up lm = true := by
        unfold crossBadPair
        simp only [Bool.and_eq_true]
        refine ⟨hav, ⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩⟩
        · cases up <;> simpa using hi_ok 0
        · cases up <;> simpa using hi_ok 1
        · cases up <;> simpa using hi_ok 2
        · cases up <;> simpa using hi_ok 3
      rw [hbad] at hchk; cases hchk
    obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h01, h02⟩, h03⟩, h11⟩, h12⟩, h13⟩, h04⟩, h05⟩, h06⟩, h14⟩, h15⟩, h16⟩ := hok2
    rcases diag_y_pair hdy hy0 hy3 hy_hi hylt with ⟨rfl, hy13⟩ | ⟨rfl, hy46⟩
    · rcases hx01 with rfl | rfl <;> rcases hy13 with rfl | rfl | rfl
      · exact bad_diag 0 1 33026 true (by decide) (by intro h; cases h) rfl rfl rfl (by decide +kernel) h01
      · exact bad_diag 0 2 516 true (by decide) (by intro h; cases h) rfl rfl rfl (by decide +kernel) h02
      · exact bad_diag 0 3 8 true (by decide) (by intro h; cases h) rfl rfl rfl (by decide +kernel) h03
      · exact bad_diag 1 1 2113664 true (by decide) (by intro h; cases h) rfl rfl rfl (by decide +kernel) h11
      · exact bad_diag 1 2 33024 true (by decide) (by intro h; cases h) rfl rfl rfl (by decide +kernel) h12
      · exact bad_diag 1 3 512 true (by decide) (by intro h; cases h) rfl rfl rfl (by decide +kernel) h13
    · rcases hx01 with rfl | rfl <;> rcases hy46 with rfl | rfl | rfl
      · exact bad_diag 0 4 541184 false (by decide) (fun _ => by decide) rfl rfl rfl (by decide +kernel) h04
      · exact bad_diag 0 5 1081344 false (by decide) (fun _ => by decide) rfl rfl rfl (by decide +kernel) h05
      · exact bad_diag 0 6 2097152 false (by decide) (fun _ => by decide) rfl rfl rfl (by decide +kernel) h06
      · exact bad_diag 1 4 34635776 false (by decide) (fun _ => by decide) rfl rfl rfl (by decide +kernel) h14
      · exact bad_diag 1 5 69206016 false (by decide) (fun _ => by decide) rfl rfl rfl (by decide +kernel) h15
      · exact bad_diag 1 6 134217728 false (by decide) (fun _ => by decide) rfl rfl rfl (by decide +kernel) h16

lemma clearFreeze5_no_four {tgt : Player} {W : Board 5} {h : H5} {d a : Nat}
    (hm : Match5 tgt W h d a) (hok : clearFreeze5 d a = true) :
    ¬HasFour 4 W (opponent tgt) := by
  unfold clearFreeze5 at hok
  simp only [Bool.and_eq_true, Bool.not_eq_true'] at hok
  intro hf
  have := hm.hasFour_opp_iff.mpr hf
  rw [this] at hok; cases hok.1

lemma clearFreeze5_sound {tgt : Player} {W : Board 5} {h : H5} {d a : Nat}
    (hm : Match5 tgt W h d a) (hok : clearFreeze5 d a = true) :
    ClearFreeze4 tgt W := by
  intro x y dx dy cand k c hx hylt hgap
  unfold clearFreeze5 at hok
  simp only [Bool.and_eq_true, Bool.not_eq_true'] at hok
  have hok2 := hok.2
  have hgap_bit : (gaps5 d a).testBit (6 * c.val + (y + (k : Int) * dy).toNat) = true := by
    rcases hgap with ⟨hr1, hr4, hs, hnd⟩
    exact (hm.gaps_bit c hr1 hr4).mpr ⟨hr1, hr4, hs, hnd⟩
  by_cases hg0 : gaps5 d a = 0
  · rw [hg0, Nat.zero_testBit] at hgap_bit; cases hgap_bit
  · simp only [hg0, beq_iff_eq, ite_false, Bool.and_eq_true] at hok2
    rcases cand with ⟨⟨rfl, hdy⟩, ⟨k_hi, hy_hi⟩, all⟩
    obtain ⟨c0, hx0, hy0, _⟩ := all 0
    obtain ⟨c3, hx3, hy3, _⟩ := all 3
    simp only [Fin.val_zero, Nat.cast_zero, zero_mul, mul_one, add_zero] at hx0 hy0
    have h3v : ((3 : Fin 4) : Int) = 3 := rfl
    rw [h3v, mul_one] at hx3
    rw [h3v] at hy3
    have hx01 : x = 0 ∨ x = 1 := diag_x01 hx0 hx3
    have bad_diag (c0n r0n lm : Nat) (up : Bool)
        (hc0n : c0n ≤ 1) (hr3 : up = false → 3 ≤ r0n)
        (hxn : x = c0n) (hyn : y = r0n) (hdyn : dy = if up then 1 else -1)
        (hlmOk : diagLmOk c0n r0n lm up = true)
        (hchk : (gaps5 d a &&& lm == 0 || !crossBadFreeze d (a &&& visMask) c0n r0n up lm) = true) :
        False := by
      subst hxn hyn hdyn
      have hlm := diagLmOk_iff hc0n hlmOk
      have hgl : (gaps5 d a &&& lm != 0) = true := by
        have hck := fin_val_of_int_add hx
        have hrk := diag_rm_toNat r0n up hr3 k
        have hk4 := diag_rm_lt4_of_int hr3 k hylt
        apply land_ne_zero_of_testBit (k := 6 * (c0n + k.val) + (if up then r0n + k.val else r0n - k.val))
        · rw [← hck, ← hrk]; exact hgap_bit
        · exact (hlm _).mpr ⟨k, hk4, rfl⟩
      have hgl_f : (gaps5 d a &&& lm == 0) = false := by
        simp only [bne_iff_ne, ne_eq] at hgl; exact beq_false_of_ne hgl
      rw [hgl_f, Bool.false_or, Bool.not_eq_true'] at hchk
      have hav : (((a &&& visMask) &&& lm) == lm) = true := by
        apply land_eq_mask_of_forall
        intro j hj
        obtain ⟨m, hm4, rfl⟩ := (hlm j).mp hj
        obtain ⟨cm, hxm, _, hltm, _⟩ := all m
        have hcm := fin_val_of_int_add hxm
        have hrm := diag_rm_toNat r0n up hr3 m
        rw [← hcm, ← hrm]
        exact (hm.av_bit _).mpr ⟨cm, _, by rw [hrm]; exact hm4, rfl, hltm (diag_rm_lt4_int hr3 m hm4)⟩
      have hi_ok (m : Fin 4) :
          ((if up then r0n + m.val else r0n - m.val) != 4 ||
           d.testBit (6 * (c0n + m.val) + 3)) = true := by
        by_cases he4 : (if up then r0n + m.val else r0n - m.val) = 4
        · rw [Bool.or_eq_true]; right
          obtain ⟨cm, hxm, _, _, heq4⟩ := all m
          have hcm := fin_val_of_int_add hxm
          rw [← hcm]
          exact (hm.dbit_cell cm (by decide)).mpr (heq4 (diag_rm_eq4_int hr3 m he4))
        · simp [bne_iff_ne, he4]
      have hbad : crossBadFreeze d (a &&& visMask) c0n r0n up lm = true := by
        unfold crossBadFreeze
        simp only [Bool.and_eq_true]
        refine ⟨hav, ⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩⟩
        · cases up <;> simpa using hi_ok 0
        · cases up <;> simpa using hi_ok 1
        · cases up <;> simpa using hi_ok 2
        · cases up <;> simpa using hi_ok 3
      rw [hbad] at hchk; cases hchk
    obtain ⟨⟨⟨⟨⟨⟨⟨h02, h03⟩, h12⟩, h13⟩, h05⟩, h06⟩, h15⟩, h16⟩ := hok2
    rcases diag_y_freeze hdy hy0 hy3 hy_hi hylt with ⟨rfl, hy23⟩ | ⟨rfl, hy56⟩
    · rcases hx01 with rfl | rfl <;> rcases hy23 with rfl | rfl
      · exact bad_diag 0 2 516 true (by decide) (by intro h; cases h) rfl rfl rfl (by decide +kernel) h02
      · exact bad_diag 0 3 8 true (by decide) (by intro h; cases h) rfl rfl rfl (by decide +kernel) h03
      · exact bad_diag 1 2 33024 true (by decide) (by intro h; cases h) rfl rfl rfl (by decide +kernel) h12
      · exact bad_diag 1 3 512 true (by decide) (by intro h; cases h) rfl rfl rfl (by decide +kernel) h13
    · rcases hx01 with rfl | rfl <;> rcases hy56 with rfl | rfl
      · exact bad_diag 0 5 1081344 false (by decide) (fun _ => by decide) rfl rfl rfl (by decide +kernel) h05
      · exact bad_diag 0 6 2097152 false (by decide) (fun _ => by decide) rfl rfl rfl (by decide +kernel) h06
      · exact bad_diag 1 5 69206016 false (by decide) (fun _ => by decide) rfl rfl rfl (by decide +kernel) h15
      · exact bad_diag 1 6 134217728 false (by decide) (fun _ => by decide) rfl rfl rfl (by decide +kernel) h16

/-! ### 4. Ultra-Fast `safeForever5` (29 Single `Nat.land` Checks) -/

def safeLowLines (d : Nat) : Bool :=
  (d &&& 15 != 0) && (d &&& 960 != 0) && (d &&& 61440 != 0) &&
  (d &&& 3932160 != 0) && (d &&& 251658240 != 0) &&
  (d &&& 266305 != 0) && (d &&& 532610 != 0) && (d &&& 1065220 != 0) && (d &&& 2130440 != 0) &&
  (d &&& 17043520 != 0) && (d &&& 34087040 != 0) && (d &&& 68174080 != 0) && (d &&& 136348160 != 0) &&
  (d &&& 2113665 != 0) && (d &&& 135274560 != 0) && (d &&& 270600 != 0) && (d &&& 17318400 != 0)

def safeCrossMask (d lm bm : Nat) : Bool :=
  (d &&& lm != 0) || ((d &&& bm) == bm)

def safeForever5 (d : Nat) : Bool :=
  safeLowLines d &&
  safeCrossMask d 33026 16513 && safeCrossMask d 516 258 && safeCrossMask d 8 4 &&
  safeCrossMask d 2113664 1056832 && safeCrossMask d 33024 16512 && safeCrossMask d 512 256 &&
  safeCrossMask d 541184 270592 && safeCrossMask d 1081344 540672 && safeCrossMask d 2097152 1048576 &&
  safeCrossMask d 34635776 17317888 && safeCrossMask d 69206016 34603008 && safeCrossMask d 134217728 67108864

private lemma safeCrossMask_mono {d c r lm bm : Nat} (h : safeCrossMask d lm bm = true) :
    safeCrossMask (addVis5 d c r) lm bm = true := by
  unfold safeCrossMask at h ⊢
  simp only [Bool.or_eq_true] at h ⊢
  rcases h with hl | hb
  · exact .inl (land_ne_zero_mono hl)
  · exact .inr (land_eq_mask_mono hb)

private lemma bool_and_mono {a b a' b' : Bool}
    (h : (a && b) = true) (ha : a = true → a' = true) (hb : b = true → b' = true) :
    (a' && b') = true := by
  cases a <;> cases b <;> simp_all

private lemma safeLowLines_mono {d c r : Nat} (h : safeLowLines d = true) :
    safeLowLines (addVis5 d c r) = true := by
  unfold safeLowLines at h ⊢
  repeat (refine bool_and_mono h ?_ (fun x => land_ne_zero_mono x); intro h)
  exact land_ne_zero_mono h

lemma safeForever5_mono {d c r : Nat} (h : safeForever5 d = true) :
    safeForever5 (addVis5 d c r) = true := by
  unfold safeForever5 at h ⊢
  repeat (refine bool_and_mono h ?_ (fun x => safeCrossMask_mono x); intro h)
  exact safeLowLines_mono h

private def lowMaskHas (c0 r0 dir j : Nat) : Bool :=
  let f (m : Nat) : Bool :=
    let c := if dir == 0 then c0 else c0 + m
    let r := if dir == 0 then r0 + m else if dir == 1 then r0 else if dir == 2 then r0 + m else r0 - m
    Nat.blt c 5 && Nat.blt r 4 && (j == 6 * c + r)
  f 0 || f 1 || f 2 || f 3

private def lowMaskOk (c0 r0 dir mask : Nat) : Bool :=
  Nat.blt mask (2 ^ 30) &&
  allLt 30 (fun j => !mask.testBit j || lowMaskHas c0 r0 dir j)

private lemma lowMaskOk_sound {c0 r0 dir mask : Nat} (hok : lowMaskOk c0 r0 dir mask = true)
    {j : Nat} (hmj : mask.testBit j = true) :
    ∃ (c : Fin 5) (r : Fin 4) (m : Fin 4),
      c.val = (if dir = 0 then c0 else c0 + m.val) ∧
      r.val = (if dir = 0 then r0 + m.val else if dir = 1 then r0 else if dir = 2 then r0 + m.val else r0 - m.val) ∧
      j = 6 * c.val + r.val := by
  unfold lowMaskOk at hok
  simp only [Bool.and_eq_true, Nat.blt_eq] at hok
  obtain ⟨hlt30, hall⟩ := hok
  have hj30 : j < 30 := by
    by_contra hge
    have hlt : mask < 2 ^ j := Nat.lt_of_lt_of_le hlt30 (Nat.pow_le_pow_right (by omega) (by omega))
    rw [Nat.testBit_lt_two_pow hlt] at hmj; cases hmj
  have h1 := allLt_sound hall j hj30
  rw [hmj] at h1
  simp only [Bool.not_true, Bool.false_or] at h1
  unfold lowMaskHas at h1
  dsimp only at h1
  simp only [Bool.or_eq_true, Bool.and_eq_true, Nat.blt_eq, beq_iff_eq] at h1
  rcases h1 with (((⟨⟨hc, hr⟩, hj⟩ | ⟨⟨hc, hr⟩, hj⟩) | ⟨⟨hc, hr⟩, hj⟩) | ⟨⟨hc, hr⟩, hj⟩)
  · exact ⟨⟨_, hc⟩, ⟨_, hr⟩, 0, rfl, rfl, hj⟩
  · exact ⟨⟨_, hc⟩, ⟨_, hr⟩, 1, rfl, rfl, hj⟩
  · exact ⟨⟨_, hc⟩, ⟨_, hr⟩, 2, rfl, rfl, hj⟩
  · exact ⟨⟨_, hc⟩, ⟨_, hr⟩, 3, rfl, rfl, hj⟩

lemma safeForever5_no_four {tgt : Player} {V : Board 5} {h : H5} {d a : Nat}
    (hm : Match5 tgt V h d a) (hsf : safeForever5 d = true) :
    ¬HasFour 4 V (opponent tgt) := by
  have hne : tgt ≠ opponent tgt := player_ne_opponent tgt
  have kill_line {x y dx dy : Int} (df : HasFourDir 4 V (opponent tgt) x y dx dy)
      {c0 r0 dir mask : Nat} (hbit : (d &&& mask != 0) = true)
      (hok : lowMaskOk c0 r0 dir mask = true)
      (hx : x = c0) (hy : y = r0)
      (hd : (dir = 0 ∧ dx = 0 ∧ dy = 1) ∨ (dir = 1 ∧ dx = 1 ∧ dy = 0) ∨
            (dir = 2 ∧ dx = 1 ∧ dy = 1) ∨ (dir = 3 ∧ dx = 1 ∧ dy = -1 ∧ 3 ≤ r0)) : False := by
    obtain ⟨j, hdj, hmj⟩ := testBit_of_land_ne_zero hbit
    obtain ⟨c, r, m, hc, hr, hjv⟩ := lowMaskOk_sound hok hmj
    obtain ⟨cm, hxcm, _, _, hsm⟩ := cellAtInt_some (df m)
    have ecm : cm = c := by
      rcases hd with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, _⟩
      · simp only [hx, mul_zero, add_zero, ↓reduceIte] at hc hxcm
        exact Fin.ext ((Int.ofNat.inj hxcm).symm.trans hc.symm)
      · simp only [hx, ite_eq_right (by decide : ¬(1 = 0))] at hc hxcm
        exact Fin.ext ((fin_val_of_int_add hxcm).trans hc.symm)
      · simp only [hx, ite_eq_right (by decide : ¬(2 = 0))] at hc hxcm
        exact Fin.ext ((fin_val_of_int_add hxcm).trans hc.symm)
      · simp only [hx, ite_eq_right (by decide : ¬(3 = 0))] at hc hxcm
        exact Fin.ext ((fin_val_of_int_add hxcm).trans hc.symm)
    rw [ecm] at hsm
    have hrm : (y + (m : Int) * dy).toNat = r.val := by
      rcases hd with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, hr3⟩
      · simp only [hy, ↓reduceIte] at hr ⊢
        simpa [hr] using diag_rm_toNat r0 true (fun h => Bool.noConfusion h) m
      · simp only [hy, mul_zero, add_zero, ite_eq_right (by decide : ¬(1 = 0)), ↓reduceIte] at hr ⊢
        exact hr.symm
      · simp only [hy, ite_eq_right (by decide : ¬(2 = 0)), ite_eq_right (by decide : ¬(2 = 1)), ↓reduceIte] at hr ⊢
        simpa [hr] using diag_rm_toNat r0 true (fun h => Bool.noConfusion h) m
      · simp only [hy, ite_eq_right (by decide : ¬(3 = 0)), ite_eq_right (by decide : ¬(3 = 1)), ite_eq_right (by decide : ¬(3 = 2))] at hr ⊢
        simpa [hr] using diag_rm_toNat r0 false (fun _ => hr3) m
    rw [hrm] at hsm
    have hd_stone : stone (V c) r.val = some tgt := (hm.dbit_cell c r.isLt).mp (by rwa [← hjv])
    rw [hd_stone] at hsm; exact hne (Option.some.inj hsm)
  have hlow : safeLowLines d = true := by
    unfold safeForever5 at hsf; simp only [Bool.and_eq_true] at hsf
    exact hsf.1.1.1.1.1.1.1.1.1.1.1.1
  unfold safeLowLines at hlow
  simp only [Bool.and_eq_true] at hlow
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨v0, v1⟩, v2⟩, v3⟩, v4⟩, h00⟩, h01⟩, h02⟩, h03⟩, h10⟩, h11⟩, h12⟩, h13⟩, du0⟩, du1⟩, dd0⟩, dd1⟩ := hlow
  rintro (⟨x, y, df⟩ | ⟨x, y, df⟩ | ⟨x, y, df⟩ | ⟨x, y, df⟩)
  · obtain ⟨c0, hx0, hy0l, _, _⟩ := cellAtInt_some (df 0)
    obtain ⟨_, _, _, hy3u, _⟩ := cellAtInt_some (df 3)
    simp only [Fin.val_zero, Nat.cast_zero, mul_zero, mul_one, add_zero] at hx0 hy0l
    have h3v : ((3 : Fin 4) : Int) = 3 := rfl
    rw [h3v, mul_one] at hy3u
    obtain ⟨rfl, hx⟩ := low_vert_bounds hx0 hy0l hy3u
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · exact kill_line df v0 (by decide +kernel : lowMaskOk 0 0 0 15 = true) rfl rfl (.inl ⟨rfl, rfl, rfl⟩)
    · exact kill_line df v1 (by decide +kernel : lowMaskOk 1 0 0 960 = true) rfl rfl (.inl ⟨rfl, rfl, rfl⟩)
    · exact kill_line df v2 (by decide +kernel : lowMaskOk 2 0 0 61440 = true) rfl rfl (.inl ⟨rfl, rfl, rfl⟩)
    · exact kill_line df v3 (by decide +kernel : lowMaskOk 3 0 0 3932160 = true) rfl rfl (.inl ⟨rfl, rfl, rfl⟩)
    · exact kill_line df v4 (by decide +kernel : lowMaskOk 4 0 0 251658240 = true) rfl rfl (.inl ⟨rfl, rfl, rfl⟩)
  · obtain ⟨c0, hx0, hy0l, hy0u, _⟩ := cellAtInt_some (df 0)
    obtain ⟨c3, hx3, _, _, _⟩ := cellAtInt_some (df 3)
    simp only [Fin.val_zero, Nat.cast_zero, mul_zero, mul_one, add_zero] at hx0 hy0l hy0u
    have h3v : ((3 : Fin 4) : Int) = 3 := rfl
    rw [h3v, mul_one] at hx3
    obtain ⟨hx01, hy03⟩ := low_horiz_bounds hx0 hx3 hy0l hy0u
    rcases hx01 with rfl | rfl <;> rcases hy03 with rfl | rfl | rfl | rfl
    · exact kill_line df h00 (by decide +kernel : lowMaskOk 0 0 1 266305 = true) rfl rfl (.inr (.inl ⟨rfl, rfl, rfl⟩))
    · exact kill_line df h01 (by decide +kernel : lowMaskOk 0 1 1 532610 = true) rfl rfl (.inr (.inl ⟨rfl, rfl, rfl⟩))
    · exact kill_line df h02 (by decide +kernel : lowMaskOk 0 2 1 1065220 = true) rfl rfl (.inr (.inl ⟨rfl, rfl, rfl⟩))
    · exact kill_line df h03 (by decide +kernel : lowMaskOk 0 3 1 2130440 = true) rfl rfl (.inr (.inl ⟨rfl, rfl, rfl⟩))
    · exact kill_line df h10 (by decide +kernel : lowMaskOk 1 0 1 17043520 = true) rfl rfl (.inr (.inl ⟨rfl, rfl, rfl⟩))
    · exact kill_line df h11 (by decide +kernel : lowMaskOk 1 1 1 34087040 = true) rfl rfl (.inr (.inl ⟨rfl, rfl, rfl⟩))
    · exact kill_line df h12 (by decide +kernel : lowMaskOk 1 2 1 68174080 = true) rfl rfl (.inr (.inl ⟨rfl, rfl, rfl⟩))
    · exact kill_line df h13 (by decide +kernel : lowMaskOk 1 3 1 136348160 = true) rfl rfl (.inr (.inl ⟨rfl, rfl, rfl⟩))
  · obtain ⟨c0, hx0, hy0l, _, _⟩ := cellAtInt_some (df 0)
    obtain ⟨c3, hx3, _, hy3u, _⟩ := cellAtInt_some (df 3)
    simp only [Fin.val_zero, Nat.cast_zero, zero_mul, add_zero] at hx0 hy0l
    have h3v : ((3 : Fin 4) : Int) = 3 := rfl
    rw [h3v, mul_one] at hx3 hy3u
    obtain ⟨rfl, hx01⟩ := low_diagU_bounds hx0 hx3 hy0l hy3u
    rcases hx01 with rfl | rfl
    · exact kill_line df du0 (by decide +kernel : lowMaskOk 0 0 2 2113665 = true) rfl rfl (.inr (.inr (.inl ⟨rfl, rfl, rfl⟩)))
    · exact kill_line df du1 (by decide +kernel : lowMaskOk 1 0 2 135274560 = true) rfl rfl (.inr (.inr (.inl ⟨rfl, rfl, rfl⟩)))
  · obtain ⟨c0, hx0, _, hy0u, _⟩ := cellAtInt_some (df 0)
    obtain ⟨c3, hx3, hy3l, _, _⟩ := cellAtInt_some (df 3)
    simp only [Fin.val_zero, Nat.cast_zero, zero_mul, add_zero] at hx0 hy0u
    have h3v : ((3 : Fin 4) : Int) = 3 := rfl
    rw [h3v, mul_one] at hx3
    rw [h3v] at hy3l
    obtain ⟨rfl, hx01⟩ := low_diagD_bounds hx0 hx3 hy0u (by simpa [mul_neg, mul_one, sub_eq_add_neg] using hy3l)
    rcases hx01 with rfl | rfl
    · exact kill_line df dd0 (by decide +kernel : lowMaskOk 0 3 3 270600 = true) rfl rfl (.inr (.inr (.inr ⟨rfl, rfl, rfl, by decide⟩)))
    · exact kill_line df dd1 (by decide +kernel : lowMaskOk 1 3 3 17318400 = true) rfl rfl (.inr (.inr (.inr ⟨rfl, rfl, rfl, by decide⟩)))

private def diagBmOk (c0n r0n bm : Nat) (up : Bool) : Bool :=
  let f (m : Nat) : Bool :=
    let rm := if up then r0n + m else r0n - m
    !Nat.blt rm 4 || bm.testBit (6 * (c0n + m) + (rm - 1))
  f 0 && f 1 && f 2 && f 3

private lemma diagBmOk_sound {c0n r0n bm : Nat} {up : Bool} (hok : diagBmOk c0n r0n bm up = true) :
    ∀ m : Fin 4,
      let rm := if up then r0n + m.val else r0n - m.val
      rm < 4 → bm.testBit (6 * (c0n + m.val) + (rm - 1)) = true := by
  unfold diagBmOk at hok
  dsimp only at hok
  simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at hok
  obtain ⟨⟨⟨h0, h1⟩, h2⟩, h3⟩ := hok
  intro m
  dsimp only
  intro hlt
  have step {x b : Bool} (h : x = false ∨ b = true) (hx : x = true) : b = true := by
    rcases h with hf | ht; rw [hx] at hf; cases hf; exact ht
  fin_cases m
  · exact step h0 (Nat.blt_eq.mpr hlt)
  · exact step h1 (Nat.blt_eq.mpr hlt)
  · exact step h2 (Nat.blt_eq.mpr hlt)
  · exact step h3 (Nat.blt_eq.mpr hlt)

private lemma safeForever5_no_cross_gap {tgt : Player} {V : Board 5} {h : H5} {d a : Nat}
    (hm : Match5 tgt V h d a) (hsf : safeForever5 d = true)
    {x y dx dy : Int} (hdir : Dir dx dy)
    (hhi : ∃ k_hi : Fin 4, 4 ≤ y + (k_hi : Int) * dy)
    (hall : ∀ m : Fin 4, ∃ cm : Fin 5, x + (m : Int) * dx = cm.val ∧ 0 ≤ y + (m : Int) * dy ∧
      (y + (m : Int) * dy < 4 → stone (V cm) (y + (m : Int) * dy).toNat = some (opponent tgt)))
    {k : Fin 4} {c : Fin 5} (hx : x + (k : Int) * dx = c.val)
    (hylt : y + (k : Int) * dy < 4) (hgap : Gap4 tgt V c (y + (k : Int) * dy).toNat) : False := by
  have hne : tgt ≠ opponent tgt := player_ne_opponent tgt
  rcases hdir with ⟨rfl, hdy⟩
  obtain ⟨k_hi, hy_hi⟩ := hhi
  obtain ⟨c0, hx0, hy0, _⟩ := hall 0
  obtain ⟨c3, hx3, hy3, _⟩ := hall 3
  simp only [Fin.val_zero, Nat.cast_zero, zero_mul, mul_one, add_zero] at hx0 hy0
  have h3v : ((3 : Fin 4) : Int) = 3 := rfl
  rw [h3v, mul_one] at hx3
  rw [h3v] at hy3
  have hx01 : x = 0 ∨ x = 1 := diag_x01 hx0 hx3
  have kill_diag (c0n r0n lm bm : Nat) (up : Bool)
      (hc0n : c0n ≤ 1) (hr3 : up = false → 3 ≤ r0n)
      (hxn : x = c0n) (hyn : y = r0n) (hdyn : dy = if up then 1 else -1)
      (hlmOk : diagLmOk c0n r0n lm up = true)
      (hbmOk : diagBmOk c0n r0n bm up = true)
      (hsc : safeCrossMask d lm bm = true) : False := by
    subst hxn hyn hdyn
    unfold safeCrossMask at hsc
    simp only [Bool.or_eq_true] at hsc
    rcases hsc with hblk | hsup
    · obtain ⟨j, hdj, hlj⟩ := testBit_of_land_ne_zero hblk
      obtain ⟨m, hm4, rfl⟩ := (diagLmOk_iff hc0n hlmOk j).mp hlj
      obtain ⟨cm, hxm, _, hltm⟩ := hall m
      have hcm := fin_val_of_int_add hxm
      have hrm := diag_rm_toNat r0n up hr3 m
      have hst_opp : stone (V cm) (if up then r0n + m.val else r0n - m.val) = some (opponent tgt) := by
        rw [← hrm]; exact hltm (diag_rm_lt4_int hr3 m hm4)
      have hst_def : stone (V cm) (if up then r0n + m.val else r0n - m.val) = some tgt :=
        (hm.dbit_cell cm hm4).mp (by rwa [hcm])
      rw [hst_def] at hst_opp; exact hne (Option.some.inj hst_opp)
    · have hrk := diag_rm_toNat r0n up hr3 k
      have hk4 := diag_rm_lt4_of_int hr3 k hylt
      have hbm_bit := diagBmOk_sound hbmOk k hk4
      have hd_bit := testBit_of_land_eq_mask hsup hbm_bit
      have hck := fin_val_of_int_add hx
      have hst_def : stone (V c) ((if up then r0n + k.val else r0n - k.val) - 1) = some tgt :=
        (hm.dbit_cell c (Nat.lt_of_le_of_lt (Nat.sub_le _ 1) hk4)).mp (by rwa [hck])
      rw [← hrk] at hst_def
      exact hgap.2.2.2 hst_def
  unfold safeForever5 at hsf
  simp only [Bool.and_eq_true] at hsf
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨_, c01⟩, c02⟩, c03⟩, c11⟩, c12⟩, c13⟩, c04⟩, c05⟩, c06⟩, c14⟩, c15⟩, c16⟩ := hsf
  rcases diag_y_pair hdy hy0 hy3 hy_hi hylt with ⟨rfl, hy13⟩ | ⟨rfl, hy46⟩
  · rcases hx01 with rfl | rfl <;> rcases hy13 with rfl | rfl | rfl
    · exact kill_diag 0 1 33026 16513 true (by decide) (by intro h; cases h) rfl rfl rfl (by decide +kernel) (by decide +kernel) c01
    · exact kill_diag 0 2 516 258 true (by decide) (by intro h; cases h) rfl rfl rfl (by decide +kernel) (by decide +kernel) c02
    · exact kill_diag 0 3 8 4 true (by decide) (by intro h; cases h) rfl rfl rfl (by decide +kernel) (by decide +kernel) c03
    · exact kill_diag 1 1 2113664 1056832 true (by decide) (by intro h; cases h) rfl rfl rfl (by decide +kernel) (by decide +kernel) c11
    · exact kill_diag 1 2 33024 16512 true (by decide) (by intro h; cases h) rfl rfl rfl (by decide +kernel) (by decide +kernel) c12
    · exact kill_diag 1 3 512 256 true (by decide) (by intro h; cases h) rfl rfl rfl (by decide +kernel) (by decide +kernel) c13
  · rcases hx01 with rfl | rfl <;> rcases hy46 with rfl | rfl | rfl
    · exact kill_diag 0 4 541184 270592 false (by decide) (fun _ => by decide) rfl rfl rfl (by decide +kernel) (by decide +kernel) c04
    · exact kill_diag 0 5 1081344 540672 false (by decide) (fun _ => by decide) rfl rfl rfl (by decide +kernel) (by decide +kernel) c05
    · exact kill_diag 0 6 2097152 1048576 false (by decide) (fun _ => by decide) rfl rfl rfl (by decide +kernel) (by decide +kernel) c06
    · exact kill_diag 1 4 34635776 17317888 false (by decide) (fun _ => by decide) rfl rfl rfl (by decide +kernel) (by decide +kernel) c14
    · exact kill_diag 1 5 69206016 34603008 false (by decide) (fun _ => by decide) rfl rfl rfl (by decide +kernel) (by decide +kernel) c15
    · exact kill_diag 1 6 134217728 67108864 false (by decide) (fun _ => by decide) rfl rfl rfl (by decide +kernel) (by decide +kernel) c16

lemma safeForever5_clear {tgt : Player} {V : Board 5} {h : H5} {d a : Nat}
    (hm : Match5 tgt V h d a) (hsf : safeForever5 d = true) : Clear4 tgt V := by
  intro x y dx dy lc k c hx hlt hgap
  rcases lc with ⟨hd, hhi, all⟩
  exact safeForever5_no_cross_gap hm hsf hd hhi
    (fun m => let ⟨cm, hxm, hy0, hltm, _⟩ := all m; ⟨cm, hxm, hy0, hltm⟩)
    hx hlt hgap

lemma safeForever5_clearFreeze {tgt : Player} {W : Board 5} {h : H5} {d a : Nat}
    (hm : Match5 tgt W h d a) (hsf : safeForever5 d = true) : ClearFreeze4 tgt W := by
  intro x y dx dy cand k c hx hlt hgap
  rcases cand with ⟨hd, ⟨khi, hyhi⟩, all⟩
  exact safeForever5_no_cross_gap hm hsf hd ⟨khi, by omega⟩
    (fun m => let ⟨cm, hxm, hy0, hltm, _⟩ := all m; ⟨cm, hxm, hy0, hltm⟩)
    hx hlt hgap

/-! ### 5. Fast `oppAllClear`, `defThreatAt`, `isFork3`, `isLineThreat`, and `oneColLeftLoop` -/

def oppStepClear (h : H5) (d a c : Nat) : Bool :=
  if Nat.blt (h.get c) 5 then clearPair5 (h.bump c) d (add5 a c (h.get c)) else true

def oppAllClear (h : H5) (d a : Nat) : Bool :=
  oppStepClear h d a 0 && oppStepClear h d a 1 && oppStepClear h d a 2 &&
  oppStepClear h d a 3 && oppStepClear h d a 4

lemma oppAllClear_at {h : H5} {d a : Nat} (hok : oppAllClear h d a = true)
    (i : Fin 5) (hlt : h.get i.val < 5) :
    clearPair5 (h.bump i.val) d (add5 a i.val (h.get i.val)) = true := by
  unfold oppAllClear oppStepClear at hok
  simp only [Bool.and_eq_true] at hok
  have hbl : Nat.blt (h.get i.val) 5 = true := Nat.blt_eq.mpr hlt
  fin_cases i
  · simpa [hbl] using hok.1.1.1.1
  · simpa [hbl] using hok.1.1.1.2
  · simpa [hbl] using hok.1.1.2
  · simpa [hbl] using hok.1.2
  · simpa [hbl] using hok.2

def defThreatAt (h : H5) (d c : Nat) : Bool :=
  Nat.blt (h.get c) 4 && hasFourVis (addVis5 d c (h.get c))

def isFork3Pair (h : H5) (d a c1 c2 : Nat) : Bool :=
  Nat.blt c1 5 && Nat.blt c2 5 && (c1 != c2) &&
  defThreatAt h d c1 && defThreatAt h d c2 &&
  clearPair5 h d a && oppAllClear h d a

lemma defThreatAt_win_after_opp {tgt : Player} {V : Board 5} {h : H5} {d a : Nat}
    (hm : Match5 tgt V h d a) {i t : Fin 5} (hne : i ≠ t) (hi : h.get i.val < 5)
    (ht : defThreatAt h d t.val = true) :
    Legal 5 (play V i (opponent tgt)) t ∧
    HasFour 4 (play (play V i (opponent tgt)) t tgt) tgt := by
  unfold defThreatAt at ht
  simp only [Bool.and_eq_true, Nat.blt_eq] at ht
  obtain ⟨ht4, hwin⟩ := ht
  have hm1 := hm.play_opp i hi
  have h1t : (h.bump i.val).get t.val = h.get t.val := H5.get_bump_ne h i t hne.symm
  have hlt1 : (h.bump i.val).get t.val < 5 := by omega
  have hm2 := hm1.play_def t hlt1
  refine ⟨by unfold Legal; rw [hm1.len t]; omega, ?_⟩
  rw [← hm2.hasFour_def_iff, h1t]
  exact hwin

def isLineThreat (h : H5) (d a t : Nat) : Bool :=
  Nat.blt t 5 && defThreatAt h d t && clearPair5 h d a && oppAllClear h d a

def otherColsFull (h : H5) (c0 : Nat) : Bool :=
  (c0 == 0 || Nat.ble 5 h.h0) &&
  (c0 == 1 || Nat.ble 5 h.h1) &&
  (c0 == 2 || Nat.ble 5 h.h2) &&
  (c0 == 3 || Nat.ble 5 h.h3) &&
  (c0 == 4 || Nat.ble 5 h.h4)

def oneColLeftLoop (c0 : Nat) : Nat → H5 → Nat → Nat → Bool
  | 0, _, _, _ => false
  | fuel + 1, h, d, a =>
    if Nat.ble 5 (h.get c0) then clearFreeze5 d a
    else
      clearPair5 h d a &&
      let h1 := h.bump c0
      let a1 := add5 a c0 (h.get c0)
      clearPair5 h1 d a1 &&
      if Nat.ble 5 (h1.get c0) then clearFreeze5 d a1
      else
        let h2 := h1.bump c0
        let d2 := addVis5 d c0 (h1.get c0)
        hasFourVis d2 || oneColLeftLoop c0 fuel h2 d2 a1

lemma otherColsFull_eq {h : H5} {c0 i : Fin 5}
    (hof : otherColsFull h c0.val = true) (hi : h.get i.val < 5) : i = c0 := by
  unfold otherColsFull at hof
  simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, Nat.ble_eq] at hof
  fin_cases i
  · have := hof.1.1.1.1; simp [H5.get] at hi; rcases this with h0 | h5; exact Fin.ext h0.symm; omega
  · have := hof.1.1.1.2; simp [H5.get] at hi; rcases this with h0 | h5; exact Fin.ext h0.symm; omega
  · have := hof.1.1.2; simp [H5.get] at hi; rcases this with h0 | h5; exact Fin.ext h0.symm; omega
  · have := hof.1.2; simp [H5.get] at hi; rcases this with h0 | h5; exact Fin.ext h0.symm; omega
  · have := hof.2; simp [H5.get] at hi; rcases this with h0 | h5; exact Fin.ext h0.symm; omega

lemma otherColsFull_bump {h : H5} {c0 : Fin 5}
    (hof : otherColsFull h c0.val = true) : otherColsFull (h.bump c0.val) c0.val = true := by
  unfold otherColsFull at hof ⊢
  fin_cases c0 <;> simpa [H5.bump] using hof

lemma otherColsFull_full {h : H5} {c0 : Fin 5}
    (hof : otherColsFull h c0.val = true) (hge : 5 ≤ h.get c0.val) : isFull5 h = true := by
  unfold otherColsFull at hof
  unfold isFull5
  fin_cases c0 <;> simp only [H5.get] at hge <;>
    simpa [Nat.ble_eq.mpr hge] using hof

/-! ### 6. 128-Bit `Nat`-Packed `BlkTree`, Bit-Coded `OppCode` & `ReplyCode`, and `checkRange` -/

inductive BlkTree where
  | leaf (v : Nat) : BlkTree
  | node (l r : BlkTree) : BlkTree

def BlkTree.get : Nat → BlkTree → Nat → Nat
  | _, .leaf v, _ => v
  | 0, .node _ _, _ => 0
  | fuel + 1, .node l r, b =>
    if (b &&& 1) == 0 then l.get fuel (b >>> 1) else r.get fuel (b >>> 1)

structure PackedDag where
  N : Nat
  L : Nat
  entries : BlkTree
  lines : BlkTree

def mask128 : Nat := 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFF

def PackedDag.getEntry (dag : PackedDag) (k : Nat) : Nat :=
  let blk := dag.entries.get 8 (k >>> 6)
  (blk >>> ((k &&& 63) <<< 7)) &&& mask128

def PackedDag.getLine (dag : PackedDag) (k : Nat) : Nat :=
  let blk := dag.lines.get 8 (k >>> 6)
  (blk >>> ((k &&& 63) * 20)) &&& 0xFFFFF

def entryH (w : Nat) : H5 :=
  ⟨(w >>> 80) &&& 7, (w >>> 83) &&& 7, (w >>> 86) &&& 7, (w >>> 89) &&& 7, (w >>> 92) &&& 7⟩

def entryA (w : Nat) : Nat :=
  (w >>> 96) &&& 0x1FFFFFFF

def colFill4 : Nat → Nat
  | 0 => 0
  | 1 => 1
  | 2 => 3
  | 3 => 7
  | _ => 15

def fillVis5 (h : H5) : Nat :=
  colFill4 h.h0 ||| (colFill4 h.h1 <<< 6) ||| (colFill4 h.h2 <<< 12) |||
  (colFill4 h.h3 <<< 18) ||| (colFill4 h.h4 <<< 24)

def deriveD (h : H5) (a : Nat) : Nat :=
  fillVis5 h ^^^ (a &&& visMask)

def checkOppCode (dag : PackedDag) : Nat → H5 → Nat → Nat → Nat → Bool
  | 0, _, _, _, _ => false
  | fuel + 1, h, d, a, opp =>
    if Nat.ble 192 opp then
      let rel := opp - 192
      if Nat.blt rel dag.N then
        let w := dag.getEntry rel
        let eh := entryH w
        let ea := entryA w
        let ed := deriveD eh ea
        eh.beq h && (ed == d) && (ea == a)
      else
        let lidx := rel - dag.N
        Nat.blt lidx dag.L &&
        let lw := dag.getLine lidx
        let t := lw &&& 7
        let j := (lw >>> 3) &&& 7
        let nextOpp := lw >>> 6
        isLineThreat h d a t &&
        let h1 := h.bump t
        let a1 := add5 a t (h.get t)
        Nat.blt j 5 && Nat.blt (h1.get j) 5 && ((h.get t != 3) || (j == t)) &&
        checkOppCode dag fuel (h1.bump j) (addVis5 d j (h1.get j)) a1 nextOpp
    else if Nat.blt opp 8 then
      if opp == 0 then safeForever5 d
      else if opp == 1 then isFull5 h && clearFreeze5 d a
      else
        let c0 := opp - 2
        Nat.blt c0 5 && otherColsFull h c0 && oneColLeftLoop c0 4 h d a
    else if Nat.blt opp 64 then
      false
    else if Nat.blt opp 128 then
      isFork3Pair h d a ((opp >>> 3) &&& 7) (opp &&& 7)
    else
      let t := (opp >>> 3) &&& 7
      let j := opp &&& 7
      isLineThreat h d a t &&
      let h1 := h.bump t
      Nat.blt j 5 && Nat.blt (h1.get j) 4 && hasFourVis (addVis5 d j (h1.get j))

def checkReplyCode (dag : PackedDag) (h : H5) (d a i rc : Nat) : Bool :=
  let kind := rc &&& 7
  let arg := rc >>> 3
  if kind == 0 then
    Nat.ble 5 (h.get i)
  else if kind == 6 then
    let j := arg &&& 7
    let h1 := h.bump i
    let a1 := add5 a i (h.get i)
    Nat.blt (h.get i) 5 && clearPair5 h1 d a1 &&
    Nat.blt j 5 && Nat.blt (h1.get j) 4 && hasFourVis (addVis5 d j (h1.get j))
  else if Nat.ble kind 5 then
    let j := kind - 1
    let h1 := h.bump i
    let a1 := add5 a i (h.get i)
    Nat.blt (h.get i) 5 && clearPair5 h1 d a1 &&
    Nat.blt (h1.get j) 5 && ((h.get i != 3) || (j == i)) &&
    checkOppCode dag 5 (h1.bump j) (addVis5 d j (h1.get j)) a1 arg
  else
    false

def checkEntry (dag : PackedDag) (k : Nat) : Bool :=
  let w := dag.getEntry k
  let h := entryH w
  let a := entryA w
  let d := deriveD h a
  clearPair5 h d a &&
  !isFull5 h &&
  checkReplyCode dag h d a 0 (w &&& 0xFFFF) &&
  checkReplyCode dag h d a 1 ((w >>> 16) &&& 0xFFFF) &&
  checkReplyCode dag h d a 2 ((w >>> 32) &&& 0xFFFF) &&
  checkReplyCode dag h d a 3 ((w >>> 48) &&& 0xFFFF) &&
  checkReplyCode dag h d a 4 ((w >>> 64) &&& 0xFFFF)

def checkRange (dag : PackedDag) (lo : Nat) : Nat → Bool
  | 0 => true
  | len + 1 => checkEntry dag lo && checkRange dag (lo + 1) len

theorem checkRange_all {dag : PackedDag} {lo len : Nat}
    (ok : checkRange dag lo len = true) :
    ∀ k, lo ≤ k → k < lo + len → checkEntry dag k = true := by
  induction len generalizing lo with
  | zero => intro k h1 h2; omega
  | succ len ih =>
    simp only [checkRange, Bool.and_eq_true] at ok
    intro k h1 h2
    by_cases heq : k = lo
    · subst heq; exact ok.1
    · exact ih ok.2 k (by omega) (by omega)

theorem checkRange_append {dag : PackedDag} {lo len1 len2 : Nat}
    (h1 : checkRange dag lo len1 = true)
    (h2 : checkRange dag (lo + len1) len2 = true) :
    checkRange dag lo (len1 + len2) = true := by
  induction len1 generalizing lo with
  | zero => simpa using h2
  | succ len1 ih =>
    have hstep : len1 + 1 + len2 = (len1 + len2) + 1 := by omega
    rw [hstep]
    simp only [checkRange, Bool.and_eq_true] at h1 ⊢
    refine ⟨h1.1, ih h1.2 ?_⟩
    have hlo : lo + 1 + len1 = lo + (len1 + 1) := by omega
    rwa [hlo]

theorem cr_join {dag : PackedDag} {lo1 len1 lo2 len2 : Nat} (total : Nat)
    (h1 : checkRange dag lo1 len1 = true)
    (h2 : checkRange dag lo2 len2 = true)
    (hlo : lo1 + len1 = lo2 := by rfl) (htot : len1 + len2 = total := by rfl) :
    checkRange dag lo1 total = true := by
  subst hlo; subst htot; exact checkRange_append h1 h2

/-! ### 7. Unified Color-Polymorphic Blind Closure -> `BlindBook4 tgt root` -/

def BlindOK (tgt : Player) (dag : PackedDag) (V : Board 5) : Prop :=
  ∃ (h : H5) (d a : Nat), Match5 tgt V h d a ∧
    (safeForever5 d = true ∨
     (isFull5 h = true ∧ clearFreeze5 d a = true) ∨
     (∃ c1 c2 : Nat, isFork3Pair h d a c1 c2 = true) ∨
     (∃ (c0 : Fin 5) (fuel : Nat), otherColsFull h c0.val = true ∧ oneColLeftLoop c0.val fuel h d a = true) ∨
     ∃ (fuel opp : Nat), checkOppCode dag fuel h d a opp = true)

private lemma exists_legal5 {V : Board 5} (hnf : ¬Full5 V) : ∃ j : Fin 5, Legal 5 V j := by
  by_contra h
  apply hnf
  intro c
  by_contra hlt
  exact h ⟨c, Nat.lt_of_not_ge hlt⟩

private lemma oneColLeftLoop_no_four {tgt : Player} {V : Board 5} {h : H5} {d a : Nat}
    {c0 : Fin 5} {fuel : Nat} (hm : Match5 tgt V h d a)
    (hloop : oneColLeftLoop c0.val fuel h d a = true) :
    ¬HasFour 4 V (opponent tgt) := by
  cases fuel with
  | zero => cases hloop
  | succ fuel =>
    unfold oneColLeftLoop at hloop
    split at hloop
    · exact clearFreeze5_no_four hm hloop
    · simp only [Bool.and_eq_true] at hloop
      exact clearPair5_no_four hm hloop.1

private lemma blindOK_safe {tgt : Player} {dag : PackedDag} {V : Board 5}
    (hall : ∀ k < dag.N, checkEntry dag k = true) (hb : BlindOK tgt dag V) :
    ¬HasFour 4 V (opponent tgt) := by
  rcases hb with ⟨h, d, a, hm, hsf | ⟨_, hcf⟩ | ⟨c1, c2, hfk⟩ | ⟨c0, fuel, _, hloop⟩ | ⟨fuel, opp, ho⟩⟩
  · exact safeForever5_no_four hm hsf
  · exact clearFreeze5_no_four hm hcf
  · unfold isFork3Pair at hfk; simp only [Bool.and_eq_true] at hfk
    exact clearPair5_no_four hm hfk.1.2
  · exact oneColLeftLoop_no_four hm hloop
  · cases fuel with
    | zero => cases ho
    | succ fuel =>
      unfold checkOppCode at ho
      dsimp only at ho
      split at ho
      · split at ho
        · rename_i hlt_b
          have hlt : opp - 192 < dag.N := Nat.blt_eq.mp hlt_b
          simp only [Bool.and_eq_true, H5.beq_eq_true, beq_iff_eq] at ho
          obtain ⟨⟨eh, ed⟩, ea⟩ := ho
          have hce := hall (opp - 192) hlt
          unfold checkEntry at hce
          dsimp only at hce
          simp only [Bool.and_eq_true] at hce
          rw [← eh, ← ed, ← ea] at hm
          exact clearPair5_no_four hm hce.1.1.1.1.1.1
        · simp only [Bool.and_eq_true] at ho
          have hlt := ho.2.1
          unfold isLineThreat at hlt; simp only [Bool.and_eq_true] at hlt
          exact clearPair5_no_four hm hlt.1.2
      · split at ho
        · split at ho
          · exact safeForever5_no_four hm ho
          · split at ho
            · simp only [Bool.and_eq_true] at ho
              exact clearFreeze5_no_four hm ho.2
            · simp only [Bool.and_eq_true, Nat.blt_eq] at ho
              exact oneColLeftLoop_no_four (c0 := ⟨opp - 2, ho.1.1⟩) hm ho.2
        · split at ho
          · cases ho
          · split at ho
            · unfold isFork3Pair at ho; simp only [Bool.and_eq_true] at ho
              exact clearPair5_no_four hm ho.1.2
            · simp only [Bool.and_eq_true] at ho
              have hlt := ho.1
              unfold isLineThreat at hlt; simp only [Bool.and_eq_true] at hlt
              exact clearPair5_no_four hm hlt.1.2

private abbrev StepGoal (tgt : Player) (dag : PackedDag) (V : Board 5) : Prop :=
  (Full5 V ∧ ClearFreeze4 tgt V) ∨
  (¬Full5 V ∧
   Clear4 tgt V ∧
   ∀ i : Fin 5, Legal 5 V i →
     let W := play V i (opponent tgt)
     ¬HasFour 4 W (opponent tgt) ∧
     Clear4 tgt W ∧
     ((Full5 W ∧ ClearFreeze4 tgt W) ∨
      ∃ j : Fin 5, Legal 5 W j ∧
        (HasFour 4 (play W j tgt) tgt ∨
         (((V i).length = 3 → j = i) ∧ BlindOK tgt dag (play W j tgt)))))

private lemma blindOK_core_step {tgt : Player} {dag : PackedDag}
    {V : Board 5} {h : H5} {d a : Nat} (hm : Match5 tgt V h d a)
    (hcore : safeForever5 d = true ∨
      (isFull5 h = true ∧ clearFreeze5 d a = true) ∨
      (∃ c1 c2 : Nat, isFork3Pair h d a c1 c2 = true) ∨
      (∃ (c0 : Fin 5) (fuel : Nat), otherColsFull h c0.val = true ∧ oneColLeftLoop c0.val fuel h d a = true)) :
    StepGoal tgt dag V := by
  rcases hcore with hsf | ⟨hfull, hcf⟩ | ⟨c1, c2, hfk⟩ | ⟨c0, fuel, hof, hloop⟩
  · -- Case 1: SafeForever(d)
    by_cases hbf : Full5 V
    · exact .inl ⟨hbf, safeForever5_clearFreeze hm hsf⟩
    · refine .inr ⟨hbf, safeForever5_clear hm hsf, ?_⟩
      intro i li
      have hi5 : h.get i.val < 5 := by unfold Legal at li; rw [hm.len i] at li; exact li
      have hm1 := hm.play_opp i hi5
      refine ⟨safeForever5_no_four hm1 hsf, safeForever5_clear hm1 hsf, ?_⟩
      by_cases hbf1 : Full5 (play V i (opponent tgt))
      · exact .inl ⟨hbf1, safeForever5_clearFreeze hm1 hsf⟩
      · right
        by_cases h3 : (V i).length = 3
        · have lj : Legal 5 (play V i (opponent tgt)) i := by
            unfold Legal; simp [play_eq, h3]
          have hm2 := hm1.play_def i (by rw [← hm1.len i]; exact lj)
          exact ⟨i, lj, .inr ⟨fun _ => rfl, ⟨_, _, _, hm2, .inl (safeForever5_mono hsf)⟩⟩⟩
        · obtain ⟨j, lj⟩ := exists_legal5 hbf1
          have hm2 := hm1.play_def j (by rw [← hm1.len j]; exact lj)
          exact ⟨j, lj, .inr ⟨fun h => absurd h h3, ⟨_, _, _, hm2, .inl (safeForever5_mono hsf)⟩⟩⟩
  · -- Case 2: Full + clearFreeze5
    exact .inl ⟨(isFull5_iff hm).mp hfull, clearFreeze5_sound hm hcf⟩
  · -- Case 3: Fork3Pair
    unfold isFork3Pair at hfk
    simp only [Bool.and_eq_true, Nat.blt_eq, bne_iff_ne, ne_eq] at hfk
    obtain ⟨⟨⟨⟨⟨⟨hc1, hc2⟩, hne12⟩, ht1⟩, ht2⟩, hcp⟩, hoac⟩ := hfk
    let f1 : Fin 5 := ⟨c1, hc1⟩
    let f2 : Fin 5 := ⟨c2, hc2⟩
    have hnf : ¬Full5 V := by
      intro hbf
      have h1 := hbf f1; rw [hm.len f1] at h1
      unfold defThreatAt at ht1; simp only [Bool.and_eq_true, Nat.blt_eq] at ht1
      simp only [f1] at h1; omega
    refine .inr ⟨hnf, (clearPair5_sound hm hcp).2, ?_⟩
    intro i li
    have hi5 : h.get i.val < 5 := by unfold Legal at li; rw [hm.len i] at li; exact li
    have hm1 := hm.play_opp i hi5
    obtain ⟨hnf1, hcl1⟩ := clearPair5_sound hm1 (oppAllClear_at hoac i hi5)
    refine ⟨hnf1, hcl1, .inr ?_⟩
    by_cases e : i = f1
    · have hne : i ≠ f2 := by rw [e]; intro heq; exact hne12 (congrArg Fin.val heq)
      obtain ⟨lj, hwin⟩ := defThreatAt_win_after_opp hm hne hi5 ht2
      exact ⟨f2, lj, .inl hwin⟩
    · obtain ⟨lj, hwin⟩ := defThreatAt_win_after_opp hm e hi5 ht1
      exact ⟨f1, lj, .inl hwin⟩
  · -- Case 4: OneColLeft
    cases fuel with
    | zero => cases hloop
    | succ fuel =>
      unfold oneColLeftLoop at hloop
      by_cases hge5 : 5 ≤ h.get c0.val
      · have hbl : Nat.ble 5 (h.get c0.val) = true := Nat.ble_eq.mpr hge5
        simp only [hbl, ↓reduceIte] at hloop
        exact .inl ⟨(isFull5_iff hm).mp (otherColsFull_full hof hge5), clearFreeze5_sound hm hloop⟩
      · have hbl : Nat.ble 5 (h.get c0.val) = false := by
          cases hb : Nat.ble 5 (h.get c0.val)
          · rfl
          · exact absurd (Nat.ble_eq.mp hb) hge5
        simp only [hbl, Bool.false_eq_true, ↓reduceIte] at hloop
        simp only [Bool.and_eq_true] at hloop
        obtain ⟨hcp, hcp1, hrest⟩ := hloop
        have hnf : ¬Full5 V := by
          intro hbf; have := hbf c0; rw [hm.len c0] at this; omega
        refine .inr ⟨hnf, (clearPair5_sound hm hcp).2, ?_⟩
        intro i li
        have hi5 : h.get i.val < 5 := by unfold Legal at li; rw [hm.len i] at li; exact li
        have hic : i = c0 := otherColsFull_eq hof hi5
        subst i
        have hm1 := hm.play_opp c0 hi5
        obtain ⟨hnf1, hcl1⟩ := clearPair5_sound hm1 hcp1
        refine ⟨hnf1, hcl1, ?_⟩
        by_cases hge51 : 5 ≤ (h.bump c0.val).get c0.val
        · have hbl1 : Nat.ble 5 ((h.bump c0.val).get c0.val) = true := Nat.ble_eq.mpr hge51
          simp only [hbl1, ↓reduceIte] at hrest
          exact .inl ⟨(isFull5_iff hm1).mp (otherColsFull_full (otherColsFull_bump hof) hge51),
            clearFreeze5_sound hm1 hrest⟩
        · have hbl1 : Nat.ble 5 ((h.bump c0.val).get c0.val) = false := by
            cases hb : Nat.ble 5 ((h.bump c0.val).get c0.val)
            · rfl
            · exact absurd (Nat.ble_eq.mp hb) hge51
          simp only [hbl1, Bool.false_eq_true, ↓reduceIte] at hrest
          have lj : Legal 5 (play V c0 (opponent tgt)) c0 := by
            unfold Legal; rw [hm1.len c0]; omega
          have hm2 := hm1.play_def c0 (by omega)
          simp only [Bool.or_eq_true] at hrest
          rcases hrest with hwin | hnext
          · exact .inr ⟨c0, lj, .inl (hm2.hasFour_def_iff.mp hwin)⟩
          · exact .inr ⟨c0, lj, .inr ⟨fun _ => rfl,
              ⟨_, _, _, hm2, .inr (.inr (.inr (.inl ⟨c0, fuel,
                otherColsFull_bump (otherColsFull_bump hof), hnext⟩)))⟩⟩⟩

private lemma blindOK_step {tgt : Player} {dag : PackedDag} {V : Board 5}
    (hall : ∀ k < dag.N, checkEntry dag k = true) (hb : BlindOK tgt dag V) :
    StepGoal tgt dag V := by
  rcases hb with ⟨h, d, a, hm, hsf | ⟨hfull, hcf⟩ | hfk | hocl | ⟨fuel, opp, ho⟩⟩
  · exact blindOK_core_step hm (.inl hsf)
  · exact blindOK_core_step hm (.inr (.inl ⟨hfull, hcf⟩))
  · exact blindOK_core_step hm (.inr (.inr (.inl hfk)))
  · exact blindOK_core_step hm (.inr (.inr (.inr hocl)))
  · cases fuel with
    | zero => cases ho
    | succ fuel =>
      unfold checkOppCode at ho
      dsimp only at ho
      split at ho
      · split at ho
        · -- Case: .ref (opp - 192)
          rename_i hlt_b
          have hlt : opp - 192 < dag.N := Nat.blt_eq.mp hlt_b
          simp only [Bool.and_eq_true, H5.beq_eq_true, beq_iff_eq] at ho
          obtain ⟨⟨eh, ed⟩, ea⟩ := ho
          have hce := hall (opp - 192) hlt
          unfold checkEntry at hce
          dsimp only at hce
          simp only [Bool.and_eq_true, Bool.not_eq_true'] at hce
          obtain ⟨⟨⟨⟨⟨⟨hcp, hnf_b⟩, hr0⟩, hr1⟩, hr2⟩, hr3⟩, hr4⟩ := hce
          rw [← eh, ← ed, ← ea] at hm
          set w := dag.getEntry (opp - 192)
          set eh' := entryH w
          set ea' := entryA w
          set ed' := deriveD eh' ea'
          have hnf : ¬Full5 V := fun hbf => by
            have := (isFull5_iff hm).mpr hbf; rw [this] at hnf_b; cases hnf_b
          refine .inr ⟨hnf, (clearPair5_sound hm hcp).2, ?_⟩
          intro i li
          have hi5 : eh'.get i.val < 5 := by unfold Legal at li; rw [hm.len i] at li; exact li
          have hri : ∃ rc : Nat, checkReplyCode dag eh' ed' ea' i.val rc = true := by
            fin_cases i
            · exact ⟨_, hr0⟩
            · exact ⟨_, hr1⟩
            · exact ⟨_, hr2⟩
            · exact ⟨_, hr3⟩
            · exact ⟨_, hr4⟩
          obtain ⟨rc, hr⟩ := hri
          unfold checkReplyCode at hr
          dsimp only at hr
          split at hr
          · simp only [Nat.ble_eq] at hr; omega
          · split at hr
            · -- .win1 j
              simp only [Bool.and_eq_true, Nat.blt_eq] at hr
              obtain ⟨⟨⟨⟨_, hcp1⟩, hj5⟩, hj4⟩, hwinj⟩ := hr
              have hm1 := hm.play_opp i hi5
              obtain ⟨hnf1, hcl1⟩ := clearPair5_sound hm1 hcp1
              let jf : Fin 5 := ⟨(rc >>> 3) &&& 7, hj5⟩
              have hjf : jf.val = (rc >>> 3) &&& 7 := rfl
              have hm2 := hm1.play_def jf (by rw [hjf]; omega)
              exact ⟨hnf1, hcl1, .inr ⟨jf, by unfold Legal; rw [hm1.len jf, hjf]; omega,
                .inl (hm2.hasFour_def_iff.mp hwinj)⟩⟩
            · split at hr
              · -- .step j nextOpp
                rename_i hne0 _ hle5
                have hkind0 : rc &&& 7 ≠ 0 := by intro h0; exact hne0 (beq_iff_eq.mpr h0)
                have hkind5 : rc &&& 7 ≤ 5 := Nat.ble_eq.mp hle5
                have hj5 : (rc &&& 7) - 1 < 5 := by omega
                simp only [Bool.and_eq_true, Bool.or_eq_true, Nat.blt_eq, bne_iff_ne, ne_eq, beq_iff_eq] at hr
                obtain ⟨⟨⟨⟨_, hcp1⟩, hj5'⟩, hfc⟩, hnext⟩ := hr
                have hm1 := hm.play_opp i hi5
                obtain ⟨hnf1, hcl1⟩ := clearPair5_sound hm1 hcp1
                let jf : Fin 5 := ⟨(rc &&& 7) - 1, hj5⟩
                have hjf : jf.val = (rc &&& 7) - 1 := rfl
                have hm2 := hm1.play_def jf (by rw [hjf]; exact hj5')
                refine ⟨hnf1, hcl1, .inr ⟨jf, by unfold Legal; rw [hm1.len jf, hjf]; exact hj5',
                  .inr ⟨fun h3 => by
                    rw [hm.len i] at h3
                    rcases hfc with hne3 | heq
                    · exact absurd h3 hne3
                    · exact Fin.ext heq,
                    ⟨_, _, _, hm2, .inr (.inr (.inr (.inr ⟨5, rc >>> 3, hnext⟩)))⟩⟩⟩⟩
              · cases hr
        · -- Case: .lineStep
          simp only [Bool.and_eq_true, Bool.or_eq_true, Nat.blt_eq, bne_iff_ne, ne_eq, beq_iff_eq] at ho
          obtain ⟨_, hlt_th, ⟨⟨hj5, hj5'⟩, hfc⟩, hnext⟩ := ho
          unfold isLineThreat at hlt_th
          simp only [Bool.and_eq_true, Nat.blt_eq] at hlt_th
          obtain ⟨⟨⟨ht5, htth⟩, hcp⟩, hoac⟩ := hlt_th
          set lw := dag.getLine (opp - 192 - dag.N)
          let tf : Fin 5 := ⟨lw &&& 7, ht5⟩
          let jf : Fin 5 := ⟨(lw >>> 3) &&& 7, hj5⟩
          have ht4 : h.get tf.val < 4 := by
            unfold defThreatAt at htth; simp only [Bool.and_eq_true, Nat.blt_eq] at htth; exact htth.1
          have hnf : ¬Full5 V := by
            intro hbf; have := hbf tf; rw [hm.len tf] at this; omega
          refine .inr ⟨hnf, (clearPair5_sound hm hcp).2, ?_⟩
          intro i li
          have hi5 : h.get i.val < 5 := by unfold Legal at li; rw [hm.len i] at li; exact li
          have hm1 := hm.play_opp i hi5
          obtain ⟨hnf1, hcl1⟩ := clearPair5_sound hm1 (oppAllClear_at hoac i hi5)
          refine ⟨hnf1, hcl1, .inr ?_⟩
          by_cases hit : i = tf
          · subst hit
            have htf : tf.val = lw &&& 7 := rfl
            have hjf : jf.val = (lw >>> 3) &&& 7 := rfl
            have hm2 := hm1.play_def jf (by rw [htf, hjf]; exact hj5')
            refine ⟨jf, by unfold Legal; rw [hm1.len jf, htf, hjf]; exact hj5',
              .inr ⟨fun h3 => by
                rw [hm.len tf] at h3
                rcases hfc with hne3 | heq
                · exact absurd h3 hne3
                · exact Fin.ext heq,
                ⟨_, _, _, hm2, .inr (.inr (.inr (.inr ⟨fuel, lw >>> 6, hnext⟩)))⟩⟩⟩
          · obtain ⟨lj, hwin⟩ := defThreatAt_win_after_opp hm hit hi5 htth
            exact ⟨tf, lj, .inl hwin⟩
      · split at ho
        · split at ho
          · exact blindOK_core_step hm (.inl ho)
          · split at ho
            · simp only [Bool.and_eq_true] at ho
              exact blindOK_core_step hm (.inr (.inl ho))
            · simp only [Bool.and_eq_true, Nat.blt_eq] at ho
              exact blindOK_core_step hm (.inr (.inr (.inr ⟨⟨opp - 2, ho.1.1⟩, 4, ho.1.2, ho.2⟩)))
        · split at ho
          · cases ho
          · split at ho
            · exact blindOK_core_step hm (.inr (.inr (.inl ⟨(opp >>> 3) &&& 7, opp &&& 7, ho⟩)))
            · -- Case: .lineWin1
              simp only [Bool.and_eq_true, Nat.blt_eq] at ho
              obtain ⟨hlt_th, ⟨hj5, hj4⟩, hwinj⟩ := ho
              unfold isLineThreat at hlt_th
              simp only [Bool.and_eq_true, Nat.blt_eq] at hlt_th
              obtain ⟨⟨⟨ht5, htth⟩, hcp⟩, hoac⟩ := hlt_th
              let tf : Fin 5 := ⟨(opp >>> 3) &&& 7, ht5⟩
              let jf : Fin 5 := ⟨opp &&& 7, hj5⟩
              have ht4 : h.get tf.val < 4 := by
                unfold defThreatAt at htth; simp only [Bool.and_eq_true, Nat.blt_eq] at htth; exact htth.1
              have hnf : ¬Full5 V := by
                intro hbf; have := hbf tf; rw [hm.len tf] at this; omega
              refine .inr ⟨hnf, (clearPair5_sound hm hcp).2, ?_⟩
              intro i li
              have hi5 : h.get i.val < 5 := by unfold Legal at li; rw [hm.len i] at li; exact li
              have hm1 := hm.play_opp i hi5
              obtain ⟨hnf1, hcl1⟩ := clearPair5_sound hm1 (oppAllClear_at hoac i hi5)
              refine ⟨hnf1, hcl1, .inr ?_⟩
              by_cases hit : i = tf
              · subst hit
                have htf : tf.val = (opp >>> 3) &&& 7 := rfl
                have hjf : jf.val = opp &&& 7 := rfl
                have hm2 := hm1.play_def jf (by rw [htf, hjf]; omega)
                exact ⟨jf, by unfold Legal; rw [hm1.len jf, htf, hjf]; omega,
                  .inl (hm2.hasFour_def_iff.mp hwinj)⟩
              · obtain ⟨lj, hwin⟩ := defThreatAt_win_after_opp hm hit hi5 htth
                exact ⟨tf, lj, .inl hwin⟩

/-! ### 8. Public Color-Polymorphic Lifting Entry Point (`BlindBook4`) -/

theorem packed_to_book {tgt : Player} {dag : PackedDag} {root : Board 5}
    {h : H5} {d a fuel opp : Nat}
    (ok : checkRange dag 0 dag.N = true)
    (hm : Match5 tgt root h d a)
    (hroot : checkOppCode dag fuel h d a opp = true) :
    BlindBook4 tgt root := by
  have hall : ∀ k < dag.N, checkEntry dag k = true := fun k hk =>
    checkRange_all ok k (Nat.zero_le k) (by simpa using hk)
  refine ⟨BlindOK tgt dag, ⟨fun V hb => blindOK_safe hall hb, fun V hb _ => blindOK_step hall hb⟩,
    ⟨h, d, a, hm, .inr (.inr (.inr (.inr ⟨fuel, opp, hroot⟩)))⟩⟩

end C4W5.OddCompact.PackedBlind
