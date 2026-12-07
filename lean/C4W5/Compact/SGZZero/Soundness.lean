import C4W5.Compact.SGZZero.Stops
import C4W5.Theory.ZoneL

/-!
# `SGZZero` Main Soundness Theorem (`Soundness.lean`)

Proves `zInv_safe` and `root_zInv`, connecting any closed `SGZZero` bank (`Z0` or `Z1`)
with `checkCfgSpec cfg = true` directly to `Safe H (G b)` for ANY even `H ≥ Z + 2` (`Z = 2b + 4`).
Zero `sorry`, zero `native_decide`, strictly `[propext, Classical.choice, Quot.sound]`.
-/

namespace C4W5.Compact.SGZZero
open Connect4 (Player opponent)
open Connect4.NarrowBoards
open C4W5

set_option linter.deprecated false

/-! ## `ZInv`: Real-board two-ply invariant for `SGZZero` -/

structure ZInvAt (cfg : Cfg) (D H : Nat) (bank : KeyBank) (R : Board 5) (r : Rec) : Prop where
  geom : BoardGeom cfg D H R r
  tm : toMove R = .white
  nw : ¬ HasFour H R .white
  nb : ¬ HasFour H R .black
  dE : DiscE (cfg.N + D) R
  dT : ∀ c : Fin 5, TCol (cfg.N + D) H R c
  col0_ev : (R 0).length % 2 = 0
  col0_alt : ∀ y < (R 0).length, stone (R 0) y = some (if y % 2 = 0 then .white else .black)
  gap_top : cfg.stretch = true → ∀ c : Fin 5, 2 ≤ c.val →
    cfg.K c.val ≤ (R c).length → (R c).length ≤ cfg.K c.val + D →
    stone (R c) ((R c).length - 1) = some .black
  inBank : Contains bank r.key

def ZInvP (cfg : Cfg) (D H : Nat) (bank : KeyBank) (R : Board 5) : Prop :=
  ∃ r : Rec, ZInvAt cfg D H bank R r

theorem ZInvAt.h0e {cfg : Cfg} {D H : Nat} {bank : KeyBank} {R : Board 5} {r : Rec}
    (inv : ZInvAt cfg D H bank R r) :
    6 ≤ (R 0).length → (R 0).length % 2 = 0 ∧ (6 < (R 0).length ∨ stone (R 0) 5 = some .black) := by
  intro h6
  refine ⟨inv.col0_ev, Or.inr ?_⟩
  have h5 := inv.col0_alt 5 (by omega)
  simpa using h5

theorem ZInvAt.decode_key {cfg : Cfg} {D H : Nat} {bank : KeyBank} {R : Board 5} {r : Rec}
    (inv : ZInvAt cfg D H bank R r) : decodeKey r.key = r := by
  have g := inv.geom
  have hf := g.facts
  have hN16 := hf.N_le16
  have hh0_le : r.h0 ≤ 6 := by rw [g.col0_h]; omega
  have hh0_ev : r.h0 % 2 = 0 := by
    rw [g.col0_h]
    by_cases h6 : (R 0).length < 6
    · rw [Nat.min_eq_right (by omega)]; exact inv.col0_ev
    · rw [Nat.min_eq_left (by omega)]
  have hb0_eq : r.b0 = colWord0 r.h0 := by
    unfold colWord0
    apply Nat.eq_of_testBit_eq; intro k
    change r.b0.testBit k = (42 &&& lowBits r.h0).testBit k
    rw [Nat.testBit_and, testBit_lowBits]
    by_cases hk : k < r.h0
    · rw [decide_eq_true hk, Bool.and_true]
      have h1 := g.col0_vis k hk
      have hlt0 : k < (R 0).length := by rw [g.col0_h] at hk; omega
      have h2 := inv.col0_alt k hlt0
      rw [h1] at h2
      have h42 : (42 : Nat).testBit k = decide (k % 2 = 1) := by
        have hk6 : k < 6 := by omega
        match k with | 0 | 1 | 2 | 3 | 4 | 5 => decide | _ + 6 => omega
      rw [h42]
      cases hb : r.b0.testBit k
      · rw [hb] at h2; simp only [Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at h2
        by_cases hp : k % 2 = 0
        · rw [decide_eq_false (by omega)]
        · rw [if_neg hp] at h2; cases h2
      · rw [hb] at h2; simp only [↓reduceIte, Option.some.injEq] at h2
        by_cases hp : k % 2 = 0
        · rw [if_pos hp] at h2; cases h2
        · rw [decide_eq_true (by omega)]
    · rw [decide_eq_false hk, Bool.and_false]
      exact testBit_lt_of_lt_pow (g.b_lt 0 (by omega)) (by change r.h0 ≤ k; omega)
  have hh1 : r.h1 ≤ 3 := by have := g.ht_le_size 1; change r.h1 ≤ 3 at this; omega
  have hh2 : r.h2 ≤ 16 := by have := g.ht_le_size 2; change r.h2 ≤ cfg.N at this; omega
  have hh3 : r.h3 ≤ 16 := by have := g.ht_le_size 3; change r.h3 ≤ cfg.N at this; omega
  have hh4 : r.h4 ≤ 16 := by have := g.ht_le_size 4; change r.h4 ≤ cfg.N at this; omega
  exact decodeKey_recKey r hh0_le hh0_ev hb0_eq hh1 hh2 hh3 hh4
    (g.b_lt 1 (by omega)) (g.b_lt 2 (by omega)) (g.b_lt 3 (by omega)) (g.b_lt 4 (by omega))
    g.q_mask g.d_mask g.tags_mask

/-! ## Helper lemmas for `Rec` updates and bitmasks -/

theorem testBit_bMask_push_black (cfg : Cfg) (r : Rec) (c : Fin 5) :
    Rec.bMask cfg (r.push c.val true) = Nat.lor (Rec.bMask cfg r) (Nat.shiftLeft 1 (Nat.add (cfg.colOff c.val) (r.ht c.val))) := by
  apply Nat.eq_of_testBit_eq; intro k
  unfold Rec.bMask
  rcases fin5_cases' c with rfl | rfl | rfl | rfl | rfl
  · simp only [Fin.val_zero, Rec.push, Cfg.colOff, Rec.ht, ite_true]
    change ((r.b0 ||| (1 <<< r.h0)) ||| _).testBit k = ((r.b0 ||| _) ||| (1 <<< (0 + r.h0))).testBit k
    simp only [Nat.testBit_or, Nat.zero_add]; ac_rfl
  · simp only [Fin.val_one, Rec.push, Cfg.colOff, Rec.ht, ite_true]
    change (_ ||| (((r.b1 ||| (1 <<< r.h1)) <<< (17 + (cfg.N - 3))) ||| _)).testBit k =
           ((_ ||| ((r.b1 <<< (17 + (cfg.N - 3))) ||| _)) ||| (1 <<< (17 + (cfg.N - 3) + r.h1))).testBit k
    have hsh : ((r.b1 ||| (1 <<< r.h1)) <<< (17 + (cfg.N - 3))).testBit k =
        ((r.b1 <<< (17 + (cfg.N - 3))).testBit k || (1 <<< (17 + (cfg.N - 3) + r.h1)).testBit k) := by
      rw [Nat.testBit_shiftLeft, Nat.testBit_shiftLeft, Nat.testBit_or, testBit_one_shl_op, testBit_one_shl_op]
      by_cases hk : 17 + (cfg.N - 3) ≤ k
      · simp only [hk, decide_true, Bool.true_and]
        have : (r.h1 = k - (17 + (cfg.N - 3))) ↔ (17 + (cfg.N - 3) + r.h1 = k) := by omega
        simp [this]
      · simp [hk, show 17 + (cfg.N - 3) + r.h1 ≠ k by omega]
    simp only [Nat.testBit_or]; rw [hsh]; ac_rfl
  · simp only [Fin.val_two, Rec.push, Cfg.colOff, Rec.ht, ite_true]
    change (_ ||| (_ ||| (((r.b2 ||| (1 <<< r.h2)) <<< 34) ||| _))).testBit k =
           ((_ ||| (_ ||| ((r.b2 <<< 34) ||| _))) ||| (1 <<< (34 + r.h2))).testBit k
    have hsh : ((r.b2 ||| (1 <<< r.h2)) <<< 34).testBit k =
        ((r.b2 <<< 34).testBit k || (1 <<< (34 + r.h2)).testBit k) := by
      rw [Nat.testBit_shiftLeft, Nat.testBit_shiftLeft, Nat.testBit_or, testBit_one_shl_op, testBit_one_shl_op]
      by_cases hk : 34 ≤ k
      · simp only [hk, decide_true, Bool.true_and]
        have : (r.h2 = k - 34) ↔ (34 + r.h2 = k) := by omega
        simp [this]
      · simp [hk, show 34 + r.h2 ≠ k by omega]
    simp only [Nat.testBit_or]; rw [hsh]; ac_rfl
  · change (_ ||| (_ ||| (_ ||| (((r.b3 ||| (1 <<< r.h3)) <<< 51) ||| _)))).testBit k =
           ((_ ||| (_ ||| (_ ||| ((r.b3 <<< 51) ||| _)))) ||| (1 <<< (51 + r.h3))).testBit k
    have hsh : ((r.b3 ||| (1 <<< r.h3)) <<< 51).testBit k =
        ((r.b3 <<< 51).testBit k || (1 <<< (51 + r.h3)).testBit k) := by
      rw [Nat.testBit_shiftLeft, Nat.testBit_shiftLeft, Nat.testBit_or, testBit_one_shl_op, testBit_one_shl_op]
      by_cases hk : 51 ≤ k
      · simp only [hk, decide_true, Bool.true_and]
        have : (r.h3 = k - 51) ↔ (51 + r.h3 = k) := by omega
        simp [this]
      · simp [hk, show 51 + r.h3 ≠ k by omega]
    simp only [Nat.testBit_or]; rw [hsh]; ac_rfl
  · change (_ ||| (_ ||| (_ ||| (_ ||| ((r.b4 ||| (1 <<< r.h4)) <<< 68))))).testBit k =
           ((_ ||| (_ ||| (_ ||| (_ ||| (r.b4 <<< 68))))) ||| (1 <<< (68 + r.h4))).testBit k
    have hsh : ((r.b4 ||| (1 <<< r.h4)) <<< 68).testBit k =
        ((r.b4 <<< 68).testBit k || (1 <<< (68 + r.h4)).testBit k) := by
      rw [Nat.testBit_shiftLeft, Nat.testBit_shiftLeft, Nat.testBit_or, testBit_one_shl_op, testBit_one_shl_op]
      by_cases hk : 68 ≤ k
      · simp only [hk, decide_true, Bool.true_and]
        have : (r.h4 = k - 68) ↔ (68 + r.h4 = k) := by omega
        simp [this]
      · simp [hk, show 68 + r.h4 ≠ k by omega]
    simp only [Nat.testBit_or]; rw [hsh]; ac_rfl

theorem testBit_occMask_push (cfg : Cfg) (r : Rec) (c : Fin 5) (isBlack : Bool) :
    Rec.occMask cfg (r.push c.val isBlack) = Nat.lor (Rec.occMask cfg r) (Nat.shiftLeft 1 (Nat.add (cfg.colOff c.val) (r.ht c.val))) := by
  have hlow_shl : ∀ (s h k : Nat),
      ((lowBits (h + 1)) <<< s).testBit k = (((lowBits h) <<< s).testBit k || (1 <<< (s + h)).testBit k) := by
    intro s h k
    rw [testBit_one_shl_op, Nat.testBit_shiftLeft, Nat.testBit_shiftLeft, testBit_lowBits, testBit_lowBits]
    by_cases hs : s ≤ k
    · simp only [hs, decide_true, Bool.true_and]
      by_cases h1 : k - s < h
      · simp [h1, show k - s < h + 1 by omega]
      · by_cases h2 : s + h = k
        · simp [h1, h2, show k - s < h + 1 by omega]
        · simp [h1, h2, show ¬ k - s < h + 1 by omega]
    · simp [hs, show s + h ≠ k by omega]
  apply Nat.eq_of_testBit_eq; intro k
  unfold Rec.occMask
  rcases fin5_cases' c with rfl | rfl | rfl | rfl | rfl
  · simp only [Fin.val_zero, Rec.push, Cfg.colOff, Rec.ht]
    have h0 := hlow_shl 0 r.h0 k; simp only [Nat.shiftLeft_zero] at h0
    change ((lowBits (r.h0 + 1)) ||| _).testBit k = (((lowBits r.h0) ||| _) ||| (1 <<< (0 + r.h0))).testBit k
    simp only [Nat.testBit_or]; rw [h0]; ac_rfl
  · simp only [Fin.val_one, Rec.push, Cfg.colOff, Rec.ht]
    have h1 := hlow_shl (17 + (cfg.N - 3)) r.h1 k
    change (_ ||| (((lowBits (r.h1 + 1)) <<< (17 + (cfg.N - 3))) ||| _)).testBit k =
           ((_ ||| (((lowBits r.h1) <<< (17 + (cfg.N - 3))) ||| _)) ||| (1 <<< (17 + (cfg.N - 3) + r.h1))).testBit k
    simp only [Nat.testBit_or]; rw [h1]; ac_rfl
  · simp only [Fin.val_two, Rec.push, Cfg.colOff, Rec.ht]
    have h2 := hlow_shl 34 r.h2 k
    change (_ ||| (_ ||| (((lowBits (r.h2 + 1)) <<< 34) ||| _))).testBit k =
           ((_ ||| (_ ||| (((lowBits r.h2) <<< 34) ||| _))) ||| (1 <<< (34 + r.h2))).testBit k
    simp only [Nat.testBit_or]; rw [h2]; ac_rfl
  · have h3 := hlow_shl 51 r.h3 k
    change (_ ||| (_ ||| (_ ||| (((lowBits (r.h3 + 1)) <<< 51) ||| _)))).testBit k =
           ((_ ||| (_ ||| (_ ||| (((lowBits r.h3) <<< 51) ||| _)))) ||| (1 <<< (51 + r.h3))).testBit k
    simp only [Nat.testBit_or]; rw [h3]; ac_rfl
  · have h4 := hlow_shl 68 r.h4 k
    change (_ ||| (_ ||| (_ ||| (_ ||| ((lowBits (r.h4 + 1)) <<< 68))))).testBit k =
           ((_ ||| (_ ||| (_ ||| (_ ||| ((lowBits r.h4) <<< 68))))) ||| (1 <<< (68 + r.h4))).testBit k
    simp only [Nat.testBit_or]; rw [h4]; ac_rfl

theorem xor_push_black_eq {cfg : Cfg} {D H : Nat} {R : Board 5} {r : Rec}
    (g : BoardGeom cfg D H R r) (c : Fin 5) (hlt : r.ht c.val < cfg.size c.val) :
    Nat.xor (Rec.occMask cfg (r.push c.val true)) (Rec.bMask cfg (r.push c.val true)) =
      Nat.xor (Rec.occMask cfg r) (Rec.bMask cfg r) := by
  rw [testBit_occMask_push cfg r c true, testBit_bMask_push_black cfg r c]
  set pos := Nat.add (cfg.colOff c.val) (r.ht c.val)
  have hpos_eq : pos = 17 * c.val + (cfg.low c.val + r.ht c.val) := by
    dsimp [pos]; rw [cfg_colOff_eq cfg c.val c.isLt]; omega
  have hocc_f : (Rec.occMask cfg r).testBit pos = false := by
    rw [hpos_eq, g.testBit_occMask_vis c (cfg.low c.val + r.ht c.val) (by omega) (by omega)]
    have := (g.vis_occ_iff c (cfg.low c.val + r.ht c.val) (by omega) (by omega)).not.mp (by omega); simp [this]
  have hb_f : (Rec.bMask cfg r).testBit pos = false := by
    rw [hpos_eq, g.testBit_bMask_vis c (cfg.low c.val + r.ht c.val) (by omega) (by omega)]
    have hge := (g.vis_occ_iff c (cfg.low c.val + r.ht c.val) (by omega) (by omega)).not.mp (by omega)
    rw [stone_none _ _ (by omega)]; rfl
  apply Nat.eq_of_testBit_eq; intro k
  change (((Rec.occMask cfg r ||| (1 <<< pos)) ^^^ (Rec.bMask cfg r ||| (1 <<< pos)))).testBit k =
         (Rec.occMask cfg r ^^^ Rec.bMask cfg r).testBit k
  simp only [Nat.testBit_xor, Nat.testBit_or, testBit_one_shl_op]
  by_cases hk : pos = k
  · subst hk; simp [hocc_f, hb_f]
  · simp [hk]

theorem xor_push_white_eq {cfg : Cfg} {D H : Nat} {R : Board 5} {r : Rec}
    (g : BoardGeom cfg D H R r) (c : Fin 5) (hlt : r.ht c.val < cfg.size c.val) :
    Nat.xor (Rec.occMask cfg (r.push c.val false)) (Rec.bMask cfg (r.push c.val false)) =
      Nat.lor (Nat.xor (Rec.occMask cfg r) (Rec.bMask cfg r)) (Nat.shiftLeft 1 (Nat.add (cfg.colOff c.val) (r.ht c.val))) := by
  have hb_eq : Rec.bMask cfg (r.push c.val false) = Rec.bMask cfg r := by
    rcases fin5_cases' c with rfl | rfl | rfl | rfl | rfl <;> rfl
  rw [testBit_occMask_push cfg r c false, hb_eq]
  set pos := Nat.add (cfg.colOff c.val) (r.ht c.val)
  have hpos_eq : pos = 17 * c.val + (cfg.low c.val + r.ht c.val) := by
    dsimp [pos]; rw [cfg_colOff_eq cfg c.val c.isLt]; omega
  have hocc_f : (Rec.occMask cfg r).testBit pos = false := by
    rw [hpos_eq, g.testBit_occMask_vis c (cfg.low c.val + r.ht c.val) (by omega) (by omega)]
    have := (g.vis_occ_iff c (cfg.low c.val + r.ht c.val) (by omega) (by omega)).not.mp (by omega); simp [this]
  have hb_f : (Rec.bMask cfg r).testBit pos = false := by
    rw [hpos_eq, g.testBit_bMask_vis c (cfg.low c.val + r.ht c.val) (by omega) (by omega)]
    have hge := (g.vis_occ_iff c (cfg.low c.val + r.ht c.val) (by omega) (by omega)).not.mp (by omega)
    rw [stone_none _ _ (by omega)]; rfl
  apply Nat.eq_of_testBit_eq; intro k
  change (((Rec.occMask cfg r ||| (1 <<< pos)) ^^^ Rec.bMask cfg r)).testBit k =
         (((Rec.occMask cfg r ^^^ Rec.bMask cfg r) ||| (1 <<< pos))).testBit k
  simp only [Nat.testBit_xor, Nat.testBit_or, testBit_one_shl_op]
  by_cases hk : pos = k
  · subst hk; simp [hocc_f, hb_f]
  · simp [hk]

theorem push_b_lt (r : Rec) (hb : ∀ i < 5, r.bm i < Nat.shiftLeft 1 (r.ht i)) (c : Fin 5) (isBlack : Bool) :
    ∀ i < 5, (r.push c.val isBlack).bm i < Nat.shiftLeft 1 ((r.push c.val isBlack).ht i) := by
  have step : ∀ b h, b < Nat.shiftLeft 1 h →
      (if isBlack then Nat.lor b (Nat.shiftLeft 1 h) else b) < Nat.shiftLeft 1 (Nat.add h 1) := by
    intro b h hlt
    change b < 1 <<< h at hlt; rw [Nat.shiftLeft_eq, Nat.one_mul] at hlt
    cases isBlack
    · change b < 1 <<< (h + 1); rw [Nat.shiftLeft_eq, Nat.one_mul, Nat.pow_succ]; omega
    · change (b ||| (1 <<< h)) < 1 <<< (h + 1)
      rw [Nat.shiftLeft_eq, Nat.one_mul, Nat.shiftLeft_eq, Nat.one_mul]
      exact Nat.or_lt_two_pow (by rw [Nat.pow_succ]; omega) (by rw [Nat.pow_succ]; omega)
  intro i hi
  rcases fin5_cases' c with rfl | rfl | rfl | rfl | rfl
  · match i with | 0 => exact step r.b0 r.h0 (hb 0 (by omega)) | 1 => exact hb 1 (by omega) | 2 => exact hb 2 (by omega) | 3 => exact hb 3 (by omega) | 4 => exact hb 4 (by omega) | _ + 5 => omega
  · match i with | 0 => exact hb 0 (by omega) | 1 => exact step r.b1 r.h1 (hb 1 (by omega)) | 2 => exact hb 2 (by omega) | 3 => exact hb 3 (by omega) | 4 => exact hb 4 (by omega) | _ + 5 => omega
  · match i with | 0 => exact hb 0 (by omega) | 1 => exact hb 1 (by omega) | 2 => exact step r.b2 r.h2 (hb 2 (by omega)) | 3 => exact hb 3 (by omega) | 4 => exact hb 4 (by omega) | _ + 5 => omega
  · match i with | 0 => exact hb 0 (by omega) | 1 => exact hb 1 (by omega) | 2 => exact hb 2 (by omega) | 3 => exact step r.b3 r.h3 (hb 3 (by omega)) | 4 => exact hb 4 (by omega) | _ + 5 => omega
  · match i with | 0 => exact hb 0 (by omega) | 1 => exact hb 1 (by omega) | 2 => exact hb 2 (by omega) | 3 => exact hb 3 (by omega) | 4 => exact step r.b4 r.h4 (hb 4 (by omega)) | _ + 5 => omega

private theorem testBit_lor_one_shl (b h y : Nat) :
    (Nat.lor b (Nat.shiftLeft 1 h)).testBit y = if y = h then true else b.testBit y := by
  change (b ||| (1 <<< h)).testBit y = _
  rw [Nat.testBit_or, testBit_one_shl_op]
  by_cases hy : y = h
  · subst hy; simp
  · have hne : h ≠ y := Ne.symm hy; simp [hy, hne]

theorem push_bm_testBit (r : Rec) (c : Fin 5) (isBlack : Bool) (d : Fin 5) (y : Nat) :
    ((r.push c.val isBlack).bm d.val).testBit y =
      if d = c ∧ isBlack = true ∧ y = r.ht c.val then true else (r.bm d.val).testBit y := by
  rcases fin5_cases' c with rfl | rfl | rfl | rfl | rfl <;>
  rcases fin5_cases' d with rfl | rfl | rfl | rfl | rfl <;>
  cases isBlack <;>
  simp only [Fin.val_zero, Fin.val_one, Fin.val_two, Rec.push, Rec.bm, Rec.ht, ite_true, ite_false,
    true_and, false_and, Bool.false_eq_true, ↓reduceIte]
  all_goals try rfl
  all_goals try (simp only [show (0 : Fin 5) ≠ 1 by decide, show (0 : Fin 5) ≠ 2 by decide, show (0 : Fin 5) ≠ 3 by decide, show (0 : Fin 5) ≠ 4 by decide,
    show (1 : Fin 5) ≠ 0 by decide, show (1 : Fin 5) ≠ 2 by decide, show (1 : Fin 5) ≠ 3 by decide, show (1 : Fin 5) ≠ 4 by decide,
    show (2 : Fin 5) ≠ 0 by decide, show (2 : Fin 5) ≠ 1 by decide, show (2 : Fin 5) ≠ 3 by decide, show (2 : Fin 5) ≠ 4 by decide,
    show (3 : Fin 5) ≠ 0 by decide, show (3 : Fin 5) ≠ 1 by decide, show (3 : Fin 5) ≠ 2 by decide, show (3 : Fin 5) ≠ 4 by decide,
    show (4 : Fin 5) ≠ 0 by decide, show (4 : Fin 5) ≠ 1 by decide, show (4 : Fin 5) ≠ 2 by decide, show (4 : Fin 5) ≠ 3 by decide,
    false_and, ↓reduceIte]; rfl)
  all_goals exact testBit_lor_one_shl _ _ y

theorem push_ht_eq (r : Rec) (c : Fin 5) (isBlack : Bool) (d : Fin 5) :
    (r.push c.val isBlack).ht d.val = r.ht d.val + if d = c then 1 else 0 := by
  rcases fin5_cases' c with rfl | rfl | rfl | rfl | rfl <;>
  rcases fin5_cases' d with rfl | rfl | rfl | rfl | rfl <;>
  simp [Rec.push, Rec.ht]

/-! ## `BoardGeom` preservation lemmas (`vis` and `high`) -/

/-- Playing a visible stone `(c, p)` when `(R c).length < cfg.N + D`, `r.ht c < cfg.size c`,
    and (if `stretch ∧ c ≥ 2`) `(R c).length` is NOT in `[K_c, K_c + D)`. -/
theorem boardGeom_play_vis {cfg : Cfg} {D H : Nat} {R : Board 5} {r : Rec}
    (g : BoardGeom cfg D H R r) (c : Fin 5) (p : Player) (hl : Legal H R c)
    (hltZ : (R c).length < cfg.N + D)
    (hlt : r.ht c.val < cfg.size c.val)
    (hnot_gap : cfg.stretch = true → 2 ≤ c.val →
      (R c).length < cfg.K c.val ∨ cfg.K c.val + D ≤ (R c).length)
    (hseam : cfg.stretch = true → 2 ≤ c.val → p = .white → (R c).length = cfg.K c.val + D →
      stone (R c) ((R c).length - 1) = some .black) :
    BoardGeom cfg D H (play R c p) (r.push c.val (decide (p = .black))) := by
  have hf := g.facts
  have hN14 := hf.N_ge14
  set isB := decide (p = .black)
  set r' := r.push c.val isB
  have hvalid' : Valid H (play R c p) := play_valid g.valid hl
  have hK8 : ∀ d : Fin 5, cfg.stretch = true → 2 ≤ d.val → cfg.K d.val ≤ 8 := by
    intro d hst hd; rcases fin5_cases' d with rfl | rfl | rfl | rfl | rfl <;> unfold Cfg.K <;> simp [hst] at hd ⊢
  have hq_eq : r'.q = r.q := by rcases fin5_cases' c with rfl | rfl | rfl | rfl | rfl <;> rfl
  have hd_eq : r'.d = r.d := by rcases fin5_cases' c with rfl | rfl | rfl | rfl | rfl <;> rfl
  have ht_eq : r'.tags = r.tags := by rcases fin5_cases' c with rfl | rfl | rfl | rfl | rfl <;> rfl
  refine
    { hspec := g.hspec, hDe := g.hDe, hDfix := g.hDfix, hHe := g.hHe, hZH := g.hZH
      valid := hvalid'
      col0_h := ?_, col0_vis := ?_, col0_5_black := ?_, col0_hi := ?_
      col1_ge := ?_, col1_wall := ?_, col1_h := ?_, col1_vis := ?_
      col234_fix := ?_, col234_lo := ?_, col234_gap := ?_, col234_hi := ?_
      col234_vis_lo := ?_, col234_vis_hi := ?_, gap_no_exc := ?_, d_inv := ?_
      tags_0 := by rw [ht_eq]; exact g.tags_0
      tags_hi := ?_
      b_lt := push_b_lt r g.b_lt c isB
      q_mask := by rw [hq_eq]; exact g.q_mask
      d_mask := by rw [hd_eq]; exact g.d_mask
      tags_mask := by rw [ht_eq]; exact g.tags_mask }
  · have hh := push_ht_eq r c isB 0; change r'.h0 = r.h0 + if 0 = c then 1 else 0 at hh
    rw [hh, play_len]; by_cases h0 : c = 0
    · subst h0; simp only [ite_true]; have := g.col0_h; change r.h0 < 6 at hlt; omega
    · simp only [Ne.symm h0, ite_false, Nat.add_zero]; exact g.col0_h
  · intro y hy
    by_cases h0 : c = 0
    · subst h0
      have hh := push_ht_eq r 0 isB 0; change r'.h0 = r.h0 + 1 at hh
      have hlen0 : (R 0).length = r.h0 := by have := g.col0_h; change r.h0 < 6 at hlt; omega
      have hbm : r'.b0.testBit y = if isB = true ∧ y = r.h0 then true else r.b0.testBit y := by
        simpa [r', Rec.bm, Rec.ht] using push_bm_testBit r 0 isB 0 y
      rw [play_eq, stone_append]
      by_cases hlt' : y < r.h0
      · have hbm' : r'.b0.testBit y = r.b0.testBit y := by rw [hbm, if_neg (by rintro ⟨_, h⟩; omega)]
        rw [if_pos (by omega), hbm']; exact g.col0_vis y hlt'
      · have hyeq : y = r.h0 := by omega
        have hbf : r.b0.testBit y = false := testBit_lt_of_lt_pow (g.b_lt 0 (by omega)) (by change r.h0 ≤ y; omega)
        have hbm' : r'.b0.testBit y = decide (p = .black) := by rw [hbm, hbf]; cases p <;> simp [isB, hyeq]
        rw [if_neg (by omega), if_pos (by omega), hbm']; cases p <;> rfl
    · have hh := push_ht_eq r c isB 0; rw [if_neg (Ne.symm h0), Nat.add_zero] at hh; change r'.h0 = r.h0 at hh
      have hbm : r'.b0 = r.b0 := by rcases fin5_cases' c with rfl | rfl | rfl | rfl | rfl <;> simp_all [r', Rec.push]
      rw [play_ne _ _ _ _ (Ne.symm h0), hbm]; exact g.col0_vis y (by omega)
  · intro h6
    by_cases h0 : c = 0
    · subst h0; rw [play_len_self] at h6; have := g.col0_h; change r.h0 < 6 at hlt; omega
    · rw [play_ne _ _ _ _ (Ne.symm h0)] at h6 ⊢; exact g.col0_5_black h6
  · intro y hy6 hylt
    by_cases h0 : c = 0
    · subst h0; rw [play_len_self] at hylt; have := g.col0_h; change r.h0 < 6 at hlt; omega
    · rw [play_ne _ _ _ _ (Ne.symm h0)] at hylt ⊢; exact g.col0_hi y hy6 hylt
  · rw [play_len]; have := g.col1_ge; omega
  · intro y hylt
    by_cases h1 : c = 1
    · subst h1; rw [play_eq, stone_append, if_pos (by have := g.col1_ge; omega)]; exact g.col1_wall y hylt
    · rw [play_ne _ _ _ _ (Ne.symm h1)]; exact g.col1_wall y hylt
  · have hh := push_ht_eq r c isB 1; change r'.h1 = r.h1 + if 1 = c then 1 else 0 at hh
    rw [hh, play_len]; by_cases h1 : c = 1
    · subst h1; simp only [ite_true]; have := g.col1_h; have := g.col1_ge
      have hlow1 : cfg.low 1 = cfg.N - 3 := rfl; change r.h1 < 3 at hlt; omega
    · simp only [Ne.symm h1, ite_false, Nat.add_zero]; exact g.col1_h
  · intro y hy
    by_cases h1 : c = 1
    · subst h1
      have hh := push_ht_eq r 1 isB 1; change r'.h1 = r.h1 + 1 at hh
      have hlow1 : cfg.low 1 = cfg.N - 3 := rfl
      have hlen1 : (R 1).length = cfg.low 1 + D + r.h1 := by
        have := g.col1_h; have := g.col1_ge; change r.h1 < 3 at hlt; omega
      have hbm : r'.b1.testBit y = if isB = true ∧ y = r.h1 then true else r.b1.testBit y := by
        simpa [r', Rec.bm, Rec.ht] using push_bm_testBit r 1 isB 1 y
      rw [play_eq, stone_append]
      by_cases hlt' : y < r.h1
      · have hbm' : r'.b1.testBit y = r.b1.testBit y := by rw [hbm, if_neg (by rintro ⟨_, h⟩; omega)]
        rw [if_pos (by omega), hbm']; exact g.col1_vis y hlt'
      · have hyeq : y = r.h1 := by omega
        have hbf : r.b1.testBit y = false := testBit_lt_of_lt_pow (g.b_lt 1 (by omega)) (by change r.h1 ≤ y; omega)
        have hbm' : r'.b1.testBit y = decide (p = .black) := by rw [hbm, hbf]; cases p <;> simp [isB, hyeq]
        rw [if_neg (by omega), if_pos (by omega), hbm']; cases p <;> rfl
    · have hh := push_ht_eq r c isB 1; rw [if_neg (Ne.symm h1), Nat.add_zero] at hh; change r'.h1 = r.h1 at hh
      have hbm : r'.b1 = r.b1 := by rcases fin5_cases' c with rfl | rfl | rfl | rfl | rfl <;> simp_all [r', Rec.push]
      rw [play_ne _ _ _ _ (Ne.symm h1), hbm]; exact g.col1_vis y (by omega)
  · intro hst d hd
    have hD0 := g.hDfix hst
    obtain ⟨hh0, hq0, hd0, hvis0⟩ := g.col234_fix hst d hd
    refine ⟨?_, by rw [hq_eq]; exact hq0, by rw [hd_eq]; exact hd0, ?_⟩
    · rw [push_ht_eq, play_len]; by_cases hdc : d = c
      · subst hdc; simp only [ite_true]; omega
      · simp only [hdc, ite_false, Nat.add_zero]; exact hh0
    · intro y hy
      rw [push_ht_eq] at hy
      by_cases hdc : d = c
      · subst hdc; simp only [ite_true] at hy
        have hbm : (r'.bm d.val).testBit y = if isB = true ∧ y = r.ht d.val then true else (r.bm d.val).testBit y := by
          simpa [r'] using push_bm_testBit r d isB d y
        rw [play_eq, stone_append]
        by_cases hlt' : y < r.ht d.val
        · have hbm' : (r'.bm d.val).testBit y = (r.bm d.val).testBit y := by rw [hbm, if_neg (by rintro ⟨_, h⟩; omega)]
          rw [if_pos (by omega), hbm']; exact hvis0 y hlt'
        · have hyeq : y = r.ht d.val := by omega
          have hbf : (r.bm d.val).testBit y = false := testBit_lt_of_lt_pow (g.b_lt d.val d.isLt) (by omega)
          have hbm' : (r'.bm d.val).testBit y = decide (p = .black) := by rw [hbm, hbf]; cases p <;> simp [isB, hyeq]
          rw [if_neg (by omega), if_pos (by omega), hbm']; cases p <;> rfl
      · simp only [hdc, ite_false, Nat.add_zero] at hy
        rw [play_ne _ _ _ _ hdc, push_bm_testBit]; simp only [hdc, false_and, ↓reduceIte]
        exact hvis0 y hy
  · intro hst d hd hltK
    rw [play_len] at hltK
    have hltK0 : (R d).length < cfg.K d.val := by omega
    obtain ⟨hh0, hq0, hd0⟩ := g.col234_lo hst d hd hltK0
    rw [push_ht_eq, play_len, hq_eq, hd_eq]; exact ⟨by omega, hq0, hd0⟩
  · intro hst d hd hge hle
    rw [play_len] at hge hle ⊢
    by_cases hdc : d = c
    · subst hdc; simp only [ite_true] at hge hle ⊢
      rcases hnot_gap hst hd with hlo | hhi
      · have hlen_eq : (R d).length + 1 = cfg.K d.val := by omega
        obtain ⟨hh0, hq0, _⟩ := g.col234_lo hst d hd hlo
        rw [push_ht_eq, if_pos rfl, hq_eq, hq0, hh0, hlen_eq]; exact ⟨rfl, by simp⟩
      · omega
    · simp only [hdc, ite_false, Nat.add_zero] at hge hle ⊢
      rw [push_ht_eq, if_neg hdc, Nat.add_zero, hq_eq]; exact g.col234_gap hst d hd hge hle
  · intro hst d hd hgt
    rw [play_len] at hgt ⊢
    by_cases hdc : d = c
    · subst hdc; simp only [ite_true] at hgt ⊢
      rcases hnot_gap hst hd with hlo | hhi
      · omega
      · by_cases heq : (R d).length = cfg.K d.val + D
        · obtain ⟨hh0, hq0⟩ := g.col234_gap hst d hd (by omega) (by omega)
          rw [push_ht_eq, if_pos rfl, hq_eq, hh0, hq0, heq]
          have hDe := g.hDe; have := hK8 d hst hd
          exact ⟨by omega, by rw [show (cfg.K d.val + D - cfg.K d.val) % 2 = 0 by omega]; decide⟩
        · obtain ⟨hh0, hq0⟩ := g.col234_hi hst d hd (by omega)
          rw [push_ht_eq, if_pos rfl, hq_eq, hh0, hq0]; exact ⟨by omega, rfl⟩
    · simp only [hdc, ite_false, Nat.add_zero] at hgt ⊢
      rw [push_ht_eq, if_neg hdc, Nat.add_zero, hq_eq]; exact g.col234_hi hst d hd hgt
  · intro hst d hd y hy
    by_cases hdc : d = c
    · subst hdc; rw [push_ht_eq, if_pos rfl] at hy
      have hbm : (r'.bm d.val).testBit y = if isB = true ∧ y = r.ht d.val then true else (r.bm d.val).testBit y := by
        simpa [r'] using push_bm_testBit r d isB d y
      rw [play_eq, stone_append]
      by_cases hlt' : y < r.ht d.val
      · have hy_len : y < (R d).length := by
          by_cases h1 : (R d).length < cfg.K d.val
          · rw [(g.col234_lo hst d hd h1).1] at hlt'; exact hlt'
          · omega
        have hbm' : (r'.bm d.val).testBit y = (r.bm d.val).testBit y := by rw [hbm, if_neg (by rintro ⟨_, h⟩; omega)]
        rw [if_pos hy_len, hbm']; exact g.col234_vis_lo hst d hd y (by omega)
      · have hyeq : y = r.ht d.val := by omega
        have hlo : (R d).length < cfg.K d.val := by
          rcases hnot_gap hst hd with h | h
          · exact h
          · by_cases heq : (R d).length = cfg.K d.val + D
            · rw [(g.col234_gap hst d hd (by omega) (by omega)).1] at hyeq; omega
            · have := hK8 d hst hd; rw [(g.col234_hi hst d hd (by omega)).1] at hyeq; omega
        have hlen_eq := (g.col234_lo hst d hd hlo).1
        have hbf : (r.bm d.val).testBit y = false := testBit_lt_of_lt_pow (g.b_lt d.val d.isLt) (by omega)
        have hbm' : (r'.bm d.val).testBit y = decide (p = .black) := by rw [hbm, hbf]; cases p <;> simp [isB, hyeq]
        rw [if_neg (by omega), if_pos (by omega), hbm']; cases p <;> rfl
    · rw [push_ht_eq, if_neg hdc, Nat.add_zero] at hy
      rw [play_ne _ _ _ _ hdc, push_bm_testBit]; simp only [hdc, false_and, ↓reduceIte]
      exact g.col234_vis_lo hst d hd y hy
  · intro hst d hd y hyK hy
    by_cases hdc : d = c
    · subst hdc; rw [push_ht_eq, if_pos rfl] at hy
      have hbm : (r'.bm d.val).testBit y = if isB = true ∧ y = r.ht d.val then true else (r.bm d.val).testBit y := by
        simpa [r'] using push_bm_testBit r d isB d y
      rw [play_eq, stone_append]
      by_cases hlt' : y < r.ht d.val
      · have hgt : cfg.K d.val + D < (R d).length := by
          by_cases h1 : (R d).length < cfg.K d.val
          · rw [(g.col234_lo hst d hd h1).1] at hlt'; omega
          · by_cases h2 : (R d).length ≤ cfg.K d.val + D
            · rw [(g.col234_gap hst d hd (by omega) h2).1] at hlt'; omega
            · omega
        have hhh := (g.col234_hi hst d hd hgt).1
        have hbm' : (r'.bm d.val).testBit y = (r.bm d.val).testBit y := by rw [hbm, if_neg (by rintro ⟨_, h⟩; omega)]
        rw [if_pos (by omega), hbm']; exact g.col234_vis_hi hst d hd y hyK hlt'
      · have hyeq : y = r.ht d.val := by omega
        have hge : cfg.K d.val + D ≤ (R d).length := by
          rcases hnot_gap hst hd with h | h
          · rw [(g.col234_lo hst d hd h).1] at hyeq; omega
          · exact h
        have hlen_eq : (R d).length = r.ht d.val + D := by
          by_cases heq : (R d).length = cfg.K d.val + D
          · rw [(g.col234_gap hst d hd (by omega) (by omega)).1]; omega
          · rw [(g.col234_hi hst d hd (by omega)).1]; omega
        have hbf : (r.bm d.val).testBit y = false := testBit_lt_of_lt_pow (g.b_lt d.val d.isLt) (by omega)
        have hbm' : (r'.bm d.val).testBit y = decide (p = .black) := by rw [hbm, hbf]; cases p <;> simp [isB, hyeq]
        rw [if_neg (by omega), if_pos (by omega), hbm']; cases p <;> rfl
    · rw [push_ht_eq, if_neg hdc, Nat.add_zero] at hy
      rw [play_ne _ _ _ _ hdc, push_bm_testBit]; simp only [hdc, false_and, ↓reduceIte]
      exact g.col234_vis_hi hst d hd y hyK hy
  · intro hst d hd y hy1 hy2 hw
    by_cases hdc : d = c
    · subst hdc; rw [play_eq, stone_append] at hw ⊢
      by_cases hlt' : y < (R d).length
      · rw [if_pos hlt'] at hw
        have hK7 : 1 ≤ cfg.K d.val := by
          rcases fin5_cases' d with rfl | rfl | rfl | rfl | rfl <;> unfold Cfg.K <;> simp [hst] at hd ⊢
        rw [if_pos (by omega)]; exact g.gap_no_exc hst d hd y hy1 hy2 hw
      · rw [if_neg hlt'] at hw
        by_cases hyeq : y = (R d).length
        · rw [if_pos hyeq] at hw; have hpW : p = .white := Option.some.inj hw
          rcases hnot_gap hst hd with hlo | hhi
          · omega
          · have hlen_eq : (R d).length = cfg.K d.val + D := by omega
            have hK7 : 1 ≤ cfg.K d.val := by
              rcases fin5_cases' d with rfl | rfl | rfl | rfl | rfl <;> unfold Cfg.K <;> simp [hst] at hd ⊢
            rw [if_pos (by omega), hyeq]; exact hseam hst hd hpW hlen_eq
        · rw [if_neg hyeq] at hw; cases hw
    · rw [play_ne _ _ _ _ hdc] at hw ⊢; exact g.gap_no_exc hst d hd y hy1 hy2 hw
  · intro hst d hd24 hd0 y hy1 hy2 hyev hylt
    rw [hd_eq] at hd0
    by_cases hdc : d = c
    · subst hdc; rw [play_len_self] at hylt
      rcases hnot_gap hst (by omega) with hlo | hhi
      · omega
      · rw [play_eq, stone_append, if_pos (by omega)]
        exact g.d_inv hst d hd24 hd0 y hy1 hy2 hyev (by omega)
    · rw [play_ne _ _ _ _ hdc] at hylt ⊢; exact g.d_inv hst d hd24 hd0 y hy1 hy2 hyev hylt
  · intro d hd1
    rw [ht_eq, play_len]
    by_cases hdc : d = c
    · subst hdc; simp only [ite_true]
      rw [g.tags_hi d hd1]
      rw [decide_eq_false (by omega), decide_eq_false (by omega)]
    · simp only [hdc, ite_false, Nat.add_zero]; exact g.tags_hi d hd1

/-- Playing a high stone `(c, p)` when `1 ≤ c.val` and `cfg.N + D ≤ (R c).length`:
    preserves ALL visible fields and simply flips `tags` bit `c`! -/
theorem boardGeom_play_high {cfg : Cfg} {D H : Nat} {R : Board 5} {r : Rec}
    (g : BoardGeom cfg D H R r) (c : Fin 5) (p : Player) (hl : Legal H R c)
    (hc1 : 1 ≤ c.val) (hgeZ : cfg.N + D ≤ (R c).length) :
    BoardGeom cfg D H (play R c p) { r with tags := Nat.xor r.tags (Nat.shiftLeft 1 c.val) } := by
  have hf := g.facts
  have hN14 := hf.N_ge14
  have hNe := hf.nEven
  have hDe := g.hDe
  have hc0 : (0 : Fin 5) ≠ c := by intro h; rw [← h] at hc1; simp at hc1
  have hK8 : ∀ d : Fin 5, cfg.stretch = true → 2 ≤ d.val → cfg.K d.val ≤ 8 := by
    intro d hst hd; rcases fin5_cases' d with rfl | rfl | rfl | rfl | rfl <;> unfold Cfg.K <;> simp [hst] at hd ⊢
  have hht_eq : ∀ i, ({ r with tags := Nat.xor r.tags (Nat.shiftLeft 1 c.val) } : Rec).ht i = r.ht i := fun i => by
    match i with | 0 | 1 | 2 | 3 | 4 | _ + 5 => rfl
  refine
    { hspec := g.hspec, hDe := g.hDe, hDfix := g.hDfix, hHe := g.hHe, hZH := g.hZH
      valid := play_valid g.valid hl
      col0_h := by rw [play_ne _ _ _ _ hc0]; exact g.col0_h
      col0_vis := fun y hy => by rw [play_ne _ _ _ _ hc0]; exact g.col0_vis y hy
      col0_5_black := fun h => by rw [play_ne _ _ _ _ hc0] at h ⊢; exact g.col0_5_black h
      col0_hi := fun y h1 h2 => by rw [play_ne _ _ _ _ hc0] at h2 ⊢; exact g.col0_hi y h1 h2
      col1_ge := by rw [play_len]; have := g.col1_ge; omega
      col1_wall := fun y hy => by
        by_cases h1 : c = 1
        · subst h1; rw [play_eq, stone_append, if_pos (by have := g.col1_ge; omega)]; exact g.col1_wall y hy
        · rw [play_ne _ _ _ _ (Ne.symm h1)]; exact g.col1_wall y hy
      col1_h := by
        rw [play_len]; by_cases h1 : c = 1
        · subst h1; simp only [ite_true]; have := g.col1_h; have hlow1 : cfg.low 1 = cfg.N - 3 := rfl; omega
        · simp only [Ne.symm h1, ite_false, Nat.add_zero]; exact g.col1_h
      col1_vis := fun y hy => by
        change y < r.h1 at hy
        by_cases h1 : c = 1
        · subst h1; have hlow1 : cfg.low 1 = cfg.N - 3 := rfl; have := g.ht_le_size 1; change r.h1 ≤ 3 at this
          rw [play_eq, stone_append, if_pos (by omega)]; exact g.col1_vis y hy
        · rw [play_ne _ _ _ _ (Ne.symm h1)]; exact g.col1_vis y hy
      col234_fix := fun hst d hd => by
        have hD0 := g.hDfix hst
        obtain ⟨hh0, hq0, hd0, hvis0⟩ := g.col234_fix hst d hd
        rw [hht_eq]
        by_cases hdc : d = c
        · subst hdc
          have hsz : r.ht d.val ≤ cfg.N := by
            have := g.ht_le_size d; rcases fin5_cases' d with rfl | rfl | rfl | rfl | rfl <;> simp [Cfg.size] at hd this ⊢ <;> omega
          refine ⟨by rw [play_len_self]; omega, hq0, hd0, fun y hy => ?_⟩
          rw [play_eq, stone_append, if_pos (by omega)]; exact hvis0 y hy
        · rw [play_ne _ _ _ _ hdc]; exact ⟨hh0, hq0, hd0, hvis0⟩
      col234_lo := fun hst d hd hlo => by
        rw [hht_eq]
        by_cases hdc : d = c
        · subst hdc; rw [play_len_self] at hlo; have := hK8 d hst hd; omega
        · rw [play_ne _ _ _ _ hdc] at hlo ⊢; exact g.col234_lo hst d hd hlo
      col234_gap := fun hst d hd h1 h2 => by
        rw [hht_eq]
        by_cases hdc : d = c
        · subst hdc; rw [play_len_self] at h2; have := hK8 d hst hd; omega
        · rw [play_ne _ _ _ _ hdc] at h1 h2 ⊢; exact g.col234_gap hst d hd h1 h2
      col234_hi := fun hst d hd hgt => by
        rw [hht_eq]
        by_cases hdc : d = c
        · subst hdc; have := hK8 d hst hd
          obtain ⟨hh0, hq0⟩ := g.col234_hi hst d hd (by omega)
          rw [play_len_self]; exact ⟨by omega, hq0⟩
        · rw [play_ne _ _ _ _ hdc] at hgt ⊢; exact g.col234_hi hst d hd hgt
      col234_vis_lo := fun hst d hd y hy => by
        by_cases hdc : d = c
        · subst hdc; have := hK8 d hst hd
          rw [play_eq, stone_append, if_pos (by omega)]; exact g.col234_vis_lo hst d hd y hy
        · rw [play_ne _ _ _ _ hdc]; exact g.col234_vis_lo hst d hd y hy
      col234_vis_hi := fun hst d hd y h1 h2 => by
        rw [hht_eq] at h2
        by_cases hdc : d = c
        · subst hdc; have hsz : r.ht d.val ≤ cfg.N := by
            have := g.ht_le_size d; rcases fin5_cases' d with rfl | rfl | rfl | rfl | rfl <;> simp [Cfg.size] at hd this ⊢ <;> omega
          rw [play_eq, stone_append, if_pos (by omega)]; exact g.col234_vis_hi hst d hd y h1 h2
        · rw [play_ne _ _ _ _ hdc]; exact g.col234_vis_hi hst d hd y h1 h2
      gap_no_exc := fun hst d hd y h1 h2 hw => by
        by_cases hdc : d = c
        · subst hdc; have := hK8 d hst hd
          rw [play_eq, stone_append, if_pos (by omega)] at hw
          rw [play_eq, stone_append, if_pos (by omega)]
          exact g.gap_no_exc hst d hd y h1 h2 hw
        · rw [play_ne _ _ _ _ hdc] at hw ⊢; exact g.gap_no_exc hst d hd y h1 h2 hw
      d_inv := fun hst d hd24 hd0 y h1 h2 hyev hylt => by
        by_cases hdc : d = c
        · subst hdc; have := hK8 d hst (by omega)
          rw [play_eq, stone_append, if_pos (by omega)]
          exact g.d_inv hst d hd24 hd0 y h1 h2 hyev (by omega)
        · rw [play_ne _ _ _ _ hdc] at hylt ⊢; exact g.d_inv hst d hd24 hd0 y h1 h2 hyev hylt
      tags_0 := by
        change (r.tags ^^^ (1 <<< c.val)).testBit 0 = false
        rw [Nat.testBit_xor, testBit_one_shl_op, g.tags_0, decide_eq_false (by omega)]; rfl
      tags_hi := fun d hd1 => by
        change (r.tags ^^^ (1 <<< c.val)).testBit d.val = _
        rw [Nat.testBit_xor, testBit_one_shl_op, g.tags_hi d hd1, play_len]
        by_cases hdc : d = c
        · subst hdc; simp only [decide_true, ite_true]
          by_cases hgt : cfg.N + D < (R d).length
          · by_cases hp : (R d).length % 2 = 1
            · rw [decide_eq_true ⟨hgt, hp⟩, decide_eq_false (by omega)]; rfl
            · rw [decide_eq_false (by omega), decide_eq_true ⟨by omega, by omega⟩]; rfl
          · have heq : (R d).length = cfg.N + D := by omega
            rw [decide_eq_false (by omega), decide_eq_true ⟨by omega, by omega⟩]; rfl
        · have hne : c.val ≠ d.val := fun h => hdc (Fin.ext h.symm)
          simp [hne, hdc]
      b_lt := g.b_lt, q_mask := g.q_mask, d_mask := g.d_mask
      tags_mask := fun i hi => by
        change (r.tags ^^^ (1 <<< c.val)).testBit i = true at hi
        rw [Nat.testBit_xor, testBit_one_shl_op] at hi
        by_cases hci : c.val = i
        · have := c.isLt; omega
        · simp [hci] at hi; exact g.tags_mask i hi }

/-- Playing a Black stone inside the gap `[K j, K j + D)` on column `j ≥ 2` (`stretch = true`):
    flips `q` bit `j` and sets `d` bit `j` when `j ≠ 3`. -/
theorem boardGeom_play_gap_black {cfg : Cfg} {D H : Nat} {R1 : Board 5} {rwRec : Rec}
    (gW : BoardGeom cfg D H R1 rwRec) (j : Fin 5) (hj_legal : Legal H R1 j)
    (hst : cfg.stretch = true) (hj2 : 2 ≤ j.val)
    (hjK : rwRec.ht j.val = cfg.K j.val)
    (hgeK : cfg.K j.val ≤ (R1 j).length) (hInGap : (R1 j).length < cfg.K j.val + D) :
    BoardGeom cfg D H (play R1 j .black)
      { rwRec with q := Nat.xor rwRec.q (Nat.shiftLeft 1 j.val),
                   d := if !(Nat.beq j.val 3) then Nat.lor rwRec.d (Nat.shiftLeft 1 j.val) else rwRec.d } := by
  have hf := gW.facts
  have hN14 := hf.N_ge14
  have h0j : (0 : Fin 5) ≠ j := by intro h; rw [← h] at hj2; simp at hj2
  have h1j : (1 : Fin 5) ≠ j := by intro h; rw [← h] at hj2; simp at hj2
  have hK8 : cfg.K j.val ≤ 8 := by
    rcases fin5_cases' j with rfl | rfl | rfl | rfl | rfl <;> unfold Cfg.K <;> simp [hst] at hj2 ⊢
  set uGap : Rec := { rwRec with q := Nat.xor rwRec.q (Nat.shiftLeft 1 j.val),
                                 d := if !(Nat.beq j.val 3) then Nat.lor rwRec.d (Nat.shiftLeft 1 j.val) else rwRec.d }
  have hht_eq : ∀ i, uGap.ht i = rwRec.ht i := fun i => by
    match i with | 0 | 1 | 2 | 3 | 4 | _ + 5 => rfl
  refine
    { hspec := gW.hspec, hDe := gW.hDe, hDfix := gW.hDfix, hHe := gW.hHe, hZH := gW.hZH
      valid := play_valid gW.valid hj_legal
      col0_h := by rw [play_ne _ _ _ _ h0j]; exact gW.col0_h
      col0_vis := fun y hy => by rw [play_ne _ _ _ _ h0j]; exact gW.col0_vis y hy
      col0_5_black := fun h => by rw [play_ne _ _ _ _ h0j] at h ⊢; exact gW.col0_5_black h
      col0_hi := fun y h1 h2 => by rw [play_ne _ _ _ _ h0j] at h2 ⊢; exact gW.col0_hi y h1 h2
      col1_ge := by rw [play_ne _ _ _ _ h1j]; exact gW.col1_ge
      col1_wall := fun y hy => by rw [play_ne _ _ _ _ h1j]; exact gW.col1_wall y hy
      col1_h := by rw [play_ne _ _ _ _ h1j]; exact gW.col1_h
      col1_vis := fun y hy => by rw [play_ne _ _ _ _ h1j]; exact gW.col1_vis y hy
      col234_fix := fun h => by rw [hst] at h; cases h
      col234_lo := fun _ d hd hlo => by
        rw [hht_eq]
        by_cases hdj : d = j
        · subst d; rw [play_len_self] at hlo; omega
        · rw [play_ne _ _ _ _ hdj] at hlo ⊢
          obtain ⟨hh0, hq0, hd0⟩ := gW.col234_lo hst d hd hlo
          refine ⟨hh0, ?_, ?_⟩
          · dsimp only [uGap]; change (rwRec.q ^^^ (1 <<< j.val)).testBit d.val = false
            rw [Nat.testBit_xor, testBit_one_shl_op, decide_eq_false (by intro h; exact hdj (Fin.ext h.symm)), hq0]; rfl
          · dsimp only [uGap]; split
            · change (rwRec.d ||| (1 <<< j.val)).testBit d.val = false
              rw [Nat.testBit_or, testBit_one_shl_op, decide_eq_false (by intro h; exact hdj (Fin.ext h.symm)), hd0]; rfl
            · exact hd0
      col234_gap := fun _ d hd h1 h2 => by
        rw [hht_eq]
        by_cases hdj : d = j
        · subst d; rw [play_len_self] at h1 h2 ⊢
          obtain ⟨hh0, hq0⟩ := gW.col234_gap hst j hj2 hgeK (by omega)
          refine ⟨hh0, ?_⟩
          dsimp only [uGap]; change (rwRec.q ^^^ (1 <<< j.val)).testBit j.val = _
          rw [Nat.testBit_xor, testBit_one_shl_op, decide_eq_true rfl, hq0]
          by_cases hp : ((R1 j).length - cfg.K j.val) % 2 = 1
          · rw [decide_eq_true hp, decide_eq_false (by omega)]; rfl
          · rw [decide_eq_false hp, decide_eq_true (by omega)]; rfl
        · simp only [play_ne _ _ _ _ hdj] at h1 h2 ⊢
          obtain ⟨hh0, hq0⟩ := gW.col234_gap hst d hd h1 h2
          refine ⟨hh0, ?_⟩
          dsimp only [uGap]; change (rwRec.q ^^^ (1 <<< j.val)).testBit d.val = _
          rw [Nat.testBit_xor, testBit_one_shl_op, decide_eq_false (by intro h; exact hdj (Fin.ext h.symm)), hq0]; simp
      col234_hi := fun _ d hd hgt => by
        rw [hht_eq]
        by_cases hdj : d = j
        · subst d; rw [play_len_self] at hgt; omega
        · rw [play_ne _ _ _ _ hdj] at hgt ⊢
          obtain ⟨hh0, hq0⟩ := gW.col234_hi hst d hd hgt
          refine ⟨hh0, ?_⟩
          dsimp only [uGap]; change (rwRec.q ^^^ (1 <<< j.val)).testBit d.val = false
          rw [Nat.testBit_xor, testBit_one_shl_op, decide_eq_false (by intro h; exact hdj (Fin.ext h.symm)), hq0]; rfl
      col234_vis_lo := fun _ d hd y hy => by
        by_cases hdj : d = j
        · subst d; rw [play_eq, stone_append, if_pos (by omega)]; exact gW.col234_vis_lo hst j hj2 y hy
        · rw [play_ne _ _ _ _ hdj]; exact gW.col234_vis_lo hst d hd y hy
      col234_vis_hi := fun _ d hd y h1 h2 => by
        rw [hht_eq] at h2
        by_cases hdj : d = j
        · subst d; omega
        · rw [play_ne _ _ _ _ hdj]; exact gW.col234_vis_hi hst d hd y h1 h2
      gap_no_exc := fun _ d hd y h1 h2 hw => by
        by_cases hdj : d = j
        · subst d; rw [play_eq, stone_append] at hw ⊢
          by_cases hlt' : y < (R1 j).length
          · rw [if_pos hlt'] at hw; rw [if_pos (by omega)]; exact gW.gap_no_exc hst j hj2 y h1 h2 hw
          · rw [if_neg hlt'] at hw; by_cases hyeq : y = (R1 j).length
            · rw [if_pos hyeq] at hw; cases hw
            · rw [if_neg hyeq] at hw; cases hw
        · rw [play_ne _ _ _ _ hdj] at hw ⊢; exact gW.gap_no_exc hst d hd y h1 h2 hw
      d_inv := fun _ d hd24 hd0 y h1 h2 hyev hylt => by
        by_cases hdj : d = j
        · subst d; exfalso
          have hbeq3 : Nat.beq j.val 3 = false := by cases h' : Nat.beq j.val 3; rfl; have := Nat.eq_of_beq_eq_true h'; omega
          dsimp only [uGap] at hd0; rw [hbeq3] at hd0; simp only [Bool.not_false, ↓reduceIte] at hd0
          change (rwRec.d ||| (1 <<< j.val)).testBit j.val = false at hd0
          rw [Nat.testBit_or, testBit_one_shl_op, decide_eq_true rfl, Bool.or_true] at hd0; cases hd0
        · rw [play_ne _ _ _ _ hdj] at hylt ⊢
          have hd0' : rwRec.d.testBit d.val = false := by
            dsimp only [uGap] at hd0; split at hd0
            · change (rwRec.d ||| (1 <<< j.val)).testBit d.val = false at hd0
              rw [Nat.testBit_or, Bool.or_eq_false_iff] at hd0; exact hd0.1
            · exact hd0
          exact gW.d_inv hst d hd24 hd0' y h1 h2 hyev hylt
      tags_0 := gW.tags_0
      tags_hi := fun d hd1 => by
        dsimp only [uGap]; rw [play_len, gW.tags_hi d hd1]
        by_cases hdj : d = j
        · subst d; simp only [ite_true]
          rw [decide_eq_false (by omega), decide_eq_false (by omega)]
        · simp [hdj]
      b_lt := gW.b_lt
      q_mask := fun i hi => by
        change (rwRec.q ^^^ (1 <<< j.val)).testBit i = true at hi
        rw [Nat.testBit_xor, testBit_one_shl_op] at hi
        by_cases hji : j.val = i
        · have := j.isLt; omega
        · simp [hji] at hi; exact gW.q_mask i hi
      d_mask := fun i hi => by
        dsimp only [uGap] at hi; split at hi
        · next hne3 =>
          change (rwRec.d ||| (1 <<< j.val)).testBit i = true at hi
          rw [Nat.testBit_or, testBit_one_shl_op, Bool.or_eq_true, decide_eq_true_eq] at hi
          rcases hi with h | rfl
          · exact gW.d_mask i h
          · have h3 : j.val ≠ 3 := by intro hEq; rw [nat_beq_true_of_eq hEq] at hne3; cases hne3
            have := j.isLt; omega
        · exact gW.d_mask i hi
      tags_mask := gW.tags_mask }

/-! ## Main step theorem (`zInv_step`) and `zInv_safe` -/

theorem zInv_step {cfg : Cfg} {D H : Nat} {bank : KeyBank}
    (hbank : ∀ k, Contains bank k → RecOK cfg bank k)
    {R : Board 5} (inv : ZInvP cfg D H bank R)
    (c : Fin 5) (hc : Legal H R c) :
    ¬ HasFour H (play R c .white) .white ∧
    (BoardFull H (play R c .white) ∨ ∃ e, Legal H (play R c .white) e ∧
      (HasFour H (play (play R c .white) e .black) .black ∨
        ZInvP cfg D H bank (play (play R c .white) e .black) ∨
        Safe H (play (play R c .white) e .black))) := by
  rcases inv with ⟨r, inv⟩
  have g := inv.geom
  have hf := g.facts
  have hNe := hf.nEven
  have hDe := g.hDe
  have hHe := g.hHe
  have hZH := g.hZH
  have hN14 := hf.N_ge14
  have hN16 := hf.N_le16
  have hcl : (R c).length < H := hc
  have hE1 : DiscE (cfg.N + D) (play R c .white) := discE_play_white inv.dE c (inv.dT c) hc
  have hnb1 : ¬ HasFour H (play R c .white) .black :=
    fun h => inv.nb (hasFour_play_other (by decide) h)
  -- Helper: White moving at row ≥ Z (`cfg.N + D ≤ (R c).length`) cannot create a White four!
  have nw_of_geZ : cfg.N + D ≤ (R c).length → ¬ HasFour H (play R c .white) .white := by
    intro hge hwf
    have ht := whiteFour_low (by omega : cfg.N + D ≤ H) hE1 hnb1 hwf
    rw [trunc_play_high .white hge] at ht
    exact inv.nw (hasFour_of_trunc (by omega : cfg.N + D ≤ H) ht)
  -- Extract `recEntryOK` and `checkCol` for `c` from `hbank`!
  obtain ⟨hw, hchk⟩ := hbank r.key inv.inBank
  unfold checkKey at hchk
  simp only [forceRec_eq, force_eq, inv.decode_key, Bool.and_eq_true] at hchk
  obtain ⟨⟨⟨⟨⟨hent, hc0⟩, hc1⟩, hc2⟩, hc3⟩, hc4⟩ := hchk
  set b := Rec.bMask cfg r
  set occ := Rec.occMask cfg r
  set w := Nat.xor occ b
  set ex := Nat.land (Nat.land w (Nat.lor cfg.floorMask (Nat.shiftLeft w 1))) cfg.nonFirstMask
  have hbad0 : badMasks cfg r w ex = false := by
    unfold recEntryOK at hent; simp only [Bool.and_eq_true, Bool.not_eq_true'] at hent; exact hent.2
  have hqd24 : (r.q.testBit 2 = true → r.d.testBit 2 = true) ∧ (r.q.testBit 4 = true → r.d.testBit 4 = true) := by
    unfold recEntryOK at hent
    simp only [Bool.and_eq_true, Bool.or_eq_true] at hent
    have h2 := hent.1.1.1.1.1.1.1.1.1.2
    have h4 := hent.1.1.1.1.1.1.1.1.2
    constructor
    · intro hq2
      rcases h2 with hz | hd2
      · have h1 := (testBit_iff_shr_and_one r.q 2).mp hq2
        have h0 : (r.q >>> 2) &&& 1 = 0 := Nat.eq_of_beq_eq_true hz; omega
      · exact (testBit_iff_shr_and_one r.d 2).mpr (Nat.eq_of_beq_eq_true hd2)
    · intro hq4
      rcases h4 with hz | hd4
      · have h1 := (testBit_iff_shr_and_one r.q 4).mp hq4
        have h0 : (r.q >>> 4) &&& 1 = 0 := Nat.eq_of_beq_eq_true hz; omega
      · exact (testBit_iff_shr_and_one r.d 4).mpr (Nat.eq_of_beq_eq_true hd4)
  have hcol_ok : ∃ h39, checkCol cfg bank r b occ w ex c.val h39 = true := by
    rcases fin5_cases' c with rfl | rfl | rfl | rfl | rfl
    · exact ⟨_, hc0⟩
    · exact ⟨_, hc1⟩
    · exact ⟨_, hc2⟩
    · exact ⟨_, hc3⟩
    · exact ⟨_, hc4⟩
  -- **CASE 1: Col 0 self-loop (`c = 0 ∧ 6 ≤ (R 0).length`)**
  by_cases hcase1 : c = 0 ∧ 6 ≤ (R 0).length
  · obtain ⟨rfl, h6⟩ := hcase1
    have h0ev := inv.col0_ev
    have g1 : BoardGeom cfg D H (play R 0 .white) r :=
      { hspec := g.hspec, hDe := g.hDe, hDfix := g.hDfix, hHe := g.hHe, hZH := g.hZH
        valid := play_valid g.valid hc
        col0_h := by rw [play_len_self]; have := g.col0_h; omega
        col0_vis := fun y hy => by
          rw [play_eq, stone_append, if_pos (by have := g.col0_h; omega)]; exact g.col0_vis y hy
        col0_5_black := fun _ => by
          rw [play_eq, stone_append, if_pos (by omega)]; exact inv.col0_alt 5 (by omega)
        col0_hi := fun y h1 h2 => by
          rw [play_len_self] at h2; rw [play_eq, stone_append]
          by_cases hlt' : y < (R 0).length
          · rw [if_pos hlt']; exact g.col0_hi y h1 hlt'
          · have heq : y = (R 0).length := by omega
            rw [if_neg hlt', if_pos heq, if_pos (by omega)]
        col1_ge := by rw [play_ne _ _ _ _ (by decide)]; exact g.col1_ge
        col1_wall := fun y hy => by rw [play_ne _ _ _ _ (by decide)]; exact g.col1_wall y hy
        col1_h := by rw [play_ne _ _ _ _ (by decide)]; exact g.col1_h
        col1_vis := fun y hy => by rw [play_ne _ _ _ _ (by decide)]; exact g.col1_vis y hy
        col234_fix := fun hst d hd => by rw [play_ne _ _ _ _ (by intro h; subst h; simp at hd)]; exact g.col234_fix hst d hd
        col234_lo := fun hst d hd hlo => by rw [play_ne _ _ _ _ (by intro h; subst h; simp at hd)] at hlo ⊢; exact g.col234_lo hst d hd hlo
        col234_gap := fun hst d hd h1 h2 => by rw [play_ne _ _ _ _ (by intro h; subst h; simp at hd)] at h1 h2 ⊢; exact g.col234_gap hst d hd h1 h2
        col234_hi := fun hst d hd hgt => by rw [play_ne _ _ _ _ (by intro h; subst h; simp at hd)] at hgt ⊢; exact g.col234_hi hst d hd hgt
        col234_vis_lo := fun hst d hd y hy => by rw [play_ne _ _ _ _ (by intro h; subst h; simp at hd)]; exact g.col234_vis_lo hst d hd y hy
        col234_vis_hi := fun hst d hd y h1 h2 => by rw [play_ne _ _ _ _ (by intro h; subst h; simp at hd)]; exact g.col234_vis_hi hst d hd y h1 h2
        gap_no_exc := fun hst d hd y h1 h2 hw => by rw [play_ne _ _ _ _ (by intro h; subst h; simp at hd)] at hw ⊢; exact g.gap_no_exc hst d hd y h1 h2 hw
        d_inv := fun hst d hd24 hd0 y h1 h2 hyev hlt => by rw [play_ne _ _ _ _ (by intro h; subst h; simp at hd24)] at hlt ⊢; exact g.d_inv hst d hd24 hd0 y h1 h2 hyev hlt
        tags_0 := g.tags_0
        tags_hi := fun d hd1 => by rw [play_ne _ _ _ _ (by intro h; subst h; simp at hd1)]; exact g.tags_hi d hd1
        b_lt := g.b_lt, q_mask := g.q_mask, d_mask := g.d_mask, tags_mask := g.tags_mask }
    have hnw1 : ¬ HasFour H (play R 0 .white) .white := g1.bad_sound hE1 hnb1 hbad0
    have he : Legal H (play R 0 .white) 0 := by show (play R 0 .white 0).length < H; rw [play_len_self]; omega
    refine ⟨hnw1, Or.inr ⟨0, he, ?_⟩⟩
    by_cases hbw : HasFour H (play (play R 0 .white) 0 .black) .black
    · exact Or.inl hbw
    right; left
    refine ⟨r,
      { geom :=
          { hspec := g.hspec, hDe := g.hDe, hDfix := g.hDfix, hHe := g.hHe, hZH := g.hZH
            valid := play_valid g1.valid he
            col0_h := by rw [play_len_self, play_len_self]; have := g.col0_h; omega
            col0_vis := fun y hy => by
              rw [play_eq, stone_append, if_pos (by rw [play_len_self]; have := g.col0_h; omega)]; exact g1.col0_vis y hy
            col0_5_black := fun _ => by
              rw [play_eq, stone_append, if_pos (by rw [play_len_self]; omega)]; exact g1.col0_5_black (by rw [play_len_self]; omega)
            col0_hi := fun y h1 h2 => by
              rw [play_len_self] at h2; rw [play_eq, stone_append]
              by_cases hlt' : y < (play R 0 .white 0).length
              · rw [if_pos hlt']; exact g1.col0_hi y h1 hlt'
              · have heq : y = (play R 0 .white 0).length := by omega
                rw [play_len_self] at heq
                rw [if_neg hlt', if_pos (by rw [play_len_self]; exact heq), if_neg (by omega)]
            col1_ge := by rw [play_ne _ _ _ _ (by decide)]; exact g1.col1_ge
            col1_wall := fun y hy => by rw [play_ne _ _ _ _ (by decide)]; exact g1.col1_wall y hy
            col1_h := by rw [play_ne _ _ _ _ (by decide)]; exact g1.col1_h
            col1_vis := fun y hy => by rw [play_ne _ _ _ _ (by decide)]; exact g1.col1_vis y hy
            col234_fix := fun hst d hd => by rw [play_ne _ _ _ _ (by intro h; subst h; simp at hd)]; exact g1.col234_fix hst d hd
            col234_lo := fun hst d hd hlo => by rw [play_ne _ _ _ _ (by intro h; subst h; simp at hd)] at hlo ⊢; exact g1.col234_lo hst d hd hlo
            col234_gap := fun hst d hd h1 h2 => by rw [play_ne _ _ _ _ (by intro h; subst h; simp at hd)] at h1 h2 ⊢; exact g1.col234_gap hst d hd h1 h2
            col234_hi := fun hst d hd hgt => by rw [play_ne _ _ _ _ (by intro h; subst h; simp at hd)] at hgt ⊢; exact g1.col234_hi hst d hd hgt
            col234_vis_lo := fun hst d hd y hy => by rw [play_ne _ _ _ _ (by intro h; subst h; simp at hd)]; exact g1.col234_vis_lo hst d hd y hy
            col234_vis_hi := fun hst d hd y h1 h2 => by rw [play_ne _ _ _ _ (by intro h; subst h; simp at hd)]; exact g1.col234_vis_hi hst d hd y h1 h2
            gap_no_exc := fun hst d hd y h1 h2 hw => by rw [play_ne _ _ _ _ (by intro h; subst h; simp at hd)] at hw ⊢; exact g1.gap_no_exc hst d hd y h1 h2 hw
            d_inv := fun hst d hd24 hd0 y h1 h2 hyev hlt => by rw [play_ne _ _ _ _ (by intro h; subst h; simp at hd24)] at hlt ⊢; exact g1.d_inv hst d hd24 hd0 y h1 h2 hyev hlt
            tags_0 := g.tags_0
            tags_hi := fun d hd1 => by rw [play_ne _ _ _ _ (by intro h; subst h; simp at hd1)]; exact g1.tags_hi d hd1
            b_lt := g.b_lt, q_mask := g.q_mask, d_mask := g.d_mask, tags_mask := g.tags_mask }
        tm := toMove_play_black (toMove_play_white inv.tm 0) 0
        nw := fun h => hnw1 (hasFour_play_other (by decide) h)
        nb := hbw
        dE := discE_play_black hE1 0
        dT := fun d => by
          by_cases hd : d = 0
          · subst hd; exact tcol_play_self_black _ _ _ 0
          · exact (tcol_play_ne .black hd).mpr ((tcol_play_ne .white hd).mpr (inv.dT d))
        col0_ev := by rw [play_len_self, play_len_self]; omega
        col0_alt := fun y hy => by
          rw [play_len_self, play_len_self] at hy
          rw [play_eq, play_eq, stone_append, stone_append]
          have hl1 : (R 0 ++ [Player.white]).length = (R 0).length + 1 := by simp
          by_cases h1 : y < (R 0).length
          · rw [if_pos (by omega), if_pos h1]; exact inv.col0_alt y h1
          · by_cases h2 : y = (R 0).length
            · rw [if_pos (by omega), if_neg h1, if_pos h2, if_pos (by omega)]
            · rw [if_neg (by omega), if_pos (by omega), if_neg (by omega)]
        gap_top := fun hst d hd h1 h2 => by
          rw [play_ne _ _ _ _ (by intro h; subst h; simp at hd), play_ne _ _ _ _ (by intro h; subst h; simp at hd)] at h1 h2 ⊢
          exact inv.gap_top hst d hd h1 h2
        inBank := inv.inBank }⟩
  -- **CASE 2: High/Z even column (`1 ≤ c ∧ Z ≤ (R c).length ∧ (R c).length % 2 = 0`) → self-loop!**
  by_cases hcase2 : 1 ≤ c.val ∧ cfg.N + D ≤ (R c).length ∧ (R c).length % 2 = 0
  · obtain ⟨hc1, hgeZ, hcev⟩ := hcase2
    have hnw1 := nw_of_geZ hgeZ
    have he : Legal H (play R c .white) c := by show (play R c .white c).length < H; rw [play_len_self]; omega
    refine ⟨hnw1, Or.inr ⟨c, he, ?_⟩⟩
    by_cases hbw : HasFour H (play (play R c .white) c .black) .black
    · exact Or.inl hbw
    right; left
    have g1 := boardGeom_play_high g c .white hc hc1 hgeZ
    have g2 := boardGeom_play_high g1 c .black he hc1 (by rw [play_len_self]; omega)
    have hr2 : ({ { r with tags := Nat.xor r.tags (Nat.shiftLeft 1 c.val) } with
        tags := Nat.xor (Nat.xor r.tags (Nat.shiftLeft 1 c.val)) (Nat.shiftLeft 1 c.val) } : Rec) = r := by
      have hxor : Nat.xor (Nat.xor r.tags (Nat.shiftLeft 1 c.val)) (Nat.shiftLeft 1 c.val) = r.tags := by
        apply Nat.eq_of_testBit_eq; intro k
        change ((r.tags ^^^ (1 <<< c.val)) ^^^ (1 <<< c.val)).testBit k = r.tags.testBit k
        simp only [Nat.testBit_xor]; cases r.tags.testBit k <;> cases (1 <<< c.val).testBit k <;> rfl
      rw [hxor]
    rw [hr2] at g2
    have h0c : (0 : Fin 5) ≠ c := by intro h; rw [← h] at hc1; simp at hc1
    have hK8 : ∀ d : Fin 5, cfg.stretch = true → 2 ≤ d.val → cfg.K d.val ≤ 8 := by
      intro d hst hd; rcases fin5_cases' d with rfl | rfl | rfl | rfl | rfl <;> unfold Cfg.K <;> simp [hst] at hd ⊢
    exact ⟨r,
      { geom := g2
        tm := toMove_play_black (toMove_play_white inv.tm c) c
        nw := fun h => hnw1 (hasFour_play_other (by decide) h)
        nb := hbw
        dE := discE_play_black hE1 c
        dT := fun d => by
          by_cases hd : d = c
          · subst hd; exact tcol_play_self_black _ _ _ d
          · exact (tcol_play_ne .black hd).mpr ((tcol_play_ne .white hd).mpr (inv.dT d))
        col0_ev := by rw [play_ne _ _ _ _ h0c, play_ne _ _ _ _ h0c]; exact inv.col0_ev
        col0_alt := fun y hy => by rw [play_ne _ _ _ _ h0c, play_ne _ _ _ _ h0c] at hy ⊢; exact inv.col0_alt y hy
        gap_top := fun hst d hd h1 h2 => by
          by_cases hdc : d = c
          · subst hdc; rw [play_len_self, play_len_self] at h2; have := hK8 d hst hd; omega
          · rw [play_ne _ _ _ _ hdc, play_ne _ _ _ _ hdc] at h1 h2 ⊢; exact inv.gap_top hst d hd h1 h2
        inBank := inv.inBank }⟩
  -- **CASE 3: High odd column (`1 ≤ c ∧ Z < (R c).length ∧ (R c).length % 2 = 1`, `r.tags.testBit c = true`)!**
  by_cases hcase3 : 1 ≤ c.val ∧ cfg.N + D < (R c).length ∧ (R c).length % 2 = 1
  · obtain ⟨hc1, hgtZ, hcodd⟩ := hcase3
    have hnw1 := nw_of_geZ (by omega)
    have h0c : (0 : Fin 5) ≠ c := by intro h; rw [← h] at hc1; simp at hc1
    have hK8 : ∀ d : Fin 5, cfg.stretch = true → 2 ≤ d.val → cfg.K d.val ≤ 8 := by
      intro d hst hd; rcases fin5_cases' d with rfl | rfl | rfl | rfl | rfl <;> unfold Cfg.K <;> simp [hst] at hd ⊢
    -- Subcase 3a: Non-cap odd stutter (`(R c).length + 1 < H`) → self-loop!
    by_cases hnoncap : (R c).length + 1 < H
    · have he : Legal H (play R c .white) c := by show (play R c .white c).length < H; rw [play_len_self]; omega
      refine ⟨hnw1, Or.inr ⟨c, he, ?_⟩⟩
      by_cases hbw : HasFour H (play (play R c .white) c .black) .black
      · exact Or.inl hbw
      right; left
      have g1 := boardGeom_play_high g c .white hc hc1 (by omega)
      have g2 := boardGeom_play_high g1 c .black he hc1 (by rw [play_len_self]; omega)
      have hr2 : ({ { r with tags := Nat.xor r.tags (Nat.shiftLeft 1 c.val) } with
          tags := Nat.xor (Nat.xor r.tags (Nat.shiftLeft 1 c.val)) (Nat.shiftLeft 1 c.val) } : Rec) = r := by
        have hxor : Nat.xor (Nat.xor r.tags (Nat.shiftLeft 1 c.val)) (Nat.shiftLeft 1 c.val) = r.tags := by
          apply Nat.eq_of_testBit_eq; intro k
          change ((r.tags ^^^ (1 <<< c.val)) ^^^ (1 <<< c.val)).testBit k = r.tags.testBit k
          simp only [Nat.testBit_xor]; cases r.tags.testBit k <;> cases (1 <<< c.val).testBit k <;> rfl
        rw [hxor]
      rw [hr2] at g2
      exact ⟨r,
        { geom := g2
          tm := toMove_play_black (toMove_play_white inv.tm c) c
          nw := fun h => hnw1 (hasFour_play_other (by decide) h)
          nb := hbw
          dE := discE_play_black hE1 c
          dT := fun d => by
            by_cases hd : d = c
            · subst hd; exact tcol_play_self_black _ _ _ d
            · exact (tcol_play_ne .black hd).mpr ((tcol_play_ne .white hd).mpr (inv.dT d))
          col0_ev := by rw [play_ne _ _ _ _ h0c, play_ne _ _ _ _ h0c]; exact inv.col0_ev
          col0_alt := fun y hy => by rw [play_ne _ _ _ _ h0c, play_ne _ _ _ _ h0c] at hy ⊢; exact inv.col0_alt y hy
          gap_top := fun hst d hd h1 h2 => by
            by_cases hdc : d = c
            · subst hdc; rw [play_len_self, play_len_self] at h2; have := hK8 d hst hd; omega
            · rw [play_ne _ _ _ _ hdc, play_ne _ _ _ _ hdc] at h1 h2 ⊢; exact inv.gap_top hst d hd h1 h2
          inBank := inv.inBank }⟩
    -- Subcase 3b: True cap (`(R c).length + 1 = H`)!
    · have hcap_eq : (R c).length + 1 = H := by omega
      refine ⟨hnw1, ?_⟩
      by_cases hfull : BoardFull H (play R c .white)
      · exact Or.inl hfull
      right
      set R1 := play R c .white
      have hT1 : ∀ d : Fin 5, TCol (cfg.N + D) H R1 d := fun d => by
        by_cases hdc : d = c
        · subst hdc; intro hlt; dsimp only [R1] at hlt; rw [play_len_self] at hlt; omega
        · exact (tcol_play_ne .white hdc).mpr (inv.dT d)
      set rwRec : Rec := { r with tags := Nat.xor r.tags (Nat.shiftLeft 1 c.val) }
      have gW : BoardGeom cfg D H R1 rwRec := boardGeom_play_high g c .white hc hc1 (by omega)
      -- Unpack `checkCol` on `cap = true`!
      obtain ⟨h39, hcc⟩ := hcol_ok
      unfold checkCol at hcc
      simp only [force_eq, forceRec_eq, forceBool_eq] at hcc
      have htag_t : r.tags.testBit c.val = true := by rw [g.tags_hi c hc1]; exact decide_eq_true ⟨hgtZ, hcodd⟩
      have hcap1 : Nat.beq (Nat.land (Nat.shiftRight r.tags c.val) 1) 1 = true :=
        nat_beq_true_of_eq ((testBit_iff_shr_and_one r.tags c.val).mp htag_t)
      have hq0 : Nat.beq (Nat.land (Nat.shiftRight r.q c.val) 1) 1 = false := by
        have hqf : r.q.testBit c.val = false := by
          rcases fin5_cases' c with rfl | rfl | rfl | rfl | rfl
          · simp at hc1
          · cases h' : r.q.testBit 1 with
            | false => exact h'
            | true => have := g.q_mask 1 h'; omega
          · cases hst : cfg.stretch
            · exact (g.col234_fix hst 2 (by decide)).2.1
            · exact (g.col234_hi hst 2 (by decide) (by have := hK8 2 hst (by decide); omega)).2
          · cases hst : cfg.stretch
            · exact (g.col234_fix hst 3 (by decide)).2.1
            · exact (g.col234_hi hst 3 (by decide) (by have := hK8 3 hst (by decide); omega)).2
          · cases hst : cfg.stretch
            · exact (g.col234_fix hst 4 (by decide)).2.1
            · exact (g.col234_hi hst 4 (by decide) (by have := hK8 4 hst (by decide); omega)).2
        cases h' : Nat.beq (Nat.land (Nat.shiftRight r.q c.val) 1) 1
        · rfl
        · have := (testBit_iff_shr_and_one r.q c.val).mpr (Nat.eq_of_beq_eq_true h'); rw [hqf] at this; cases this
      rw [hcap1, hq0] at hcc
      simp only [Bool.not_true, Bool.and_false, Bool.false_eq_true, ↓reduceIte] at hcc
      set jNat := Nat.land (Nat.shiftRight h39 36) 7
      set outA := Nat.land (Nat.shiftRight h39 18) 262143
      set outB := Nat.land h39 262143
      have hj_lt5 : jNat < 5 ∧ jNat ≠ c.val := by
        by_contra h
        have ht : (Nat.ble 5 jNat || Nat.beq jNat c.val) = true := by
          rw [Bool.or_eq_true]
          by_cases h5 : 5 ≤ jNat
          · exact Or.inl (Nat.ble_eq.mpr h5)
          · exact Or.inr (nat_beq_true_of_eq (by omega))
        rw [ht] at hcc; cases hcc
      have hj_ok_f : (Nat.ble 5 jNat || Nat.beq jNat c.val) = false := by
        rw [Bool.or_eq_false_iff]; constructor
        · cases h' : Nat.ble 5 jNat; rfl; have := Nat.le_of_ble_eq_true h'; omega
        · cases h' : Nat.beq jNat c.val; rfl; have := Nat.eq_of_beq_eq_true h'; omega
      rw [hj_ok_f] at hcc; simp only [Bool.false_eq_true, ↓reduceIte] at hcc
      let j : Fin 5 := ⟨jNat, hj_lt5.1⟩
      have hj_ne_c : j ≠ c := fun h => hj_lt5.2 (congrArg Fin.val h)
      set R2 := play R1 j .black
      -- Helper to finish any valid `(u, out)` from cap branch (`bOnly = false`)
      have hcap_finish : ∀ (hj_legal : Legal H R1 j) (u : Rec) (out : Nat) (fresh : Bool),
          BoardGeom cfg D H R2 u →
          (j = 0 → rwRec.h0 < 6) →
          (fresh = true → ∃ r3 : Nat, r3 % 2 = 1 ∧ 9 ≤ r3 ∧ r3 ≤ 7 + D ∧ stone (R2 3) r3 = some .black) →
          checkOutcome cfg bank u (Rec.bMask cfg u) (Rec.occMask cfg u)
            (Nat.xor (Rec.occMask cfg u) (Rec.bMask cfg u)) fresh out false = true →
          Legal H R1 j ∧ (HasFour H R2 .black ∨ ZInvP cfg D H bank R2 ∨ Safe H R2) := by
        intro hj_legal u out fresh g2 hj0_lt6 hfr hok
        refine ⟨hj_legal, ?_⟩
        by_cases hbw : HasFour H R2 .black
        · exact Or.inl hbw
        have hE2 : DiscE (cfg.N + D) R2 := discE_play_black hE1 j
        have hT2 : ∀ d : Fin 5, TCol (cfg.N + D) H R2 d := fun d => by
          by_cases hd : d = j
          · subst d; exact tcol_play_self_black _ _ _ j
          · exact (tcol_play_ne .black hd).mpr (hT1 d)
        have hgap2 : cfg.stretch = true → ∀ d : Fin 5, 2 ≤ d.val →
            cfg.K d.val ≤ (R2 d).length → (R2 d).length ≤ cfg.K d.val + D →
            stone (R2 d) ((R2 d).length - 1) = some .black := by
          intro hst d hd h1 h2
          dsimp only [R2, R1] at h1 h2 ⊢
          by_cases hdj : d = j
          · subst d; rw [play_eq, stone_append, List.length_append, List.length_singleton, if_neg (by omega), if_pos (by omega)]
          · rw [play_ne _ _ _ _ hdj] at h1 h2 ⊢
            by_cases hdc : d = c
            · subst hdc; rw [play_len_self] at h2; have := hK8 d hst hd; omega
            · rw [play_ne _ _ _ _ hdc] at h1 h2 ⊢; exact inv.gap_top hst d hd h1 h2
        have h0e2 : 6 ≤ (R2 0).length → (R2 0).length % 2 = 0 ∧ (6 < (R2 0).length ∨ stone (R2 0) 5 = some .black) := by
          intro h6
          dsimp only [R2, R1] at h6 ⊢
          by_cases hj0 : j = 0
          · exfalso
            have := hj0_lt6 hj0
            have hgh := gW.col0_h; dsimp only [R1] at hgh; rw [play_ne _ _ _ _ h0c] at hgh
            rw [hj0, play_len_self, play_ne _ _ _ _ h0c] at h6; have := inv.col0_ev; omega
          · rw [play_ne _ _ _ _ (Ne.symm hj0), play_ne _ _ _ _ h0c] at h6 ⊢; exact inv.h0e h6
        by_cases hout : out < 128
        · have hex := g2.checkOutcome_exit_sound hE2 hT2 (toMove_play_black (toMove_play_white inv.tm c) j)
            (fun h => hnw1 (hasFour_play_other (by decide) h)) h0e2 hgap2 hfr hout hok
          rcases hex with hb | ⟨_, hs⟩
          · exact Or.inl hb
          · exact Or.inr (Or.inr hs)
        · unfold checkOutcome at hok
          rw [Nat.ble_eq.mpr (by omega : 128 ≤ out)] at hok
          simp only [↓reduceIte, Bool.false_eq_true, force_eq] at hok
          split at hok
          · next hu0 =>
            simp only [Bool.and_eq_true] at hu0
            have hu0_ev : u.h0 % 2 = 0 := by
              have := Nat.eq_of_beq_eq_true hu0.1; change u.h0 &&& 1 = 0 at this; rw [Nat.and_one_is_mod] at this; exact this
            have hj0_ne : j ≠ 0 := by
              intro hj0
              have := hj0_lt6 hj0
              have hgh := gW.col0_h; dsimp only [R1] at hgh; rw [play_ne _ _ _ _ h0c] at hgh
              have hlen2 : (R2 0).length = (R 0).length + 1 := by
                dsimp only [R2, R1]; rw [hj0, play_len_self, play_ne _ _ _ _ h0c]
              have := g2.col0_h; have := inv.col0_ev; omega
            have h0ev2 : (R2 0).length % 2 = 0 := by
              dsimp only [R2, R1]; rw [play_ne _ _ _ _ (Ne.symm hj0_ne), play_ne _ _ _ _ h0c]; exact inv.col0_ev
            have h0alt2 : ∀ y < (R2 0).length, stone (R2 0) y = some (if y % 2 = 0 then .white else .black) := by
              intro y hy; dsimp only [R2, R1] at hy ⊢
              rw [play_ne _ _ _ _ (Ne.symm hj0_ne), play_ne _ _ _ _ h0c] at hy ⊢; exact inv.col0_alt y hy
            right; left
            exact ⟨u,
              { geom := g2, tm := toMove_play_black (toMove_play_white inv.tm c) j
                nw := fun h => hnw1 (hasFour_play_other (by decide) h), nb := hbw
                dE := hE2, dT := hT2, col0_ev := h0ev2, col0_alt := h0alt2
                gap_top := hgap2, inBank := memAt_sound hok }⟩
          · cases hok
      -- Split on `rwRec.ht j = cfg.size j` (high odd reply) vs `< cfg.size j` (visible/gap reply)!
      by_cases hbd : Nat.beq (rwRec.ht j.val) (cfg.size j.val) = true
      · rw [hbd] at hcc; simp only [↓reduceIte] at hcc
        have hjOdd_b : Nat.beq (Nat.land (Nat.shiftRight rwRec.tags j.val) 1) 1 = true := by
          cases h' : Nat.beq (Nat.land (Nat.shiftRight rwRec.tags j.val) 1) 1
          · rw [h'] at hcc; simp at hcc
          · rfl
        rw [hjOdd_b] at hcc; simp only [↓reduceIte] at hcc
        have hjOdd : rwRec.tags.testBit j.val = true := (testBit_iff_shr_and_one rwRec.tags j.val).mpr (Nat.eq_of_beq_eq_true hjOdd_b)
        have hj1 : 1 ≤ j.val := by have := gW.tags_mask j.val hjOdd; omega
        have hj_hi : cfg.N + D < (R1 j).length ∧ (R1 j).length % 2 = 1 := by
          have := gW.tags_hi j hj1; rw [hjOdd] at this; exact of_decide_eq_true this.symm
        have hj_legal : Legal H R1 j := by show (R1 j).length < H; have := gW.valid j; omega
        set u : Rec := { rwRec with tags := Nat.xor rwRec.tags (Nat.shiftLeft 1 j.val) }
        have g2 : BoardGeom cfg D H R2 u := boardGeom_play_high gW j .black hj_legal hj1 (by omega)
        exact ⟨j, hcap_finish hj_legal u outA false g2 (fun h => by rw [h] at hj1; simp at hj1) (fun h => by cases h) hcc⟩
      · have hbd_f : Nat.beq (rwRec.ht j.val) (cfg.size j.val) = false := by cases h' : Nat.beq (rwRec.ht j.val) (cfg.size j.val) <;> simp_all
        rw [hbd_f] at hcc; simp only [Bool.false_eq_true, ↓reduceIte] at hcc
        have hj_lt : rwRec.ht j.val < cfg.size j.val := by
          have hle := gW.ht_le_size j; have hne : rwRec.ht j.val ≠ cfg.size j.val := fun h => by rw [nat_beq_true_of_eq h] at hbd_f; cases hbd_f
          omega
        have hj0_lt6 : j = 0 → rwRec.h0 < 6 := fun hj0 => by rw [hj0] at hj_lt; exact hj_lt
        have hj_ltZ : (R1 j).length < cfg.N + D := by
          by_cases hj2 : 2 ≤ j.val
          · have hszN : cfg.size j.val = cfg.N := by
              rcases fin5_cases' j with hj0 | hj1 | hj2' | hj3 | hj4 <;> rw [‹j = _›] at hj2 ⊢ <;> simp [Cfg.size] at hj2 ⊢
            rw [hszN] at hj_lt
            cases hst : cfg.stretch
            · have hD0 := gW.hDfix hst; rw [(gW.col234_fix hst j hj2).1] at hj_lt; omega
            · have := hK8 j hst hj2
              by_cases h1 : (R1 j).length < cfg.K j.val
              · omega
              · by_cases h2 : (R1 j).length ≤ cfg.K j.val + D
                · omega
                · rw [(gW.col234_hi hst j hj2 (by omega)).1] at hj_lt; omega
          · rcases fin5_cases' j with hj0 | hj1 | hj2' | hj3 | hj4
            · rw [hj0] at hj_lt ⊢; have := gW.col0_h; change rwRec.h0 < 6 at hj_lt; omega
            · rw [hj1] at hj_lt ⊢; have := gW.col1_h; have := gW.col1_ge; have hlow1 : cfg.low 1 = cfg.N - 3 := rfl
              change rwRec.h1 < 3 at hj_lt; omega
            · rw [hj2'] at hj2; simp at hj2
            · rw [hj3] at hj2; simp at hj2
            · rw [hj4] at hj2; simp at hj2
        have hj_legal : Legal H R1 j := by show (R1 j).length < H; omega
        set fresh := Nat.beq j.val 3 && Nat.beq (Nat.land (Nat.shiftRight r.q 3) 1) 1
        have hfresh_proof : fresh = true →
            ∃ r3 : Nat, r3 % 2 = 1 ∧ 9 ≤ r3 ∧ r3 ≤ 7 + D ∧ stone (R2 3) r3 = some .black := by
          intro hfr; simp only [fresh, Bool.and_eq_true] at hfr
          have hj3 : j = 3 := Fin.ext (Nat.eq_of_beq_eq_true hfr.1)
          have hq3 : r.q.testBit (3 : Fin 5).val = true := (testBit_iff_shr_and_one r.q 3).mpr (Nat.eq_of_beq_eq_true hfr.2)
          have hst : cfg.stretch = true := by
            cases h' : cfg.stretch
            · have := (g.col234_fix h' 3 (by decide)).2.1; rw [hq3] at this; cases this
            · rfl
          have hc_ne3 : c ≠ 3 := by intro h; rw [← h] at hj3; exact hj_ne_c hj3
          have hlen3_in : cfg.K (3 : Fin 5).val ≤ (R 3).length ∧ (R 3).length ≤ cfg.K (3 : Fin 5).val + D := by
            by_cases h1 : (R 3).length < cfg.K (3 : Fin 5).val
            · have := (g.col234_lo hst 3 (by decide) h1).2.1; rw [hq3] at this; cases this
            · by_cases h2 : (R 3).length ≤ cfg.K (3 : Fin 5).val + D
              · exact ⟨by omega, h2⟩
              · have := (g.col234_hi hst 3 (by decide) (by omega)).2; rw [hq3] at this; cases this
          have hq3' := (g.col234_gap hst 3 (by decide) hlen3_in.1 hlen3_in.2).2
          rw [hq3] at hq3'
          have hodd3 : ((R 3).length - cfg.K (3 : Fin 5).val) % 2 = 1 := of_decide_eq_true hq3'.symm
          have hK3 : cfg.K (3 : Fin 5).val = 8 := by unfold Cfg.K; simp [hst]
          refine ⟨(R 3).length, by omega, by omega, by omega, ?_⟩
          dsimp only [R2, R1]; rw [hj3, play_eq, stone_append, play_ne _ _ _ _ (Ne.symm hc_ne3), if_neg (by omega), if_pos rfl]
        have hbW : Rec.bMask cfg rwRec = b := rfl
        have hoW : Rec.occMask cfg rwRec = occ := rfl
        have hwW : Nat.xor (Rec.occMask cfg rwRec) (Rec.bMask cfg rwRec) = w := rfl
        by_cases hgapJ : (Nat.ble 2 j.val && Nat.beq (rwRec.ht j.val) (cfg.K j.val)) = true
        · rw [if_pos hgapJ] at hcc
          simp only [Bool.and_eq_true] at hgapJ
          have hj2 : 2 ≤ j.val := Nat.le_of_ble_eq_true hgapJ.1
          have hjK : rwRec.ht j.val = cfg.K j.val := Nat.eq_of_beq_eq_true hgapJ.2
          have hst : cfg.stretch = true := by
            cases h' : cfg.stretch
            · have hKN : cfg.K j.val = cfg.N + 1 := by
                rcases fin5_cases' j with hj0 | hj1 | hj2' | hj3 | hj4 <;> rw [‹j = _›] at hj2 ⊢ <;> unfold Cfg.K <;> simp [h'] at hj2 ⊢
              have hsN : cfg.size j.val = cfg.N := by
                rcases fin5_cases' j with hj0 | hj1 | hj2' | hj3 | hj4 <;> rw [‹j = _›] at hj2 ⊢ <;> simp [Cfg.size] at hj2 ⊢
              omega
            · rfl
          have hR1j_in : cfg.K j.val ≤ (R1 j).length ∧ (R1 j).length ≤ cfg.K j.val + D := by
            by_cases h1 : (R1 j).length < cfg.K j.val
            · rw [(gW.col234_lo hst j hj2 h1).1] at hjK; omega
            · by_cases h2 : (R1 j).length ≤ cfg.K j.val + D
              · exact ⟨by omega, h2⟩
              · have := hK8 j hst hj2; rw [(gW.col234_hi hst j hj2 (by omega)).1] at hjK; omega
          by_cases hInGap : (R1 j).length < cfg.K j.val + D
          · set uGap : Rec := { rwRec with q := Nat.xor rwRec.q (Nat.shiftLeft 1 j.val),
                                           d := if !(Nat.beq j.val 3) then Nat.lor rwRec.d (Nat.shiftLeft 1 j.val) else rwRec.d }
            have g2 : BoardGeom cfg D H R2 uGap :=
              boardGeom_play_gap_black gW j hj_legal hst hj2 hjK hR1j_in.1 hInGap
            have hok : checkOutcome cfg bank uGap (Rec.bMask cfg uGap) (Rec.occMask cfg uGap)
                (Nat.xor (Rec.occMask cfg uGap) (Rec.bMask cfg uGap)) fresh outA false = true := by
              have hbU : Rec.bMask cfg uGap = b := hbW
              have hoU : Rec.occMask cfg uGap = occ := hoW
              have hwU : Nat.xor (Rec.occMask cfg uGap) (Rec.bMask cfg uGap) = w := hwW
              rw [hwU, hbU, hoU]; split at hcc
              · exact hcc
              · exact (Bool.and_eq_true .. |>.mp hcc).1
            exact ⟨j, hcap_finish hj_legal uGap outA fresh g2 hj0_lt6 hfresh_proof hok⟩
          · have hR1j_eq : (R1 j).length = cfg.K j.val + D := by omega
            have hrqj_f : r.q.testBit j.val = false := by
              have hqW := (gW.col234_gap hst j hj2 hR1j_in.1 hR1j_in.2).2
              rw [hR1j_eq] at hqW; change r.q.testBit j.val = _ at hqW
              rw [hqW]; exact decide_eq_false (by omega)
            have hrq0 : Nat.beq (Nat.land (Nat.shiftRight r.q j.val) 1) 1 = false := by
              cases h' : Nat.beq (Nat.land (Nat.shiftRight r.q j.val) 1) 1; rfl
              have := (testBit_iff_shr_and_one r.q j.val).mpr (Nat.eq_of_beq_eq_true h'); rw [hrqj_f] at this; cases this
            rw [hrq0] at hcc; simp only [Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at hcc
            set uVis := rwRec.push j.val true
            have g2 : BoardGeom cfg D H R2 uVis := by
              have h := boardGeom_play_vis gW j .black hj_legal hj_ltZ hj_lt (fun _ _ => Or.inr (by omega)) (fun _ _ hp _ => by cases hp)
              simpa using h
            have hbV : Rec.bMask cfg uVis = Nat.lor b (Nat.shiftLeft 1 (Nat.add (cfg.colOff j.val) (rwRec.ht j.val))) :=
              testBit_bMask_push_black cfg rwRec j
            have hoV : Rec.occMask cfg uVis = Nat.lor occ (Nat.shiftLeft 1 (Nat.add (cfg.colOff j.val) (rwRec.ht j.val))) :=
              testBit_occMask_push cfg rwRec j true
            have hwV : Nat.xor (Rec.occMask cfg uVis) (Rec.bMask cfg uVis) = w := xor_push_black_eq gW j hj_lt
            have hok := hcc.2; rw [← hbV, ← hoV, ← hwV] at hok
            exact ⟨j, hcap_finish hj_legal uVis outB fresh g2 hj0_lt6 hfresh_proof hok⟩
        · rw [if_neg hgapJ] at hcc
          set uVis := rwRec.push j.val true
          have hnot_gapJ : cfg.stretch = true → 2 ≤ j.val → (R1 j).length < cfg.K j.val ∨ cfg.K j.val + D ≤ (R1 j).length := by
            intro hst hj2; by_contra h; push Not at h
            have hKeq := (gW.col234_gap hst j hj2 h.1 (by omega)).1
            exact hgapJ (by rw [Nat.ble_eq.mpr hj2, nat_beq_true_of_eq hKeq]; rfl)
          have g2 : BoardGeom cfg D H R2 uVis := by
            have h := boardGeom_play_vis gW j .black hj_legal hj_ltZ hj_lt hnot_gapJ (fun _ _ hp _ => by cases hp)
            simpa using h
          have hbV : Rec.bMask cfg uVis = Nat.lor b (Nat.shiftLeft 1 (Nat.add (cfg.colOff j.val) (rwRec.ht j.val))) :=
            testBit_bMask_push_black cfg rwRec j
          have hoV : Rec.occMask cfg uVis = Nat.lor occ (Nat.shiftLeft 1 (Nat.add (cfg.colOff j.val) (rwRec.ht j.val))) :=
            testBit_occMask_push cfg rwRec j true
          have hwV : Nat.xor (Rec.occMask cfg uVis) (Rec.bMask cfg uVis) = w := xor_push_black_eq gW j hj_lt
          rw [← hbV, ← hoV, ← hwV] at hcc
          exact ⟨j, hcap_finish hj_legal uVis outA fresh g2 hj0_lt6 hfresh_proof hcc⟩
  -- **CASE 4: Gap White move (`cfg.stretch = true ∧ 2 ≤ c ∧ K c ≤ (R c).length < K c + D`)**
  by_cases hgapW : cfg.stretch = true ∧ 2 ≤ c.val ∧ cfg.K c.val ≤ (R c).length ∧ (R c).length < cfg.K c.val + D
  · obtain ⟨hst, hc2, hgeK, hltKD⟩ := hgapW
    have hK8 : cfg.K c.val ≤ 8 := by
      rcases fin5_cases' c with rfl | rfl | rfl | rfl | rfl <;> unfold Cfg.K <;> simp [hst] at hc2 ⊢
    set rW : Rec := { r with q := Nat.xor r.q (Nat.shiftLeft 1 c.val) }
    have gW : BoardGeom cfg D H (play R c .white) rW :=
      { hspec := g.hspec, hDe := g.hDe, hDfix := g.hDfix, hHe := g.hHe, hZH := g.hZH
        valid := play_valid g.valid hc
        col0_h := by rw [play_ne _ _ _ _ (by intro h; subst h; simp at hc2)]; exact g.col0_h
        col0_vis := fun y hy => by rw [play_ne _ _ _ _ (by intro h; subst h; simp at hc2)]; exact g.col0_vis y hy
        col0_5_black := fun h => by rw [play_ne _ _ _ _ (by intro h; subst h; simp at hc2)] at h ⊢; exact g.col0_5_black h
        col0_hi := fun y h1 h2 => by rw [play_ne _ _ _ _ (by intro h; subst h; simp at hc2)] at h2 ⊢; exact g.col0_hi y h1 h2
        col1_ge := by rw [play_ne _ _ _ _ (by intro h; subst h; simp at hc2)]; exact g.col1_ge
        col1_wall := fun y hy => by rw [play_ne _ _ _ _ (by intro h; subst h; simp at hc2)]; exact g.col1_wall y hy
        col1_h := by rw [play_ne _ _ _ _ (by intro h; subst h; simp at hc2)]; exact g.col1_h
        col1_vis := fun y hy => by rw [play_ne _ _ _ _ (by intro h; subst h; simp at hc2)]; exact g.col1_vis y hy
        col234_fix := fun h => by rw [hst] at h; cases h
        col234_lo := fun _ d hd hlo => by
          by_cases hdc : d = c
          · subst hdc; rw [play_len_self] at hlo; omega
          · rw [play_ne _ _ _ _ hdc] at hlo ⊢
            obtain ⟨a, b', c'⟩ := g.col234_lo hst d hd hlo
            refine ⟨a, ?_, c'⟩
            change (r.q ^^^ (1 <<< c.val)).testBit d.val = false
            rw [Nat.testBit_xor, testBit_one_shl_op, decide_eq_false (by intro h; exact hdc (Fin.ext h.symm)), b']; rfl
        col234_gap := fun _ d hd h1 h2 => by
          by_cases hdc : d = c
          · subst hdc; rw [play_len_self] at h1 h2 ⊢
            obtain ⟨hh0, hq0⟩ := g.col234_gap hst d hd hgeK (by omega)
            refine ⟨hh0, ?_⟩
            change (r.q ^^^ (1 <<< d.val)).testBit d.val = _
            rw [Nat.testBit_xor, testBit_one_shl_op, decide_eq_true rfl, hq0]
            by_cases hp : ((R d).length - cfg.K d.val) % 2 = 1
            · rw [decide_eq_true hp, decide_eq_false (by omega)]; rfl
            · rw [decide_eq_false hp, decide_eq_true (by omega)]; rfl
          · simp only [play_ne _ _ _ _ hdc] at h1 h2 ⊢
            obtain ⟨hh0, hq0⟩ := g.col234_gap hst d hd h1 h2
            refine ⟨hh0, ?_⟩
            change (r.q ^^^ (1 <<< c.val)).testBit d.val = _
            rw [Nat.testBit_xor, testBit_one_shl_op, decide_eq_false (by intro h; exact hdc (Fin.ext h.symm)), hq0]; simp
        col234_hi := fun _ d hd hgt => by
          by_cases hdc : d = c
          · subst hdc; rw [play_len_self] at hgt; omega
          · rw [play_ne _ _ _ _ hdc] at hgt ⊢
            obtain ⟨hh0, hq0⟩ := g.col234_hi hst d hd hgt
            refine ⟨hh0, ?_⟩
            change (r.q ^^^ (1 <<< c.val)).testBit d.val = false
            rw [Nat.testBit_xor, testBit_one_shl_op, decide_eq_false (by intro h; exact hdc (Fin.ext h.symm)), hq0]; rfl
        col234_vis_lo := fun _ d hd y hy => by
          by_cases hdc : d = c
          · subst hdc; rw [play_eq, stone_append, if_pos (by omega)]; exact g.col234_vis_lo hst d hd y hy
          · rw [play_ne _ _ _ _ hdc]; exact g.col234_vis_lo hst d hd y hy
        col234_vis_hi := fun _ d hd y h1 h2 => by
          by_cases hdc : d = c
          · subst hdc; change y < r.ht d.val at h2; rw [(g.col234_gap hst d hd hgeK (by omega)).1] at h2; omega
          · rw [play_ne _ _ _ _ hdc]; exact g.col234_vis_hi hst d hd y h1 h2
        gap_no_exc := fun _ d hd y h1 h2 hw => by
          by_cases hdc : d = c
          · subst hdc; rw [play_eq, stone_append] at hw ⊢
            by_cases hlt' : y < (R d).length
            · rw [if_pos hlt'] at hw; rw [if_pos (by omega)]; exact g.gap_no_exc hst d hd y h1 h2 hw
            · rw [if_neg hlt'] at hw
              by_cases hyeq : y = (R d).length
              · have hK7 : 7 ≤ cfg.K d.val := by
                  rcases fin5_cases' d with rfl | rfl | rfl | rfl | rfl <;> unfold Cfg.K <;> simp [hst] at hd ⊢
                rw [if_pos (by omega), hyeq]; exact inv.gap_top hst d hd hgeK (by omega)
              · rw [if_neg hyeq] at hw; cases hw
          · rw [play_ne _ _ _ _ hdc] at hw ⊢; exact g.gap_no_exc hst d hd y h1 h2 hw
        d_inv := fun _ d hd24 hd0 y h1 h2 hyev hylt => by
          change r.d.testBit d.val = false at hd0
          by_cases hdc : d = c
          · subst hdc; rw [play_len_self] at hylt; rw [play_eq, stone_append]
            by_cases hlt' : y < (R d).length
            · rw [if_pos hlt']; exact g.d_inv hst d hd24 hd0 y h1 h2 hyev hlt'
            · exfalso
              have hyeq : y = (R d).length := by omega
              have hKd7 : cfg.K d.val = 7 := by
                rcases fin5_cases' d with rfl | rfl | rfl | rfl | rfl <;> unfold Cfg.K <;> simp [hst] at hd24 ⊢
              have hq_f : r.q.testBit d.val = false := by
                rcases hd24 with hd2 | hd4
                · have h2 : d = 2 := Fin.ext hd2; subst h2; change r.q.testBit 2 = false
                  cases hq : r.q.testBit 2; rfl; have := hqd24.1 hq; change r.d.testBit 2 = false at hd0; rw [this] at hd0; cases hd0
                · have h4 : d = 4 := Fin.ext hd4; subst h4; change r.q.testBit 4 = false
                  cases hq : r.q.testBit 4; rfl; have := hqd24.2 hq; change r.d.testBit 4 = false at hd0; rw [this] at hd0; cases hd0
              have hgap := (g.col234_gap hst d (by omega) hgeK (by omega)).2
              rw [hq_f] at hgap; simp at hgap; omega
          · rw [play_ne _ _ _ _ hdc] at hylt ⊢; exact g.d_inv hst d hd24 hd0 y h1 h2 hyev hylt
        tags_0 := g.tags_0
        tags_hi := fun d hd1 => by
          rw [play_len, g.tags_hi d hd1]
          by_cases hdc : d = c
          · subst hdc; simp only [ite_true]; rw [decide_eq_false (by omega), decide_eq_false (by omega)]
          · simp [hdc]
        b_lt := g.b_lt
        q_mask := fun i hi => by
          change (r.q ^^^ (1 <<< c.val)).testBit i = true at hi
          rw [Nat.testBit_xor, testBit_one_shl_op] at hi
          by_cases hci : c.val = i
          · have := c.isLt; omega
          · simp [hci] at hi; exact g.q_mask i hi
        d_mask := g.d_mask, tags_mask := g.tags_mask }
    have hnw1 : ¬ HasFour H (play R c .white) .white := gW.bad_sound hE1 hnb1 hbad0
    have he : Legal H (play R c .white) c := by show (play R c .white c).length < H; rw [play_len_self]; omega
    refine ⟨hnw1, Or.inr ⟨c, he, ?_⟩⟩
    by_cases hbw : HasFour H (play (play R c .white) c .black) .black
    · exact Or.inl hbw
    have hE2 : DiscE (cfg.N + D) (play (play R c .white) c .black) := discE_play_black hE1 c
    have hT2 : ∀ d : Fin 5, TCol (cfg.N + D) H (play (play R c .white) c .black) d := fun d => by
      by_cases hd : d = c
      · subst hd; exact tcol_play_self_black _ _ _ d
      · exact (tcol_play_ne .black hd).mpr ((tcol_play_ne .white hd).mpr (inv.dT d))
    by_cases hloop : (R c).length + 2 ≤ cfg.K c.val + D
    · -- Gap self-loop!
      right; left
      refine ⟨r,
        { geom :=
            { hspec := g.hspec, hDe := g.hDe, hDfix := g.hDfix, hHe := g.hHe, hZH := g.hZH
              valid := play_valid gW.valid he
              col0_h := by rw [play_ne _ _ _ _ (by intro h; subst h; simp at hc2)]; exact gW.col0_h
              col0_vis := fun y hy => by rw [play_ne _ _ _ _ (by intro h; subst h; simp at hc2)]; exact gW.col0_vis y hy
              col0_5_black := fun h => by rw [play_ne _ _ _ _ (by intro h; subst h; simp at hc2)] at h ⊢; exact gW.col0_5_black h
              col0_hi := fun y h1 h2 => by rw [play_ne _ _ _ _ (by intro h; subst h; simp at hc2)] at h2 ⊢; exact gW.col0_hi y h1 h2
              col1_ge := by rw [play_ne _ _ _ _ (by intro h; subst h; simp at hc2)]; exact gW.col1_ge
              col1_wall := fun y hy => by rw [play_ne _ _ _ _ (by intro h; subst h; simp at hc2)]; exact gW.col1_wall y hy
              col1_h := by rw [play_ne _ _ _ _ (by intro h; subst h; simp at hc2)]; exact gW.col1_h
              col1_vis := fun y hy => by rw [play_ne _ _ _ _ (by intro h; subst h; simp at hc2)]; exact gW.col1_vis y hy
              col234_fix := fun h => by rw [hst] at h; cases h
              col234_lo := fun _ d hd hlo => by
                by_cases hdc : d = c
                · subst hdc; rw [play_len_self, play_len_self] at hlo; omega
                · rw [play_ne _ _ _ _ hdc, play_ne _ _ _ _ hdc] at hlo ⊢; exact g.col234_lo hst d hd hlo
              col234_gap := fun _ d hd h1 h2 => by
                by_cases hdc : d = c
                · subst hdc; rw [play_len_self, play_len_self] at h1 h2 ⊢
                  obtain ⟨hh0, hq0⟩ := g.col234_gap hst d hd hgeK (by omega)
                  exact ⟨hh0, by rw [hq0, show ((R d).length + 1 + 1 - cfg.K d.val) % 2 = ((R d).length - cfg.K d.val) % 2 by omega]⟩
                · simp only [play_ne _ _ _ _ hdc] at h1 h2 ⊢; exact g.col234_gap hst d hd h1 h2
              col234_hi := fun _ d hd hgt => by
                by_cases hdc : d = c
                · subst hdc; rw [play_len_self, play_len_self] at hgt; omega
                · rw [play_ne _ _ _ _ hdc, play_ne _ _ _ _ hdc] at hgt ⊢; exact g.col234_hi hst d hd hgt
              col234_vis_lo := fun _ d hd y hy => by
                by_cases hdc : d = c
                · subst hdc; rw [play_eq, stone_append, if_pos (by rw [play_len_self]; omega)]; exact gW.col234_vis_lo hst d hd y hy
                · rw [play_ne _ _ _ _ hdc]; exact gW.col234_vis_lo hst d hd y hy
              col234_vis_hi := fun _ d hd y h1 h2 => by
                by_cases hdc : d = c
                · subst hdc; rw [(g.col234_gap hst d hd hgeK (by omega)).1] at h2; omega
                · rw [play_ne _ _ _ _ hdc]; exact gW.col234_vis_hi hst d hd y h1 h2
              gap_no_exc := fun _ d hd y h1 h2 hw => by
                by_cases hdc : d = c
                · subst hdc; rw [play_eq, stone_append] at hw ⊢
                  by_cases hlt' : y < (play R d .white d).length
                  · rw [if_pos hlt'] at hw; rw [if_pos (by omega)]; exact gW.gap_no_exc hst d hd y h1 h2 hw
                  · rw [if_neg hlt'] at hw; by_cases hyeq : y = (play R d .white d).length
                    · rw [if_pos hyeq] at hw; cases hw
                    · rw [if_neg hyeq] at hw; cases hw
                · rw [play_ne _ _ _ _ hdc] at hw ⊢; exact gW.gap_no_exc hst d hd y h1 h2 hw
              d_inv := fun _ d hd24 hd0 y h1 h2 hyev hylt => by
                by_cases hdc : d = c
                · subst hdc; rw [play_len_self] at hylt; rw [play_eq, stone_append]
                  by_cases hlt' : y < (play R d .white d).length
                  · rw [if_pos hlt']; exact gW.d_inv hst d hd24 hd0 y h1 h2 hyev hlt'
                  · rw [if_neg hlt', if_pos (by omega)]
                · rw [play_ne _ _ _ _ hdc] at hylt ⊢; exact gW.d_inv hst d hd24 hd0 y h1 h2 hyev hylt
              tags_0 := g.tags_0
              tags_hi := fun d hd1 => by
                rw [play_len, play_len, g.tags_hi d hd1]
                by_cases hdc : d = c
                · subst hdc; simp only [ite_true]; rw [decide_eq_false (by omega), decide_eq_false (by omega)]
                · simp [hdc]
              b_lt := g.b_lt, q_mask := g.q_mask, d_mask := g.d_mask, tags_mask := g.tags_mask }
          tm := toMove_play_black (toMove_play_white inv.tm c) c
          nw := fun h => hnw1 (hasFour_play_other (by decide) h), nb := hbw
          dE := hE2, dT := hT2
          col0_ev := by rw [play_ne _ _ _ _ (by intro h; subst h; simp at hc2), play_ne _ _ _ _ (by intro h; subst h; simp at hc2)]; exact inv.col0_ev
          col0_alt := fun y hy => by
            rw [play_ne _ _ _ _ (by intro h; subst h; simp at hc2), play_ne _ _ _ _ (by intro h; subst h; simp at hc2)] at hy ⊢
            exact inv.col0_alt y hy
          gap_top := fun _ d hd h1 h2 => by
            by_cases hdc : d = c
            · subst hdc; rw [play_eq, stone_append, List.length_append, List.length_singleton, if_neg (by omega), if_pos (by omega)]
            · rw [play_ne _ _ _ _ hdc, play_ne _ _ _ _ hdc] at h1 h2 ⊢; exact inv.gap_top hst d hd h1 h2
          inBank := inv.inBank }⟩
    · -- Last gap cell (`(R c).length + 1 = K c + D`, `r.q.testBit c = true`)!
      have hlast : (R c).length + 1 = cfg.K c.val + D := by omega
      obtain ⟨hhtK, hq_t⟩ := g.col234_gap hst c hc2 hgeK (by omega)
      have hqc : r.q.testBit c.val = true := by rw [hq_t]; exact decide_eq_true (by omega)
      have hht_lt : r.ht c.val < cfg.size c.val := by
        have hsN : cfg.size c.val = cfg.N := by rcases fin5_cases' c with rfl | rfl | rfl | rfl | rfl <;> simp [Cfg.size] at hc2 ⊢
        omega
      have g2 : BoardGeom cfg D H (play (play R c .white) c .black) (rW.push c.val true) := by
        have h := boardGeom_play_vis gW c .black he (by rw [play_len_self]; omega) hht_lt
          (fun _ _ => Or.inr (by rw [play_len_self]; omega)) (fun _ _ hp _ => by cases hp)
        simpa using h
      have hu_eq : rW.push c.val true = { r.push c.val true with q := Nat.xor r.q (Nat.shiftLeft 1 c.val) } := by
        rcases fin5_cases' c with rfl | rfl | rfl | rfl | rfl <;> rfl
      rw [hu_eq] at g2
      set u := { r.push c.val true with q := Nat.xor r.q (Nat.shiftLeft 1 c.val) }
      obtain ⟨h39, hcc⟩ := hcol_ok
      unfold checkCol at hcc; simp only [force_eq, forceRec_eq, forceBool_eq] at hcc
      have hne_sz : Nat.beq (r.ht c.val) (cfg.size c.val) = false := by
        cases h' : Nat.beq (r.ht c.val) (cfg.size c.val); rfl; have := Nat.eq_of_beq_eq_true h'; omega
      have hq1 : Nat.beq (Nat.land (Nat.shiftRight r.q c.val) 1) 1 = true :=
        nat_beq_true_of_eq ((testBit_iff_shr_and_one r.q c.val).mp hqc)
      rw [hne_sz, hq1] at hcc; simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte] at hcc
      set outA := Nat.land (Nat.shiftRight h39 18) 262143
      have hb'_eq : Rec.bMask cfg u = Nat.lor b (Nat.shiftLeft 1 (Nat.add (cfg.colOff c.val) (r.ht c.val))) :=
        testBit_bMask_push_black cfg r c
      have hocc'_eq : Rec.occMask cfg u = Nat.lor occ (Nat.shiftLeft 1 (Nat.add (cfg.colOff c.val) (r.ht c.val))) :=
        testBit_occMask_push cfg r c true
      have hw'_eq : Nat.xor (Rec.occMask cfg u) (Rec.bMask cfg u) = w := xor_push_black_eq g c hht_lt
      rw [← hb'_eq, ← hocc'_eq, ← hw'_eq] at hcc
      have h0ev2 : (play (play R c .white) c .black 0).length % 2 = 0 := by
        rw [play_ne _ _ _ _ (by intro h; subst h; simp at hc2), play_ne _ _ _ _ (by intro h; subst h; simp at hc2)]; exact inv.col0_ev
      have h0alt2 : ∀ y < (play (play R c .white) c .black 0).length,
          stone (play (play R c .white) c .black 0) y = some (if y % 2 = 0 then .white else .black) := by
        intro y hy
        rw [play_ne _ _ _ _ (by intro h; subst h; simp at hc2), play_ne _ _ _ _ (by intro h; subst h; simp at hc2)] at hy ⊢
        exact inv.col0_alt y hy
      have hgap2 : cfg.stretch = true → ∀ d : Fin 5, 2 ≤ d.val →
          cfg.K d.val ≤ (play (play R c .white) c .black d).length →
          (play (play R c .white) c .black d).length ≤ cfg.K d.val + D →
          stone (play (play R c .white) c .black d) ((play (play R c .white) c .black d).length - 1) = some .black := by
        intro _ d hd h1 h2
        by_cases hdc : d = c
        · subst hdc; rw [play_len_self, play_len_self] at h2; omega
        · rw [play_ne _ _ _ _ hdc, play_ne _ _ _ _ hdc] at h1 h2 ⊢; exact inv.gap_top hst d hd h1 h2
      by_cases hout : outA < 128
      · have hex := g2.checkOutcome_exit_sound hE2 hT2 (toMove_play_black (toMove_play_white inv.tm c) c)
          (fun h => hnw1 (hasFour_play_other (by decide) h))
          (fun h6 => ⟨h0ev2, Or.inr (by have := h0alt2 5 (by omega); simpa using this)⟩)
          hgap2 (fun h => by cases h) hout hcc
        rcases hex with hb | ⟨_, hs⟩
        · exact Or.inl hb
        · exact Or.inr (Or.inr hs)
      · unfold checkOutcome at hcc
        rw [Nat.ble_eq.mpr (by omega : 128 ≤ outA)] at hcc
        simp only [↓reduceIte, Bool.false_eq_true, force_eq] at hcc
        split at hcc
        · right; left
          exact ⟨u,
            { geom := g2, tm := toMove_play_black (toMove_play_white inv.tm c) c
              nw := fun h => hnw1 (hasFour_play_other (by decide) h), nb := hbw
              dE := hE2, dT := hT2, col0_ev := h0ev2, col0_alt := h0alt2
              gap_top := hgap2, inBank := memAt_sound hcc }⟩
        · cases hcc
  -- **CASE 5: Visible White move (`(R c).length < cfg.N + D`, `r.ht c < cfg.size c`, `tags_c = 0`, `q_c = 0`)!**
  have hltZ_c : (R c).length < cfg.N + D := by
    by_contra hge
    have hc1 : 1 ≤ c.val := by
      by_contra h0; have hc0 : c = 0 := Fin.ext (by omega); subst hc0; exact hcase1 ⟨rfl, by omega⟩
    by_cases hp : (R c).length % 2 = 0
    · exact hcase2 ⟨hc1, by omega, hp⟩
    · exact hcase3 ⟨hc1, by omega, by omega⟩
  have htag_f : r.tags.testBit c.val = false := by
    by_cases hc0 : c = 0
    · subst hc0; exact g.tags_0
    · rw [g.tags_hi c (by have := c.isLt; omega)]; exact decide_eq_false (by omega)
  have hvis_cond : r.ht c.val < cfg.size c.val ∧ r.q.testBit c.val = false ∧
      (cfg.stretch = true → 2 ≤ c.val → (R c).length < cfg.K c.val ∨ cfg.K c.val + D ≤ (R c).length) := by
    by_cases hc2 : 2 ≤ c.val
    · have hszN : cfg.size c.val = cfg.N := by
        rcases fin5_cases' c with rfl | rfl | rfl | rfl | rfl <;> simp [Cfg.size] at hc2 ⊢
      cases hst : cfg.stretch
      · have hD0 := g.hDfix hst; subst hD0
        obtain ⟨hh, hq, _, _⟩ := g.col234_fix hst c hc2
        exact ⟨by rw [hh, hszN]; omega, hq, fun h => by cases h⟩
      · have hK8 : cfg.K c.val ≤ 8 := by
          rcases fin5_cases' c with rfl | rfl | rfl | rfl | rfl <;> unfold Cfg.K <;> simp [hst] at hc2 ⊢
        have hng : (R c).length < cfg.K c.val ∨ cfg.K c.val + D ≤ (R c).length := by
          by_contra h; push Not at h; exact hgapW ⟨hst, hc2, h.1, h.2⟩
        refine ⟨?_, ?_, fun _ _ => hng⟩
        · rw [hszN]; rcases hng with hlo | hhi
          · rw [(g.col234_lo hst c hc2 hlo).1]; omega
          · by_cases heq : (R c).length = cfg.K c.val + D
            · rw [(g.col234_gap hst c hc2 (by omega) (by omega)).1]; omega
            · rw [(g.col234_hi hst c hc2 (by omega)).1]; omega
        · rcases hng with hlo | hhi
          · exact (g.col234_lo hst c hc2 hlo).2.1
          · by_cases heq : (R c).length = cfg.K c.val + D
            · rw [(g.col234_gap hst c hc2 (by omega) (by omega)).2, heq]; exact decide_eq_false (by omega)
            · exact (g.col234_hi hst c hc2 (by omega)).2
    · rcases fin5_cases' c with rfl | rfl | rfl | rfl | rfl
      · have hlt6 : (R 0).length < 6 := by by_contra h; exact hcase1 ⟨rfl, by omega⟩
        have hqf : r.q.testBit 0 = false := by cases h' : r.q.testBit 0; rfl; have := g.q_mask 0 h'; omega
        exact ⟨by change r.h0 < 6; rw [g.col0_h]; omega, hqf, fun _ h => by simp at h⟩
      · have hqf : r.q.testBit 1 = false := by cases h' : r.q.testBit 1; rfl; have := g.q_mask 1 h'; omega
        have hlow1 : cfg.low 1 = cfg.N - 3 := rfl; have hge1 := g.col1_ge
        exact ⟨by change r.h1 < 3; rw [g.col1_h]; omega, hqf, fun _ h => by simp at h⟩
      · simp at hc2
      · simp at hc2
      · simp at hc2
  obtain ⟨hht_lt, hq_f, hnot_gap⟩ := hvis_cond
  obtain ⟨h39, hcc⟩ := hcol_ok
  unfold checkCol at hcc; simp only [force_eq, forceRec_eq, forceBool_eq] at hcc
  have hne_sz : Nat.beq (r.ht c.val) (cfg.size c.val) = false := by
    cases h' : Nat.beq (r.ht c.val) (cfg.size c.val); rfl; have := Nat.eq_of_beq_eq_true h'; omega
  have hcap0 : Nat.beq (Nat.land (Nat.shiftRight r.tags c.val) 1) 1 = false := by
    cases h' : Nat.beq (Nat.land (Nat.shiftRight r.tags c.val) 1) 1; rfl
    have := (testBit_iff_shr_and_one r.tags c.val).mpr (Nat.eq_of_beq_eq_true h'); rw [htag_f] at this; cases this
  have hq0 : Nat.beq (Nat.land (Nat.shiftRight r.q c.val) 1) 1 = false := by
    cases h' : Nat.beq (Nat.land (Nat.shiftRight r.q c.val) 1) 1; rfl
    have := (testBit_iff_shr_and_one r.q c.val).mpr (Nat.eq_of_beq_eq_true h'); rw [hq_f] at this; cases this
  rw [hne_sz, hcap0, hq0] at hcc; simp only [Bool.not_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte] at hcc
  have htop3 : colTop3W (r.bm c.val) (r.ht c.val) = false := by
    cases h' : colTop3W (r.bm c.val) (r.ht c.val); rfl; rw [h'] at hcc; simp at hcc
  rw [htop3] at hcc; simp only [Bool.false_eq_true, ↓reduceIte] at hcc
  set bitI := Nat.shiftLeft 1 (Nat.add (cfg.colOff c.val) (r.ht c.val))
  set occW := Nat.lor occ bitI
  set wW := Nat.lor w bitI
  set exW := Nat.lor ex (Nat.land (Nat.land bitI (Nat.lor cfg.floorMask (Nat.shiftLeft w 1))) cfg.nonFirstMask)
  have hwAt : listAnyW0 wW (cfg.wAt0 c.val (r.ht c.val)) = false ∧
      listAnyW1 wW exW (cfg.wAt1 c.val (r.ht c.val)) = false := by
    cases h' : (listAnyW0 wW (cfg.wAt0 c.val (r.ht c.val)) || listAnyW1 wW exW (cfg.wAt1 c.val (r.ht c.val)))
    · exact Bool.or_eq_false_iff.mp h'
    · rw [h'] at hcc; simp at hcc
  rw [hwAt.1, hwAt.2] at hcc; simp only [Bool.or_self, Bool.false_eq_true, ↓reduceIte] at hcc
  set R1 := play R c .white
  set rwRec := r.push c.val false
  have gW : BoardGeom cfg D H R1 rwRec := by
    have h := boardGeom_play_vis g c .white hc hltZ_c hht_lt hnot_gap
      (fun hst hc2 _ heq => inv.gap_top hst c hc2 (by omega) (by omega))
    simpa using h
  have hbadW := g.incremental_bad_sound c hht_lt hbad0 htop3 hwAt.1 hwAt.2
  have hnw1 : ¬ HasFour H R1 .white := gW.bad_sound hE1 hnb1 hbadW
  refine ⟨hnw1, ?_⟩
  by_cases hfull : BoardFull H R1
  · exact Or.inl hfull
  right
  set jNat := Nat.land (Nat.shiftRight h39 36) 7
  set outA := Nat.land (Nat.shiftRight h39 18) 262143
  set outB := Nat.land h39 262143
  have hj_lt5 : jNat < 5 := by
    by_contra h; rw [Nat.ble_eq.mpr (by omega : 5 ≤ jNat)] at hcc; simp at hcc
  have hj_5f : Nat.ble 5 jNat = false := by
    cases h' : Nat.ble 5 jNat; rfl; have := Nat.le_of_ble_eq_true h'; omega
  rw [hj_5f] at hcc; simp only [Bool.false_eq_true, ↓reduceIte] at hcc
  let j : Fin 5 := ⟨jNat, hj_lt5⟩
  set R2 := play R1 j .black
  set bOnly := !(Nat.beq j.val c.val) &&
    (Nat.blt cfg.N (Nat.add (Nat.add (cfg.low c.val) (r.ht c.val)) 5) ||
     (Nat.ble 2 c.val && Nat.beq (Nat.add (r.ht c.val) 1) (cfg.K c.val)))
  set fresh := Nat.beq j.val 3 && Nat.beq (Nat.land (Nat.shiftRight r.q 3) 1) 1
  -- Key length bound: `(R c).length ≤ cfg.low c + r.ht c + D`
  have hRc_le : (R c).length ≤ cfg.low c.val + r.ht c.val + D := by
    by_cases hc2 : 2 ≤ c.val
    · have hlow0 : cfg.low c.val = 0 := by
        rcases fin5_cases' c with rfl | rfl | rfl | rfl | rfl <;> simp [Cfg.low] at hc2 ⊢
      have hszN : cfg.size c.val = cfg.N := by
        rcases fin5_cases' c with rfl | rfl | rfl | rfl | rfl <;> simp [Cfg.size] at hc2 ⊢
      rw [hlow0]; rw [hszN] at hht_lt
      cases hst : cfg.stretch
      · have hD0 := g.hDfix hst; rw [(g.col234_fix hst c hc2).1] at hht_lt ⊢; omega
      · rcases hnot_gap hst hc2 with hlo | hhi
        · rw [(g.col234_lo hst c hc2 hlo).1]; omega
        · by_cases heq : (R c).length = cfg.K c.val + D
          · rw [(g.col234_gap hst c hc2 (by omega) (by omega)).1]; omega
          · rw [(g.col234_hi hst c hc2 (by omega)).1] at hht_lt ⊢; omega
    · rcases fin5_cases' c with rfl | rfl | rfl | rfl | rfl
      · have := g.col0_h; change r.h0 < 6 at hht_lt; change (R 0).length ≤ 0 + r.h0 + D; omega
      · have := g.col1_h; have := g.col1_ge; have hlow1 : cfg.low 1 = cfg.N - 3 := rfl
        change r.h1 < 3 at hht_lt; change (R 1).length ≤ cfg.low 1 + r.h1 + D; omega
      · simp at hc2
      · simp at hc2
      · simp at hc2
  -- Helper: finish any valid `(u, out)` check on `R2`!
  have hfinish : ∀ (hj_legal : Legal H R1 j) (u : Rec) (out : Nat) (fr : Bool),
      BoardGeom cfg D H R2 u →
      (j = 0 → rwRec.h0 < 6) →
      (fr = true → ∃ r3 : Nat, r3 % 2 = 1 ∧ 9 ≤ r3 ∧ r3 ≤ 7 + D ∧ stone (R2 3) r3 = some .black) →
      checkOutcome cfg bank u (Rec.bMask cfg u) (Rec.occMask cfg u)
        (Nat.xor (Rec.occMask cfg u) (Rec.bMask cfg u)) fr out bOnly = true →
      Legal H R1 j ∧ (HasFour H R2 .black ∨ ZInvP cfg D H bank R2 ∨ Safe H R2) := by
    intro hj_legal u out fr g2 hj0_lt6 hfr hok
    refine ⟨hj_legal, ?_⟩
    by_cases hbw : HasFour H R2 .black
    · exact Or.inl hbw
    have hE2 : DiscE (cfg.N + D) R2 := discE_play_black hE1 j
    have hT2_of_nbOnly : bOnly = false → ∀ d : Fin 5, TCol (cfg.N + D) H R2 d := by
      intro hbOf d
      by_cases hdj : d = j
      · subst d; exact tcol_play_self_black _ _ _ j
      · refine (tcol_play_ne .black hdj).mpr ?_
        by_cases hdc : d = c
        · subst hdc
          have hne_jc : Nat.beq j.val d.val = false := by
            cases h' : Nat.beq j.val d.val; rfl; exact absurd (Fin.ext (Nat.eq_of_beq_eq_true h')).symm hdj
          have hleN : cfg.low d.val + r.ht d.val + 5 ≤ cfg.N := by
            by_contra hgt
            have hbOt : bOnly = true := by
              dsimp [bOnly]; rw [hne_jc, Nat.blt_eq.mpr (by omega)]; rfl
            rw [hbOt] at hbOf; cases hbOf
          intro _ _; dsimp only [R1]; rw [play_len_self]; omega
        · exact (tcol_play_ne .white hdc).mpr (inv.dT d)
    have hgap2_of_nbOnly : bOnly = false →
        cfg.stretch = true → ∀ d : Fin 5, 2 ≤ d.val →
          cfg.K d.val ≤ (R2 d).length → (R2 d).length ≤ cfg.K d.val + D →
          stone (R2 d) ((R2 d).length - 1) = some .black := by
      intro hbOf hst d hd h1 h2
      dsimp only [R2, R1] at h1 h2 ⊢
      by_cases hdj : d = j
      · subst d; rw [play_eq, stone_append, List.length_append, List.length_singleton, if_neg (by omega), if_pos (by omega)]
      · rw [play_ne _ _ _ _ hdj] at h1 h2 ⊢
        by_cases hdc : d = c
        · subst hdc; rw [play_len_self] at h1 h2
          rcases hnot_gap hst hd with hlo | hhi
          · exfalso
            have heqK : (R d).length + 1 = cfg.K d.val := by omega
            have hht_eq := (g.col234_lo hst d hd hlo).1
            have hne_jc : Nat.beq j.val d.val = false := by
              cases h' : Nat.beq j.val d.val; rfl; exact absurd (Fin.ext (Nat.eq_of_beq_eq_true h')).symm hdj
            have hbOt : bOnly = true := by
              dsimp [bOnly]; rw [hne_jc, Nat.ble_eq.mpr hd, nat_beq_true_of_eq (by change r.ht d.val + 1 = cfg.K d.val; omega)]; simp
            rw [hbOt] at hbOf; cases hbOf
          · omega
        · rw [play_ne _ _ _ _ hdc] at h1 h2 ⊢; exact inv.gap_top hst d hd h1 h2
    have h0e_of_ev : (R2 0).length % 2 = 0 →
        (∀ y < (R2 0).length, stone (R2 0) y = some (if y % 2 = 0 then .white else .black)) := by
      intro h2ev y hy
      dsimp only [R2, R1] at h2ev hy ⊢
      by_cases hc0' : c = 0
      · subst hc0'
        by_cases hj0' : j = 0
        · rw [hj0'] at hy ⊢; rw [play_len_self, play_len_self] at hy
          rw [play_eq, play_eq, stone_append, stone_append]
          have hl1 : (R 0 ++ [Player.white]).length = (R 0).length + 1 := by simp
          have h0ev := inv.col0_ev
          by_cases h1 : y < (R 0).length
          · rw [if_pos (by omega), if_pos h1]; exact inv.col0_alt y h1
          · by_cases h2 : y = (R 0).length
            · rw [if_pos (by omega), if_neg h1, if_pos h2, if_pos (by omega)]
            · rw [if_neg (by omega), if_pos (by omega), if_neg (by omega)]
        · rw [play_ne _ _ _ _ (Ne.symm hj0'), play_len_self] at h2ev; have := inv.col0_ev; omega
      · by_cases hj0' : j = 0
        · rw [hj0'] at h2ev; rw [play_len_self, play_ne _ _ _ _ (Ne.symm hc0')] at h2ev; have := inv.col0_ev; omega
        · rw [play_ne _ _ _ _ (Ne.symm hj0'), play_ne _ _ _ _ (Ne.symm hc0')] at hy ⊢; exact inv.col0_alt y hy
    have h0e_gen : 6 ≤ (R2 0).length → (R2 0).length % 2 = 0 ∧ (6 < (R2 0).length ∨ stone (R2 0) 5 = some .black) := by
      intro h6
      dsimp only [R2, R1] at h6 ⊢
      have h0ev := inv.col0_ev
      by_cases hc0' : c = 0
      · subst hc0'
        have hr0 : (R 0).length < 6 := by have := g.col0_h; change r.h0 < 6 at hht_lt; omega
        by_cases hj0' : j = 0
        · rw [hj0'] at h6 ⊢; rw [play_len_self, play_len_self] at h6 ⊢
          have hlen4 : (R 0).length = 4 := by omega
          refine ⟨by omega, Or.inr ?_⟩
          rw [play_eq, stone_append, play_len_self, hlen4]; simp
        · rw [play_ne _ _ _ _ (Ne.symm hj0'), play_len_self] at h6; omega
      · by_cases hj0' : j = 0
        · have hj_lt6 := hj0_lt6 hj0'
          have hgw0 := gW.col0_h; dsimp only [R1] at hgw0; rw [play_ne _ _ _ _ (Ne.symm hc0')] at hgw0
          rw [hj0', play_len_self, play_ne _ _ _ _ (Ne.symm hc0')] at h6; omega
        · rw [play_ne _ _ _ _ (Ne.symm hj0'), play_ne _ _ _ _ (Ne.symm hc0')] at h6 ⊢; exact inv.h0e h6
    by_cases hout : out < 128
    · by_cases hbO : bOnly = true
      · have hok' := hok; unfold checkOutcome at hok'
        have hnot128 : Nat.ble 128 out = false := by cases h' : Nat.ble 128 out; rfl; have := Nat.le_of_ble_eq_true h'; omega
        rw [hnot128] at hok'; simp only [Bool.false_eq_true, ↓reduceIte] at hok'
        by_cases hB : (Nat.blt 0 out && Nat.ble out cfg.nB) = true
        · rw [if_pos hB] at hok'; simp only [Bool.and_eq_true, force_eq] at hok' hB
          exact Or.inl (g2.stop_B_sound (Nat.blt_eq.mp hB.1) (Nat.le_of_ble_eq_true hB.2) (Nat.eq_of_beq_eq_true hok'))
        · rw [if_neg hB, hbO] at hok'; simp at hok'
      · have hbOf : bOnly = false := by cases h' : bOnly <;> simp_all
        have hex := g2.checkOutcome_exit_sound hE2 (hT2_of_nbOnly hbOf)
          (toMove_play_black (toMove_play_white inv.tm c) j)
          (fun h => hnw1 (hasFour_play_other (by decide) h)) h0e_gen (hgap2_of_nbOnly hbOf) hfr hout hok
        rcases hex with hb | ⟨_, hs⟩
        · exact Or.inl hb
        · exact Or.inr (Or.inr hs)
    · unfold checkOutcome at hok
      rw [Nat.ble_eq.mpr (by omega : 128 ≤ out)] at hok; simp only [↓reduceIte, force_eq] at hok
      have hbOf : bOnly = false := by cases h' : bOnly; rfl; rw [h'] at hok; simp at hok
      rw [hbOf] at hok; simp only [Bool.false_eq_true, ↓reduceIte] at hok
      split at hok
      · next hu0 =>
        simp only [Bool.and_eq_true] at hu0
        have hu0_ev : u.h0 % 2 = 0 := by
          have := Nat.eq_of_beq_eq_true hu0.1; change u.h0 &&& 1 = 0 at this; rw [Nat.and_one_is_mod] at this; exact this
        have hR2_0_ev : (R2 0).length % 2 = 0 := by
          by_cases h6 : 6 ≤ (R2 0).length
          · exact (h0e_gen h6).1
          · have := g2.col0_h; omega
        right; left
        exact ⟨u,
          { geom := g2, tm := toMove_play_black (toMove_play_white inv.tm c) j
            nw := fun h => hnw1 (hasFour_play_other (by decide) h), nb := hbw
            dE := hE2, dT := hT2_of_nbOnly hbOf
            col0_ev := hR2_0_ev, col0_alt := h0e_of_ev hR2_0_ev
            gap_top := hgap2_of_nbOnly hbOf, inBank := memAt_sound hok }⟩
      · cases hok
  -- Helpful mask equalities for `rwRec`!
  have hoccW_eq : Rec.occMask cfg rwRec = occW := testBit_occMask_push cfg r c false
  have hbW_eq : Rec.bMask cfg rwRec = b := by rcases fin5_cases' c with rfl | rfl | rfl | rfl | rfl <;> rfl
  have hwW_eq : Nat.xor (Rec.occMask cfg rwRec) (Rec.bMask cfg rwRec) = wW := xor_push_white_eq g c hht_lt
  -- Now split on `rwRec.ht j = cfg.size j` (boundary!) vs `< cfg.size j` (gap/visible)!
  by_cases hbd : Nat.beq (rwRec.ht j.val) (cfg.size j.val) = true
  · rw [hbd] at hcc; simp only [↓reduceIte] at hcc
    have hht_eq : rwRec.ht j.val = cfg.size j.val := Nat.eq_of_beq_eq_true hbd
    set jOdd := Nat.beq (Nat.land (Nat.shiftRight rwRec.tags j.val) 1) 1
    have hnot_bad : (!jOdd && (Nat.beq j.val 0 || !(Nat.beq j.val c.val))) = false := by
      cases h' : (!jOdd && (Nat.beq j.val 0 || !(Nat.beq j.val c.val))); rfl; rw [h'] at hcc; simp at hcc
    rw [hnot_bad] at hcc; simp only [Bool.false_eq_true, ↓reduceIte] at hcc
    -- Prove `1 ≤ j.val ∧ cfg.N + D ≤ (R1 j).length ∧ (R1 j).length < H`!
    have hj_hi : 1 ≤ j.val ∧ cfg.N + D ≤ (R1 j).length ∧ (R1 j).length < H := by
      cases hjO : jOdd
      · rw [hjO] at hnot_bad; simp only [Bool.not_false, Bool.true_and, Bool.or_eq_false_iff, Bool.not_eq_false'] at hnot_bad
        have hjne0 : j.val ≠ 0 := fun h => by rw [nat_beq_true_of_eq h] at hnot_bad; simp at hnot_bad
        have hjc : j = c := Fin.ext (Nat.eq_of_beq_eq_true hnot_bad.2)
        have h1 : 1 ≤ j.val := by omega
        -- Since `j = c` and `rwRec.ht c = cfg.size c` while `(R c).length < Z`, `(R1 c).length = Z`!
        have hR1_eqZ : (R1 j).length = cfg.N + D := by
          rw [hjc]; dsimp only [R1]; rw [play_len_self]
          rw [hjc] at hht_eq
          have hhpush := push_ht_eq r c false c; rw [if_pos rfl] at hhpush; rw [hhpush] at hht_eq
          by_cases hc2 : 2 ≤ c.val
          · have hszN : cfg.size c.val = cfg.N := by
              rcases fin5_cases' c with rfl | rfl | rfl | rfl | rfl <;> simp [Cfg.size] at hc2 ⊢
            rw [hszN] at hht_eq
            cases hst : cfg.stretch
            · have hD0 := g.hDfix hst; rw [(g.col234_fix hst c hc2).1] at hht_eq; omega
            · have hK8c : cfg.K c.val ≤ 8 := by
                rcases fin5_cases' c with rfl | rfl | rfl | rfl | rfl <;> unfold Cfg.K <;> simp [hst] at hc2 ⊢
              rcases hnot_gap hst hc2 with hlo | hhi
              · rw [(g.col234_lo hst c hc2 hlo).1] at hht_eq; omega
              · by_cases heq : (R c).length = cfg.K c.val + D
                · rw [(g.col234_gap hst c hc2 (by omega) (by omega)).1] at hht_eq; omega
                · rw [(g.col234_hi hst c hc2 (by omega)).1] at hht_eq; omega
          · rcases fin5_cases' c with rfl | rfl | rfl | rfl | rfl
            · have := congrArg Fin.val hjc; omega
            · have := g.col1_h; have := g.col1_ge; have hlow1 : cfg.low 1 = cfg.N - 3 := rfl
              change r.h1 + 1 = 3 at hht_eq; omega
            · simp at hc2
            · simp at hc2
            · simp at hc2
        exact ⟨h1, by omega, by omega⟩
      · have hjOdd_t : rwRec.tags.testBit j.val = true := (testBit_iff_shr_and_one rwRec.tags j.val).mpr (Nat.eq_of_beq_eq_true hjO)
        have h1 : 1 ≤ j.val := by have := gW.tags_mask j.val hjOdd_t; omega
        have hhi := gW.tags_hi j h1; rw [hjOdd_t] at hhi
        have ⟨hgt, hodd⟩ := of_decide_eq_true hhi.symm
        have hv := gW.valid j
        exact ⟨h1, by omega, by omega⟩
    set u : Rec := { rwRec with tags := Nat.xor rwRec.tags (Nat.shiftLeft 1 j.val) }
    have g2 : BoardGeom cfg D H R2 u := boardGeom_play_high gW j .black hj_hi.2.2 hj_hi.1 hj_hi.2.1
    have hbU : Rec.bMask cfg u = b := hbW_eq
    have hoU : Rec.occMask cfg u = occW := hoccW_eq
    have hwU : Nat.xor (Rec.occMask cfg u) (Rec.bMask cfg u) = wW := hwW_eq
    rw [← hbU, ← hoU, ← hwU] at hcc
    exact ⟨j, hfinish hj_hi.2.2 u outA false g2 (fun h => by rw [h] at hj_hi; simp at hj_hi) (fun h => by cases h) hcc⟩
  · -- Non-boundary (`rwRec.ht j < cfg.size j`): `(R1 j).length < Z < H`!
    have hbd_f : Nat.beq (rwRec.ht j.val) (cfg.size j.val) = false := by cases h' : Nat.beq (rwRec.ht j.val) (cfg.size j.val) <;> simp_all
    rw [hbd_f] at hcc; simp only [Bool.false_eq_true, ↓reduceIte] at hcc
    have hj_lt : rwRec.ht j.val < cfg.size j.val := by
      have hle := gW.ht_le_size j; have hne : rwRec.ht j.val ≠ cfg.size j.val := fun h => by rw [nat_beq_true_of_eq h] at hbd_f; cases hbd_f
      omega
    have hK8 : ∀ d : Fin 5, cfg.stretch = true → 2 ≤ d.val → cfg.K d.val ≤ 8 := by
      intro d hst hd; rcases fin5_cases' d with rfl | rfl | rfl | rfl | rfl <;> unfold Cfg.K <;> simp [hst] at hd ⊢
    have hj_ltZ : (R1 j).length < cfg.N + D := by
      by_cases hj2 : 2 ≤ j.val
      · have hszN : cfg.size j.val = cfg.N := by
          rcases fin5_cases' j with hj0 | hj1 | hj2' | hj3 | hj4 <;> rw [‹j = _›] at hj2 ⊢ <;> simp [Cfg.size] at hj2 ⊢
        rw [hszN] at hj_lt
        cases hst : cfg.stretch
        · have hD0 := gW.hDfix hst; rw [(gW.col234_fix hst j hj2).1] at hj_lt; omega
        · have := hK8 j hst hj2
          by_cases h1 : (R1 j).length < cfg.K j.val
          · omega
          · by_cases h2 : (R1 j).length ≤ cfg.K j.val + D
            · omega
            · rw [(gW.col234_hi hst j hj2 (by omega)).1] at hj_lt; omega
      · rcases fin5_cases' j with hj0 | hj1 | hj2' | hj3 | hj4
        · rw [hj0] at hj_lt ⊢; have := gW.col0_h; change rwRec.h0 < 6 at hj_lt; omega
        · rw [hj1] at hj_lt ⊢; have := gW.col1_h; have := gW.col1_ge; have hlow1 : cfg.low 1 = cfg.N - 3 := rfl
          change rwRec.h1 < 3 at hj_lt; omega
        · rw [hj2'] at hj2; simp at hj2
        · rw [hj3] at hj2; simp at hj2
        · rw [hj4] at hj2; simp at hj2
    have hj_legal : Legal H R1 j := by show (R1 j).length < H; omega
    have hj0_lt6 : j = 0 → rwRec.h0 < 6 := fun hj0 => by rw [hj0] at hj_lt; exact hj_lt
    have hfresh_proof : fresh = true →
        ∃ r3 : Nat, r3 % 2 = 1 ∧ 9 ≤ r3 ∧ r3 ≤ 7 + D ∧ stone (R2 3) r3 = some .black := by
      intro hfr; simp only [fresh, Bool.and_eq_true] at hfr
      have hj3 : j = 3 := Fin.ext (Nat.eq_of_beq_eq_true hfr.1)
      have hq3 : r.q.testBit (3 : Fin 5).val = true := (testBit_iff_shr_and_one r.q 3).mpr (Nat.eq_of_beq_eq_true hfr.2)
      have hst : cfg.stretch = true := by
        cases h' : cfg.stretch
        · have := (g.col234_fix h' 3 (by decide)).2.1; rw [hq3] at this; cases this
        · rfl
      have hc_ne3 : c ≠ 3 := by intro h; subst h; rw [hq3] at hq_f; cases hq_f
      have hlen3_in : cfg.K (3 : Fin 5).val ≤ (R 3).length ∧ (R 3).length ≤ cfg.K (3 : Fin 5).val + D := by
        by_cases h1 : (R 3).length < cfg.K (3 : Fin 5).val
        · have := (g.col234_lo hst 3 (by decide) h1).2.1; rw [hq3] at this; cases this
        · by_cases h2 : (R 3).length ≤ cfg.K (3 : Fin 5).val + D
          · exact ⟨by omega, h2⟩
          · have := (g.col234_hi hst 3 (by decide) (by omega)).2; rw [hq3] at this; cases this
      have hq3' := (g.col234_gap hst 3 (by decide) hlen3_in.1 hlen3_in.2).2
      rw [hq3] at hq3'
      have hodd3 : ((R 3).length - cfg.K (3 : Fin 5).val) % 2 = 1 := of_decide_eq_true hq3'.symm
      have hK3 : cfg.K (3 : Fin 5).val = 8 := by unfold Cfg.K; simp [hst]
      refine ⟨(R 3).length, by omega, by omega, by omega, ?_⟩
      dsimp only [R2, R1]; rw [hj3, play_eq, stone_append, play_ne _ _ _ _ (Ne.symm hc_ne3), if_neg (by omega), if_pos rfl]
    by_cases hgapJ : (Nat.ble 2 j.val && Nat.beq (rwRec.ht j.val) (cfg.K j.val)) = true
    · rw [if_pos hgapJ] at hcc
      simp only [Bool.and_eq_true] at hgapJ
      have hj2 : 2 ≤ j.val := Nat.le_of_ble_eq_true hgapJ.1
      have hjK : rwRec.ht j.val = cfg.K j.val := Nat.eq_of_beq_eq_true hgapJ.2
      have hst : cfg.stretch = true := by
        cases h' : cfg.stretch
        · have hKN : cfg.K j.val = cfg.N + 1 := by
            rcases fin5_cases' j with hj0 | hj1 | hj2' | hj3 | hj4 <;> rw [‹j = _›] at hj2 ⊢ <;> unfold Cfg.K <;> simp [h'] at hj2 ⊢
          have hsN : cfg.size j.val = cfg.N := by
            rcases fin5_cases' j with hj0 | hj1 | hj2' | hj3 | hj4 <;> rw [‹j = _›] at hj2 ⊢ <;> simp [Cfg.size] at hj2 ⊢
          omega
        · rfl
      have hR1j_in : cfg.K j.val ≤ (R1 j).length ∧ (R1 j).length ≤ cfg.K j.val + D := by
        by_cases h1 : (R1 j).length < cfg.K j.val
        · rw [(gW.col234_lo hst j hj2 h1).1] at hjK; omega
        · by_cases h2 : (R1 j).length ≤ cfg.K j.val + D
          · exact ⟨by omega, h2⟩
          · have := hK8 j hst hj2; rw [(gW.col234_hi hst j hj2 (by omega)).1] at hjK; omega
      by_cases hInGap : (R1 j).length < cfg.K j.val + D
      · set uGap : Rec := { rwRec with q := Nat.xor rwRec.q (Nat.shiftLeft 1 j.val),
                                       d := if !(Nat.beq j.val 3) then Nat.lor rwRec.d (Nat.shiftLeft 1 j.val) else rwRec.d }
        have g2 : BoardGeom cfg D H R2 uGap :=
          boardGeom_play_gap_black gW j hj_legal hst hj2 hjK hR1j_in.1 hInGap
        have hok : checkOutcome cfg bank uGap (Rec.bMask cfg uGap) (Rec.occMask cfg uGap)
            (Nat.xor (Rec.occMask cfg uGap) (Rec.bMask cfg uGap)) fresh outA bOnly = true := by
          have hbU : Rec.bMask cfg uGap = b := hbW_eq
          have hoU : Rec.occMask cfg uGap = occW := hoccW_eq
          have hwU : Nat.xor (Rec.occMask cfg uGap) (Rec.bMask cfg uGap) = wW := hwW_eq
          rw [hwU, hbU, hoU]; split at hcc
          · exact hcc
          · exact (Bool.and_eq_true .. |>.mp hcc).1
        exact ⟨j, hfinish hj_legal uGap outA fresh g2 hj0_lt6 hfresh_proof hok⟩
      · have hR1j_eq : (R1 j).length = cfg.K j.val + D := by omega
        have hrqj_f : r.q.testBit j.val = false := by
          have hqW := (gW.col234_gap hst j hj2 hR1j_in.1 hR1j_in.2).2
          rw [hR1j_eq] at hqW
          have hqeq : rwRec.q = r.q := by rcases fin5_cases' c with rfl | rfl | rfl | rfl | rfl <;> rfl
          rw [hqeq] at hqW; rw [hqW]; exact decide_eq_false (by omega)
        have hrq0 : Nat.beq (Nat.land (Nat.shiftRight r.q j.val) 1) 1 = false := by
          cases h' : Nat.beq (Nat.land (Nat.shiftRight r.q j.val) 1) 1; rfl
          have := (testBit_iff_shr_and_one r.q j.val).mpr (Nat.eq_of_beq_eq_true h'); rw [hrqj_f] at this; cases this
        rw [hrq0] at hcc; simp only [Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at hcc
        set uVis := rwRec.push j.val true
        have g2 : BoardGeom cfg D H R2 uVis := by
          have h := boardGeom_play_vis gW j .black hj_legal hj_ltZ hj_lt (fun _ _ => Or.inr (by omega)) (fun _ _ hp _ => by cases hp)
          simpa using h
        have hbV : Rec.bMask cfg uVis = Nat.lor b (Nat.shiftLeft 1 (Nat.add (cfg.colOff j.val) (rwRec.ht j.val))) := by
          rw [← hbW_eq]; exact testBit_bMask_push_black cfg rwRec j
        have hoV : Rec.occMask cfg uVis = Nat.lor occW (Nat.shiftLeft 1 (Nat.add (cfg.colOff j.val) (rwRec.ht j.val))) := by
          rw [← hoccW_eq]; exact testBit_occMask_push cfg rwRec j true
        have hwV : Nat.xor (Rec.occMask cfg uVis) (Rec.bMask cfg uVis) = wW := by
          rw [← hwW_eq]; exact xor_push_black_eq gW j hj_lt
        have hok := hcc.2; rw [← hbV, ← hoV, ← hwV] at hok
        exact ⟨j, hfinish hj_legal uVis outB fresh g2 hj0_lt6 hfresh_proof hok⟩
    · rw [if_neg hgapJ] at hcc
      set uVis := rwRec.push j.val true
      have hnot_gapJ : cfg.stretch = true → 2 ≤ j.val → (R1 j).length < cfg.K j.val ∨ cfg.K j.val + D ≤ (R1 j).length := by
        intro hst hj2; by_contra h; push Not at h
        have hKeq := (gW.col234_gap hst j hj2 h.1 (by omega)).1
        exact hgapJ (by rw [Nat.ble_eq.mpr hj2, nat_beq_true_of_eq hKeq]; rfl)
      have g2 : BoardGeom cfg D H R2 uVis := by
        have h := boardGeom_play_vis gW j .black hj_legal hj_ltZ hj_lt hnot_gapJ (fun _ _ hp _ => by cases hp)
        simpa using h
      have hbV : Rec.bMask cfg uVis = Nat.lor b (Nat.shiftLeft 1 (Nat.add (cfg.colOff j.val) (rwRec.ht j.val))) := by
        rw [← hbW_eq]; exact testBit_bMask_push_black cfg rwRec j
      have hoV : Rec.occMask cfg uVis = Nat.lor occW (Nat.shiftLeft 1 (Nat.add (cfg.colOff j.val) (rwRec.ht j.val))) := by
        rw [← hoccW_eq]; exact testBit_occMask_push cfg rwRec j true
      have hwV : Nat.xor (Rec.occMask cfg uVis) (Rec.bMask cfg uVis) = wW := by
        rw [← hwW_eq]; exact xor_push_black_eq gW j hj_lt
      rw [← hbV, ← hoV, ← hwV] at hcc
      exact ⟨j, hfinish hj_legal uVis outA fresh g2 hj0_lt6 hfresh_proof hcc⟩

theorem zInv_safe {cfg : Cfg} {D H : Nat} {bank : KeyBank}
    (hbank : ∀ k, Contains bank k → RecOK cfg bank k)
    {R : Board 5} (inv : ZInvP cfg D H bank R) : Safe H R :=
  safe_of_inv2L (ZInvP cfg D H bank) (fun _ ⟨_, h⟩ => ⟨h.tm, h.nw⟩) (fun _ h c hc => zInv_step hbank h c hc) R inv

/-! ## Root `G b` satisfies `ZInvP` -/

def rootRec : Rec := ⟨0, 0, 0, 0, 5, 3, 0, 1, 0, 0, 0, 0, 0⟩

theorem rootRec_key : rootRec.key = 105553183375360 := by decide

theorem stone_wb_append_black (b y : Nat) (hy : y < 2 * b + 1) :
    stone (wb b ++ [Player.black]) y = some (if y + 1 < 2 * b + 1 ∧ y % 2 = 0 then .white else .black) := by
  induction b generalizing y with
  | zero =>
    have hy0 : y = 0 := by omega
    subst hy0; rfl
  | succ b ih =>
    match y with
    | 0 => simp [wb, stone]
    | 1 => simp [wb, stone]
    | y' + 2 =>
      have hstep : stone (wb (b + 1) ++ [Player.black]) (y' + 2) = stone (wb b ++ [Player.black]) y' := rfl
      rw [hstep, ih y' (by omega)]; congr 2; apply propext; omega

theorem noFour_G (b H : Nat) (p : Player) : ¬ HasFour H (G b) p := by
  intro hf
  obtain ⟨d, hd, x, y, hdir⟩ := exists_dir hf
  by_cases hd0 : d = 0
  · subst hd0
    have hcell : ∀ i : Fin 4, cellAtInt H (G b) x (y + (i.val : Int)) = some p := by
      intro i; have := hdir i; simpa [dxI, dyI] using this
    obtain ⟨c, hx0, hy0, _, _⟩ := cellAtInt_some (hcell 0)
    have hst : ∀ i : Fin 4, stone (G b c) (y.toNat + i.val) = some p := by
      intro i
      obtain ⟨ci, hxi, hyi0, _, hsti⟩ := cellAtInt_some (hcell i)
      have hceq : ci = c := Fin.ext (by omega); subst hceq
      rwa [show (y + (i.val : Int)).toNat = y.toNat + i.val by omega] at hsti
    have s0 := hst 0; have s1 := hst 1; have s2 := hst 2; have s3 := hst 3
    simp only [Fin.val_zero, Nat.add_zero, Fin.val_one, Fin.val_two] at s0 s1 s2 s3
    have v3 : (3 : Fin 4).val = 3 := rfl; rw [v3] at s3
    rcases fin5_cases' c with rfl | rfl | rfl | rfl | rfl
    · simp [G, ofCols, stone] at s0
    · change stone (wb b ++ [.black]) _ = some p at s0 s1 s2 s3
      have hlen : (wb b ++ [Player.black]).length = 2 * b + 1 := by simp [wb_length]
      have hlt3 : y.toNat + 3 < 2 * b + 1 := by have := stone_bound _ _ _ s3; omega
      rw [stone_wb_append_black b _ (by omega)] at s0 s1 s2
      by_cases hp : y.toNat % 2 = 0
      · rw [if_pos (by omega)] at s0; rw [if_neg (by omega)] at s1; rw [← s0] at s1; cases s1
      · rw [if_neg (by omega)] at s0; rw [if_pos (by omega)] at s1; rw [← s0] at s1; cases s1
    · change stone [.black, .white, .black] _ = some p at s3; have := stone_bound _ _ _ s3; simp at this
    · change stone [.white] _ = some p at s3; have := stone_bound _ _ _ s3; simp at this
    · simp [G, ofCols, stone] at s0
  · have hdx : dxI d = 1 := by simp [dxI, hd0]
    obtain ⟨c0, hx0, _, _, hs0⟩ := cellAtInt_some (hdir 0)
    obtain ⟨c3, hx3, _, _, hs3⟩ := cellAtInt_some (hdir 3)
    have h0 := c0.isLt; have h3 := c3.isLt
    simp only [Fin.val_zero, Nat.cast_zero, zero_mul, add_zero] at hx0
    rw [hdx] at hx3; have v3 : ((3 : Fin 4).val : Int) = 3 := rfl; rw [v3] at hx3
    by_cases hcx : c0.val = 0
    · have : c0 = 0 := Fin.ext hcx; subst this; simp [G, ofCols, stone] at hs0
    · have : c3 = 4 := Fin.ext (by omega); subst this; simp [G, ofCols, stone] at hs3

theorem root_zInv {cfg : Cfg} {D H b : Nat} {bank : KeyBank}
    (hspec : checkCfgSpec cfg = true)
    (hDe : D % 2 = 0) (hDfix : cfg.stretch = false → D = 0)
    (hHe : H % 2 = 0) (hZH : cfg.N + D + 2 ≤ H)
    (hwall : cfg.low 1 + D = 2 * b + 1)
    (hin : Contains bank rootRec.key) :
    ZInvP cfg D H bank (G b) := by
  have hf := cfgFacts_of_spec hspec
  have hN14 := hf.N_ge14
  have hlow1 : cfg.low 1 = cfg.N - 3 := rfl
  have hK7 : ∀ c : Fin 5, cfg.stretch = true → 2 ≤ c.val → 7 ≤ cfg.K c.val := by
    intro c hst hc; rcases fin5_cases' c with rfl | rfl | rfl | rfl | rfl <;> unfold Cfg.K <;> simp [hst] at hc ⊢
  have hl2 : (G b 2).length = 3 := rfl
  have hl3 : (G b 3).length = 1 := rfl
  have hl4 : (G b 4).length = 0 := rfl
  refine ⟨rootRec,
    { geom :=
        { hspec := hspec, hDe := hDe, hDfix := hDfix, hHe := hHe, hZH := hZH
          valid := fun c => by
            rcases fin5_cases' c with rfl | rfl | rfl | rfl | rfl
            · simp [G, ofCols]
            · simp [G, ofCols, wb_length]; omega
            · rw [hl2]; omega
            · rw [hl3]; omega
            · rw [hl4]; omega
          col0_h := by simp [G, ofCols, rootRec]
          col0_vis := fun y hy => by simp [rootRec] at hy
          col0_5_black := fun h => by simp [G, ofCols] at h
          col0_hi := fun y _ hy => by simp [G, ofCols] at hy
          col1_ge := by simp [G, ofCols, wb_length]; omega
          col1_wall := fun y hy => by
            change stone (wb b ++ [.black]) y = _
            rw [hwall] at hy ⊢; exact stone_wb_append_black b y hy
          col1_h := by simp [G, ofCols, wb_length, rootRec]; omega
          col1_vis := fun y hy => by simp [rootRec] at hy
          col234_fix := fun _ c hc => by
            rcases fin5_cases' c with rfl | rfl | rfl | rfl | rfl
            · simp at hc
            · simp at hc
            · refine ⟨by rw [hl2]; change 3 = min cfg.N 3; omega, rfl, rfl, fun y hy => ?_⟩
              change y < 3 at hy
              match y with | 0 | 1 | 2 => rfl | _ + 3 => omega
            · refine ⟨by rw [hl3]; change 1 = min cfg.N 1; omega, rfl, rfl, fun y hy => ?_⟩
              change y < 1 at hy
              match y with | 0 => rfl | _ + 1 => omega
            · refine ⟨by rw [hl4]; change 0 = min cfg.N 0; omega, rfl, rfl, fun y hy => ?_⟩
              change y < 0 at hy; omega
          col234_lo := fun _ c hc _ => by
            rcases fin5_cases' c with rfl | rfl | rfl | rfl | rfl <;>
              simp [G, ofCols, centre, rootRec, Rec.ht] at hc ⊢
          col234_gap := fun hst c hc h1 _ => by
            have := hK7 c hst hc
            rcases fin5_cases' c with rfl | rfl | rfl | rfl | rfl
            · simp at hc
            · simp at hc
            · rw [hl2] at h1; omega
            · rw [hl3] at h1; omega
            · rw [hl4] at h1; omega
          col234_hi := fun hst c hc h1 => by
            have := hK7 c hst hc
            rcases fin5_cases' c with rfl | rfl | rfl | rfl | rfl
            · simp at hc
            · simp at hc
            · rw [hl2] at h1; omega
            · rw [hl3] at h1; omega
            · rw [hl4] at h1; omega
          col234_vis_lo := fun _ c hc y hy => by
            rcases fin5_cases' c with rfl | rfl | rfl | rfl | rfl
            · simp at hc
            · simp at hc
            · have hy3 : y < 3 := by change y < min 3 _ at hy; omega
              match y with | 0 | 1 | 2 => rfl | _ + 3 => omega
            · have hy1 : y < 1 := by change y < min 1 _ at hy; omega
              match y with | 0 => rfl | _ + 1 => omega
            · have hy0 : y < 0 := by change y < min 0 _ at hy; omega
              omega
          col234_vis_hi := fun hst c hc y h1 h2 => by
            have := hK7 c hst hc
            rcases fin5_cases' c with rfl | rfl | rfl | rfl | rfl <;>
              simp [rootRec, Rec.ht] at hc h2 <;> omega
          gap_no_exc := fun hst c hc y h1 _ hw => by
            have := hK7 c hst hc; have hlt := stone_bound _ _ _ hw
            rcases fin5_cases' c with rfl | rfl | rfl | rfl | rfl
            · simp at hc
            · simp at hc
            · rw [hl2] at hlt; omega
            · rw [hl3] at hlt; omega
            · rw [hl4] at hlt; omega
          d_inv := fun hst c hd24 _ y h1 _ _ hlt => by
            have := hK7 c hst (by omega)
            rcases fin5_cases' c with rfl | rfl | rfl | rfl | rfl
            · simp at hd24
            · simp at hd24
            · rw [hl2] at hlt; omega
            · simp at hd24
            · rw [hl4] at hlt; omega
          tags_0 := rfl
          tags_hi := fun c hc1 => by
            rcases fin5_cases' c with rfl | rfl | rfl | rfl | rfl
            · simp at hc1
            · simp [G, ofCols, wb_length, rootRec]; omega
            · rw [hl2]; simp [rootRec]; omega
            · rw [hl3]; simp [rootRec]; omega
            · rw [hl4]; simp [rootRec]
          b_lt := fun i hi => by match i with | 0 | 1 | 2 | 3 | 4 => decide | _ + 5 => omega
          q_mask := fun i hi => by simp [rootRec] at hi
          d_mask := fun i hi => by simp [rootRec] at hi
          tags_mask := fun i hi => by simp [rootRec] at hi }
      tm := by unfold toMove; rw [if_neg (by simp [G, totalStones_ofCols, wb_length, centre]; omega)]
      nw := noFour_G b H .white
      nb := noFour_G b H .black
      dE := fun c row ⟨hw, hbelow⟩ => by
        have hlt := stone_bound _ _ _ hw
        rcases fin5_cases' c with rfl | rfl | rfl | rfl | rfl
        · simp [G, ofCols] at hlt
        · change stone (wb b ++ [.black]) row = some .white at hw
          have hlen : (wb b ++ [Player.black]).length = 2 * b + 1 := by simp [wb_length]
          have hlt' : row < (wb b ++ [Player.black]).length := hlt
          rw [stone_wb_append_black b row (by omega)] at hw
          by_cases hr0 : row = 0
          · omega
          · rcases hbelow with rfl | hbw
            · exact absurd rfl hr0
            · have hev : row + 1 < 2 * b + 1 ∧ row % 2 = 0 := by
                by_contra hne; rw [if_neg hne] at hw; cases hw
              change stone (wb b ++ [.black]) (row - 1) = some .white at hbw
              rw [stone_wb_append_black b (row - 1) (by omega), if_neg (by omega)] at hbw; cases hbw
        · rw [hl2] at hlt; omega
        · rw [hl3] at hlt; omega
        · rw [hl4] at hlt; omega
      dT := fun c _ htop => by
        rcases fin5_cases' c with rfl | rfl | rfl | rfl | rfl
        · simp [G, ofCols]; omega
        · rcases htop with h0 | htw
          · simp [G, ofCols, wb_length] at h0
          · change stone (wb b ++ [Player.black]) ((wb b ++ [Player.black]).length - 1) = some .white at htw
            have hlen : (wb b ++ [Player.black]).length = 2 * b + 1 := by simp [wb_length]
            rw [hlen, stone_wb_append_black b (2 * b + 1 - 1) (by omega), if_neg (by omega)] at htw; cases htw
        · rcases htop with h0 | htw
          · rw [hl2] at h0; omega
          · rw [hl2] at htw; change stone [.black, .white, .black] 2 = some .white at htw; cases htw
        · rw [hl3]; omega
        · rw [hl4]; omega
      col0_ev := by simp [G, ofCols]
      col0_alt := fun y hy => by simp [G, ofCols] at hy
      gap_top := fun hst c hc h1 _ => by
        have := hK7 c hst hc
        rcases fin5_cases' c with rfl | rfl | rfl | rfl | rfl
        · simp at hc
        · simp at hc
        · rw [hl2] at h1; omega
        · rw [hl3] at h1; omega
        · rw [hl4] at h1; omega
      inBank := hin }⟩

#print axioms zInv_safe
#print axioms root_zInv

end C4W5.Compact.SGZZero
