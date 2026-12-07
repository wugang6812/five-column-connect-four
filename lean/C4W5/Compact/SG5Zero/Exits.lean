import C4W5.Compact.SG5Zero.BoardBridge

/-!
# `SG5Zero` Exit & White-Safety Soundness (`Exits.lean`)

Proves:
- `potExc_to_ex` and `ntrOK_implies_noTopThree`
- `bad_sound` and `incremental_bad_sound`
- `line_danger_covered` (unified danger-coverage bridge for `C`, `L`, and `D`)
- `stop_B_sound`, `stop_C_sound`, `stop_L_sound`, `stop_D_sound`
- `checkOutcome_exit_sound` (combines all non-bank tags `< 128`)
-/

namespace C4W5.Compact.SG5Zero
open Connect4 (Player opponent)
open Connect4.NarrowBoards
open C4W5

set_option linter.deprecated false

namespace BoardGeom

variable {cfg : Cfg} {D : Nat} {R : Board 5} {r : Rec}

/-! ## `nextMask`, `PotExc`, and `ntrOK` -/

theorem testBit_nextMask_vis (g : BoardGeom cfg D R r) (c : Fin 5) (y : Nat)
    (hy0 : cfg.low c.val ≤ y) (hy1 : y < cfg.low c.val + cfg.size c.val)
    (hnext : y - cfg.low c.val = r.ht c.val) :
    (Rec.nextMask cfg r).testBit (17 * c.val + y) = true := by
  have hlt : r.ht c.val < cfg.size c.val := by omega
  unfold Rec.nextMask
  change ((if Nat.blt r.h0 8 then 1 <<< r.h0 else 0) |||
    ((if Nat.blt r.h1 cfg.M then 1 <<< (17 + (cfg.N - cfg.M) + r.h1) else 0) |||
    ((if Nat.blt r.h2 cfg.N then 1 <<< (34 + r.h2) else 0) |||
    ((if Nat.blt r.h3 cfg.N then 1 <<< (51 + r.h3) else 0) |||
     (if Nat.blt r.h4 cfg.N then 1 <<< (68 + r.h4) else 0))))).testBit (17 * c.val + y) = true
  simp only [Nat.testBit_or]
  rcases fin5_cases' c with rfl | rfl | rfl | rfl | rfl
  · have hb : Nat.blt r.h0 8 = true := Nat.blt_eq.mpr hlt
    have hy_eq : y = r.h0 := by change y - 0 = r.h0 at hnext; omega
    simp [hb, testBit_one_shl_op, hy_eq]
  · have hb : Nat.blt r.h1 cfg.M = true := Nat.blt_eq.mpr hlt
    have hlow : cfg.low 1 = cfg.N - cfg.M := rfl
    change cfg.low 1 ≤ y at hy0
    change y - cfg.low 1 = r.h1 at hnext
    have hy_eq : 17 + (cfg.N - cfg.M) + r.h1 = 17 + y := by rw [hlow] at hy0 hnext; omega
    simp [hb, testBit_one_shl_op, hy_eq]
  · have hb : Nat.blt r.h2 cfg.N = true := Nat.blt_eq.mpr hlt
    have hy_eq : y = r.h2 := by change y - 0 = r.h2 at hnext; omega
    simp [hb, testBit_one_shl_op, hy_eq]
  · have hb : Nat.blt r.h3 cfg.N = true := Nat.blt_eq.mpr hlt
    have hy_eq : y = r.h3 := by change y - 0 = r.h3 at hnext; omega
    simp [hb, testBit_one_shl_op, hy_eq]
  · have hb : Nat.blt r.h4 cfg.N = true := Nat.blt_eq.mpr hlt
    have hy_eq : y = r.h4 := by change y - 0 = r.h4 at hnext; omega
    simp [hb, testBit_one_shl_op, hy_eq]

/-- Every `PotExc` cell on `R` (given `gap_top_black` and col 0 even when `≥ 8`) maps to a visible
    cell whose bit is set in `exStop = ((w ||| nextMask) &&& (floorMask ||| (w <<< 1))) &&& nonFirstMask`. -/
theorem potExc_to_ex (g : BoardGeom cfg D R r)
    (h0e : 8 ≤ (R 0).length → (R 0).length % 2 = 0 ∧ (8 < (R 0).length ∨ stone (R 0) 7 = some .black))
    (hgapTop : cfg.stretch = true → ∀ c : Fin 5, 2 ≤ c.val →
      cfg.K c.val ≤ (R c).length → (R c).length ≤ cfg.K c.val + D →
      stone (R c) ((R c).length - 1) = some .black)
    {c : Fin 5} {row : Nat} (hpot : PotExc (cfg.N + D) R c row) :
    ∃ y, cfg.low c.val ≤ y ∧ y < cfg.low c.val + cfg.size c.val ∧
      realRow cfg D c.val y = row ∧
      (Nat.land (Nat.land (Nat.lor (Nat.xor (Rec.occMask cfg r) (Rec.bMask cfg r)) (Rec.nextMask cfg r))
        (Nat.lor cfg.floorMask (Nat.shiftLeft (Nat.xor (Rec.occMask cfg r) (Rec.bMask cfg r)) 1)))
        cfg.nonFirstMask).testBit (17 * c.val + y) = true ∧
      (row ≤ 7 ∨ 7 + D ≤ row) := by
  have hf := g.facts
  have hN12 := hf.N_ge12
  have hMN := hf.M_le_N
  have hlow1_11 := hf.low1_ge11
  obtain ⟨rfl, hlt, htop⟩ := hpot
  set wm := Nat.xor (Rec.occMask cfg r) (Rec.bMask cfg r)
  have h85 : ∀ y, y < cfg.low c.val + cfg.size c.val → 17 * c.val + y < 85 := by
    intro y hy1; have := vis_y_lt_17 hf c y hy1; have := c.isLt; omega
  have mk_pot : ∀ y, cfg.low c.val ≤ y → y < cfg.low c.val + cfg.size c.val →
      y - cfg.low c.val = r.ht c.val →
      realRow cfg D c.val y = (R c).length →
      (cfg.stretch = true → 2 ≤ c.val → y ≠ cfg.K c.val) →
      (c ≠ 1 → (R c).length = 0 → y = 0) →
      (0 < (R c).length → cfg.low c.val + 1 ≤ y ∧ realRow cfg D c.val (y - 1) = (R c).length - 1) →
      (Nat.land (Nat.land (Nat.lor wm (Rec.nextMask cfg r))
        (Nat.lor cfg.floorMask (Nat.shiftLeft wm 1))) cfg.nonFirstMask).testBit (17 * c.val + y) = true := by
    intro y hy0 hy1 hnxt hrr hnf hfl hprev
    change (((wm ||| Rec.nextMask cfg r) &&& (cfg.floorMask ||| (wm <<< 1))) &&& cfg.nonFirstMask).testBit
      (17 * c.val + y) = true
    rw [Nat.testBit_and, Nat.testBit_and, Nat.testBit_or, Nat.testBit_or, Nat.testBit_shiftLeft]
    rw [g.testBit_nextMask_vis c y hy0 hy1 hnxt, Bool.or_true, Bool.true_and]
    have hnf_y : cfg.nonFirstMask.testBit (17 * c.val + y) = true := by
      rw [hf.nonFirstEq, Nat.testBit_xor, hf.allEq, show (1 <<< 85) - 1 = lowBits 85 from rfl,
          testBit_lowBits, decide_eq_true (h85 y hy1)]
      cases hst : cfg.stretch
      · simp
      · simp only [ite_true, Nat.testBit_or, testBit_one_shl_op]
        have hy17 := vis_y_lt_17 hf c y hy1
        have hne1 : 41 ≠ 17 * c.val + y := by
          intro heq; have hc2 : c.val = 2 ∧ y = 7 := by omega
          exact hnf hst (by omega) (by rw [hc2.2, hc2.1]; unfold Cfg.K; simp [hst])
        have hne2 : 59 ≠ 17 * c.val + y := by
          intro heq; have hc3 : c.val = 3 ∧ y = 8 := by omega
          exact hnf hst (by omega) (by rw [hc3.2, hc3.1]; unfold Cfg.K; simp [hst])
        have hne3 : 75 ≠ 17 * c.val + y := by
          intro heq; have hc4 : c.val = 4 ∧ y = 7 := by omega
          exact hnf hst (by omega) (by rw [hc4.2, hc4.1]; unfold Cfg.K; simp [hst])
        simp [hne1, hne2, hne3]
    rw [hnf_y, Bool.and_true]
    rcases htop with h0 | htw
    · have hcne1 : c ≠ 1 := by
        intro hc1; subst hc1; have := g.col1_ge; omega
      have hy00 := hfl hcne1 h0
      subst hy00
      rw [hf.floorEq]
      simp only [Nat.testBit_or, testBit_one_shl_op, Nat.add_zero]
      rcases fin5_cases' c with rfl | rfl | rfl | rfl | rfl
      · simp
      · exact absurd rfl hcne1
      · simp
      · simp
      · simp
    · have hpos : 0 < (R c).length := by
        by_contra h0; have he : (R c).length = 0 := by omega
        have hn := stone_none (R c) ((R c).length - 1) (by omega)
        rw [hn] at htw; cases htw
      obtain ⟨hy_ge, hprev_rr⟩ := hprev hpos
      have hge1 : 1 ≤ 17 * c.val + y := by omega
      have hsub : 17 * c.val + y - 1 = 17 * c.val + (y - 1) := by omega
      rw [decide_eq_true hge1, Bool.true_and, hsub, g.testBit_wMask_vis c (y - 1) (by omega) (by omega),
          hprev_rr, htw]
      simp
  have handle234 : (2 ≤ c.val) →
      ∃ y, cfg.low c.val ≤ y ∧ y < cfg.low c.val + cfg.size c.val ∧
        realRow cfg D c.val y = (R c).length ∧
        (Nat.land (Nat.land (Nat.lor wm (Rec.nextMask cfg r))
          (Nat.lor cfg.floorMask (Nat.shiftLeft wm 1))) cfg.nonFirstMask).testBit (17 * c.val + y) = true ∧
        ((R c).length ≤ 7 ∨ 7 + D ≤ (R c).length) := fun hc => by
    have hl0 : cfg.low c.val = 0 := by
      rcases fin5_cases' c with rfl | rfl | rfl | rfl | rfl <;> first | omega | rfl
    have hsN : cfg.size c.val = cfg.N := by
      rcases fin5_cases' c with rfl | rfl | rfl | rfl | rfl <;> first | omega | rfl
    cases hst : cfg.stretch
    · have hD0 := g.hDfix hst; subst hD0
      have hh := (g.col234_fix hst c hc).1
      have hrr : ∀ z, realRow cfg 0 c.val z = z := fun z => by
        unfold realRow; simp [hst, show c.val ≠ 1 by omega]
      refine ⟨(R c).length, by omega, by omega, hrr _, ?_, by omega⟩
      exact mk_pot (R c).length (by omega) (by omega) (by omega) (hrr _)
        (fun h => by rw [hst] at h; cases h) (fun _ h => h) (fun _ => ⟨by omega, hrr _⟩)
    · have hK_le8 : cfg.K c.val ≤ 8 := by
        rcases fin5_cases' c with rfl | rfl | rfl | rfl | rfl <;> unfold Cfg.K <;> simp [hst] at hc ⊢
      have hK_ge7 : 7 ≤ cfg.K c.val := by
        rcases fin5_cases' c with rfl | rfl | rfl | rfl | rfl <;> unfold Cfg.K <;> simp [hst] at hc ⊢
      have hnot_gap : ¬ (cfg.K c.val ≤ (R c).length ∧ (R c).length ≤ cfg.K c.val + D) := by
        intro ⟨h1, h2⟩
        have hb := hgapTop hst c hc h1 h2
        rcases htop with h0 | htw
        · omega
        · rw [hb] at htw; cases htw
      by_cases hlo : (R c).length < cfg.K c.val
      · have hh := (g.col234_lo hst c hc hlo).1
        have hrr : ∀ z, z < cfg.K c.val → realRow cfg D c.val z = z := fun z hz => by
          unfold realRow; simp [hst, show c.val ≠ 1 by omega, show ¬ cfg.K c.val ≤ z by omega]
        refine ⟨(R c).length, by omega, by omega, hrr _ hlo, ?_, Or.inl (by omega)⟩
        exact mk_pot (R c).length (by omega) (by omega) (by omega) (hrr _ hlo)
          (fun _ _ => by omega) (fun _ h => h) (fun _ => ⟨by omega, hrr _ (by omega)⟩)
      · have hhi : cfg.K c.val + D < (R c).length := by omega
        have hh := (g.col234_hi hst c hc hhi).1
        have hrr : ∀ z, cfg.K c.val ≤ z → realRow cfg D c.val z = z + D := fun z hz => by
          unfold realRow; simp [hst, hc, hz]
        refine ⟨(R c).length - D, by omega, by omega, by rw [hrr _ (by omega)]; omega, ?_, Or.inr (by omega)⟩
        exact mk_pot ((R c).length - D) (by omega) (by omega) (by omega)
          (by rw [hrr _ (by omega)]; omega) (fun _ _ => by omega) (fun _ h => by omega)
          (fun _ => ⟨by omega, by rw [hrr _ (by omega)]; omega⟩)
  rcases fin5_cases' c with rfl | rfl | rfl | rfl | rfl
  · by_cases h8 : (R 0).length < 8
    · have hh : r.h0 = (R 0).length := by rw [g.col0_h]; omega
      have hrr : ∀ z, realRow cfg D 0 z = z := fun z => by unfold realRow; simp
      have hl0 : cfg.low 0 = 0 := rfl; have hs0 : cfg.size 0 = 8 := rfl
      refine ⟨(R 0).length, by change cfg.low 0 ≤ _; omega, by change _ < cfg.low 0 + cfg.size 0; omega,
        hrr _, ?_, Or.inl (by omega)⟩
      exact mk_pot (R 0).length (by change cfg.low 0 ≤ _; omega) (by change _ < cfg.low 0 + cfg.size 0; omega)
        (by change (R 0).length - 0 = r.h0; omega) (hrr _) (fun _ h => by simp at h)
        (fun _ h => h) (fun _ => ⟨by change cfg.low 0 + 1 ≤ _; omega, hrr _⟩)
    · exfalso
      obtain ⟨heven, h7⟩ := h0e (by omega)
      rcases htop with h0 | htw
      · omega
      · by_cases hgt8 : 8 < (R 0).length
        · have hb := g.col0_hi ((R 0).length - 1) (by omega) (by omega)
          rw [if_neg (by omega)] at hb; rw [hb] at htw; cases htw
        · have heq8 : (R 0).length = 8 := by omega
          rcases h7 with hgt | hb7
          · omega
          · rw [heq8] at htw; rw [show 8 - 1 = 7 by rfl, hb7] at htw; cases htw
  · have hge := g.col1_ge
    have hgt : cfg.low 1 + D < (R 1).length := by
      by_contra hle
      have heq : (R 1).length = cfg.low 1 + D := by omega
      rcases htop with h0 | htw
      · omega
      · have hb := g.col1_wall ((R 1).length - 1) (by omega)
        rw [if_neg (by omega)] at hb; rw [hb] at htw; cases htw
    have hlow1 : cfg.low 1 = cfg.N - cfg.M := rfl
    have hs1 : cfg.size 1 = cfg.M := rfl
    have hrr : ∀ z, realRow cfg D (1 : Fin 5).val z = z + D := fun z => by unfold realRow; simp
    refine ⟨(R 1).length - D, by change cfg.low 1 ≤ _; omega,
      by change _ < cfg.low 1 + cfg.size 1; rw [hlow1, hs1]; omega,
      by rw [hrr]; omega, ?_, Or.inr (by omega)⟩
    exact mk_pot ((R 1).length - D) (by change cfg.low 1 ≤ _; omega)
      (by change _ < cfg.low 1 + cfg.size 1; rw [hlow1, hs1]; omega)
      (by change (R 1).length - D - cfg.low 1 = r.h1; rw [g.col1_h]; omega)
      (by rw [hrr]; omega) (fun _ h => by simp at h) (fun h _ => absurd rfl h)
      (fun _ => ⟨by change cfg.low 1 + 1 ≤ _; omega, by rw [hrr]; omega⟩)
  · exact handle234 (by decide)
  · exact handle234 (by decide)
  · exact handle234 (by decide)

/-! ## `ntrOK` implies `¬ TopThree` -/

theorem colTop3W_of_bits {b h : Nat} (hh : 3 ≤ h)
    (h1 : b.testBit (h - 1) = false) (h2 : b.testBit (h - 2) = false) (h3 : b.testBit (h - 3) = false) :
    colTop3W b h = true := by
  unfold colTop3W
  have hble : Nat.ble 3 h = true := Nat.ble_eq.mpr hh
  rw [hble, Bool.true_and]
  apply nat_beq_true_of_eq
  apply Nat.eq_of_testBit_eq; intro k
  change ((b >>> (h - 3)) &&& 7).testBit k = (0 : Nat).testBit k
  rw [Nat.testBit_and, Nat.testBit_shiftRight, Nat.zero_testBit]
  match k with
  | 0 => simp [h3]
  | 1 => rw [show h - 3 + 1 = h - 2 by omega, h2]; rfl
  | 2 => rw [show h - 3 + 2 = h - 1 by omega, h1]; rfl
  | k + 3 =>
    have hlt : 7 < 2 ^ (k + 3) :=
      lt_of_lt_of_le (by omega : 7 < 2 ^ 3) (Nat.pow_le_pow_right (by omega) (by omega))
    rw [Nat.testBit_lt_two_pow hlt]; simp

theorem ntrOK_implies_noTopThree (g : BoardGeom cfg D R r)
    (h0e : 8 ≤ (R 0).length → (R 0).length % 2 = 0 ∧ (8 < (R 0).length ∨ stone (R 0) 7 = some .black))
    (hgapTop : cfg.stretch = true → ∀ c : Fin 5, 2 ≤ c.val →
      cfg.K c.val ≤ (R c).length → (R c).length ≤ cfg.K c.val + D →
      stone (R c) ((R c).length - 1) = some .black)
    (hntr : ntrOK cfg r = true) :
    ∀ c : Fin 5, (R c).length < cfg.N + D → ¬ TopThree R c := by
  have hf := g.facts
  have hN12 := hf.N_ge12
  have hMN := hf.M_le_N
  have hlow1_11 := hf.low1_ge11
  unfold ntrOK at hntr
  simp only [Bool.and_eq_true, Bool.not_eq_true'] at hntr
  obtain ⟨⟨⟨⟨hn0, hn1⟩, hn2⟩, hn3⟩, hn4⟩ := hntr
  intro c hlt ⟨h3, hw1, hw2, hw3⟩
  have h234 : (2 ≤ c.val) →
      (Nat.blt (r.ht c.val) cfg.N && colTop3W (r.bm c.val) (r.ht c.val) &&
        !(Nat.beq (r.ht c.val) (cfg.K c.val))) = false → False := fun hc hnc => by
    cases hst : cfg.stretch
    · have hD0 := g.hDfix hst; subst hD0
      obtain ⟨hh, _, _, hvis⟩ := g.col234_fix hst c hc
      have hKgt : cfg.K c.val = cfg.N + 1 := by
        rcases fin5_cases' c with rfl | rfl | rfl | rfl | rfl <;> unfold Cfg.K <;> simp [hst] at hc ⊢
      have hb_false : ∀ k < r.ht c.val, stone (R c) k = some .white → (r.bm c.val).testBit k = false := by
        intro k hk hwk
        have hs := hvis k hk; rw [hwk] at hs
        cases h' : (r.bm c.val).testBit k
        · rfl
        · rw [h'] at hs; simp at hs
      have ht3 := colTop3W_of_bits (b := r.bm c.val) (h := r.ht c.val) (by omega)
        (hb_false _ (by omega) (by rw [hh]; exact hw1))
        (hb_false _ (by omega) (by rw [hh]; exact hw2))
        (hb_false _ (by omega) (by rw [hh]; exact hw3))
      have hblt : Nat.blt (r.ht c.val) cfg.N = true := Nat.blt_eq.mpr (by omega)
      have hneK : Nat.beq (r.ht c.val) (cfg.K c.val) = false := by
        cases h' : Nat.beq (r.ht c.val) (cfg.K c.val)
        · rfl
        · have := Nat.eq_of_beq_eq_true h'; omega
      rw [hblt, ht3, hneK] at hnc; cases hnc
    · have hnot_gap : ¬ (cfg.K c.val ≤ (R c).length ∧ (R c).length ≤ cfg.K c.val + D) := by
        intro ⟨h1, h2⟩; have hb := hgapTop hst c hc h1 h2; rw [hb] at hw1; cases hw1
      by_cases hlo : (R c).length < cfg.K c.val
      · have hh := (g.col234_lo hst c hc hlo).1
        have hK_le8 : cfg.K c.val ≤ 8 := by
          rcases fin5_cases' c with rfl | rfl | rfl | rfl | rfl <;> unfold Cfg.K <;> simp [hst] at hc ⊢
        have hb_false : ∀ k < r.ht c.val, stone (R c) k = some .white → (r.bm c.val).testBit k = false := by
          intro k hk hwk
          have hs := g.col234_vis_lo hst c hc k (by omega); rw [hwk] at hs
          cases h' : (r.bm c.val).testBit k
          · rfl
          · rw [h'] at hs; simp at hs
        have ht3 := colTop3W_of_bits (b := r.bm c.val) (h := r.ht c.val) (by omega)
          (hb_false _ (by omega) (by rw [hh]; exact hw1))
          (hb_false _ (by omega) (by rw [hh]; exact hw2))
          (hb_false _ (by omega) (by rw [hh]; exact hw3))
        have hblt : Nat.blt (r.ht c.val) cfg.N = true := Nat.blt_eq.mpr (by omega)
        have hneK : Nat.beq (r.ht c.val) (cfg.K c.val) = false := by
          cases h' : Nat.beq (r.ht c.val) (cfg.K c.val)
          · rfl
          · have := Nat.eq_of_beq_eq_true h'; omega
        rw [hblt, ht3, hneK] at hnc; cases hnc
      · have hhi : cfg.K c.val + D < (R c).length := by omega
        -- Cannot have `(R c).length - 3 < K + D + 1`, because then `K + D` (or `K + D - 1`) is White with White below (`gap_no_exc`!)
        have hhi3 : cfg.K c.val + D + 3 ≤ (R c).length := by
          by_contra hlt3
          have hcase : (R c).length = cfg.K c.val + D + 1 ∨ (R c).length = cfg.K c.val + D + 2 := by omega
          rcases hcase with heq | heq
          · have hb := g.gap_no_exc hst c hc (cfg.K c.val + D) (by omega) (by omega)
              (by rwa [show cfg.K c.val + D = (R c).length - 1 by omega])
            rw [show (R c).length - 2 = cfg.K c.val + D - 1 by omega] at hw2; rw [hb] at hw2; cases hw2
          · have hb := g.gap_no_exc hst c hc (cfg.K c.val + D) (by omega) (by omega)
              (by rwa [show cfg.K c.val + D = (R c).length - 2 by omega])
            rw [show (R c).length - 3 = cfg.K c.val + D - 1 by omega] at hw3; rw [hb] at hw3; cases hw3
        have hh := (g.col234_hi hst c hc hhi).1
        have hb_false : ∀ k, cfg.K c.val ≤ k → k < r.ht c.val → stone (R c) (k + D) = some .white → (r.bm c.val).testBit k = false := by
          intro k hk1 hk2 hwk
          have hs := g.col234_vis_hi hst c hc k hk1 hk2; rw [hwk] at hs
          cases h' : (r.bm c.val).testBit k
          · rfl
          · rw [h'] at hs; simp at hs
        have ht3 := colTop3W_of_bits (b := r.bm c.val) (h := r.ht c.val) (by omega)
          (hb_false _ (by omega) (by omega) (by rw [show r.ht c.val - 1 + D = (R c).length - 1 by omega]; exact hw1))
          (hb_false _ (by omega) (by omega) (by rw [show r.ht c.val - 2 + D = (R c).length - 2 by omega]; exact hw2))
          (hb_false _ (by omega) (by omega) (by rw [show r.ht c.val - 3 + D = (R c).length - 3 by omega]; exact hw3))
        have hblt : Nat.blt (r.ht c.val) cfg.N = true := Nat.blt_eq.mpr (by omega)
        have hneK : Nat.beq (r.ht c.val) (cfg.K c.val) = false := by
          cases h' : Nat.beq (r.ht c.val) (cfg.K c.val)
          · rfl
          · have := Nat.eq_of_beq_eq_true h'; omega
        rw [hblt, ht3, hneK] at hnc; cases hnc
  rcases fin5_cases' c with rfl | rfl | rfl | rfl | rfl
  · by_cases h8 : (R 0).length < 8
    · have hh : r.h0 = (R 0).length := by rw [g.col0_h]; omega
      have hb_false : ∀ k < r.h0, stone (R 0) k = some .white → r.b0.testBit k = false := by
        intro k hk hwk
        have hs := g.col0_vis k hk; rw [hwk] at hs
        cases h' : r.b0.testBit k
        · rfl
        · rw [h'] at hs; simp at hs
      have ht3 := colTop3W_of_bits (b := r.b0) (h := r.h0) (by omega)
        (hb_false _ (by omega) (by rw [hh]; exact hw1))
        (hb_false _ (by omega) (by rw [hh]; exact hw2))
        (hb_false _ (by omega) (by rw [hh]; exact hw3))
      have hblt : Nat.blt r.h0 8 = true := Nat.blt_eq.mpr (by omega)
      have hneK : Nat.beq r.h0 (cfg.K 0) = false := by
        cases h' : Nat.beq r.h0 (cfg.K 0)
        · rfl
        · have := Nat.eq_of_beq_eq_true h'; change r.h0 = 8 at this; omega
      rw [hblt, ht3, hneK] at hn0; cases hn0
    · obtain ⟨heven, h7⟩ := h0e (by omega)
      by_cases hgt8 : 8 < (R 0).length
      · have hb := g.col0_hi ((R 0).length - 1) (by omega) (by omega)
        rw [if_neg (by omega)] at hb; rw [hb] at hw1; cases hw1
      · have heq8 : (R 0).length = 8 := by omega
        rcases h7 with hgt | hb7
        · omega
        · rw [heq8] at hw1; rw [show 8 - 1 = 7 by rfl, hb7] at hw1; cases hw1
  · -- Column 1: wall ends with Black at `wallLen - 1`, and suffix has at most `M - 1 ≤ 2` cells when `< N + D`!
    have hge := g.col1_ge
    have hM3 : cfg.M ≤ 3 := by rcases hf.mVal with h | h <;> omega
    have hlow1 : cfg.low 1 = cfg.N - cfg.M := rfl
    have hcase : (R 1).length = cfg.low 1 + D ∨ (R 1).length = cfg.low 1 + D + 1 ∨ (R 1).length = cfg.low 1 + D + 2 := by
      omega
    rcases hcase with heq | heq | heq
    · have hb := g.col1_wall ((R 1).length - 1) (by omega)
      rw [if_neg (by omega)] at hb; rw [hb] at hw1; cases hw1
    · have hb := g.col1_wall ((R 1).length - 2) (by omega)
      rw [if_neg (by omega)] at hb; rw [hb] at hw2; cases hw2
    · have hb := g.col1_wall ((R 1).length - 3) (by omega)
      rw [if_neg (by omega)] at hb; rw [hb] at hw3; cases hw3
  · exact h234 (by decide) hn2
  · exact h234 (by decide) hn3
  · exact h234 (by decide) hn4

/-! ## `bad_sound` & `incremental_bad_sound` -/

theorem noVertWhite4_of_hasVertW4_false (g : BoardGeom cfg D R r)
    (hvert : hasVertW4 r = false) :
    ∀ x y : Int, ¬ HasFourDir (cfg.N + D) R .white x y 0 1 := by
  intro x y hd
  have hf := g.facts
  have hN12 := hf.N_ge12
  have hMN := hf.M_le_N
  have hlow1_11 := hf.low1_ge11
  have hM3 : cfg.M ≤ 3 := by rcases hf.mVal with h | h <;> omega
  obtain ⟨c, hx, hy0, _, _⟩ := cellAtInt_some (hd 0)
  have hcell : ∀ k : Fin 4, stone (R c) (y.toNat + k.val) = some .white := by
    intro k
    have hk := hd k
    obtain ⟨c2, hx2, hy0', _, hst⟩ := cellAtInt_some hk
    have hc2 : c2 = c := Fin.ext (by simp at hx hx2; omega)
    subst hc2
    have heq : (y + (k.val : Int) * 1).toNat = y.toNat + k.val := by omega
    rw [heq] at hst; exact hst
  have w0 := hcell 0; have w1 := hcell 1; have w2 := hcell 2; have w3 := hcell 3
  simp only [Fin.val_zero, Nat.add_zero, Fin.val_one, Fin.val_two] at w0 w1 w2 w3
  have v3 : (3 : Fin 4).val = 3 := rfl; rw [v3] at w3
  set r0 := y.toNat
  have hlt3 := stone_bound _ _ _ w3
  unfold hasVertW4 at hvert
  simp only [Bool.or_eq_false_iff] at hvert
  obtain ⟨⟨⟨⟨hv0, hv1⟩, hv2⟩, hv3⟩, hv4⟩ := hvert
  have contra_col : ∀ b h k, colVertW4 b h = false → k + 3 < h →
      b.testBit k = false → b.testBit (k + 1) = false →
      b.testBit (k + 2) = false → b.testBit (k + 3) = false → False := by
    intro b h k hv hkh b0 b1 b2 b3
    unfold colVertW4 at hv
    have h4 : Nat.blt h 4 = false := by
      cases h' : Nat.blt h 4
      · rfl
      · have := Nat.blt_eq.mp h'; omega
    rw [h4] at hv; simp only [Bool.false_eq_true, ↓reduceIte, force_eq, Bool.not_eq_false'] at hv
    have hz := Nat.eq_of_beq_eq_true hv
    have htb := congrArg (fun n => n.testBit k) hz
    set ww := Nat.xor (lowBits h) b
    change (((ww &&& (ww >>> 1)) &&& ((ww >>> 2) &&& (ww >>> 3)))).testBit k = (0 : Nat).testBit k at htb
    have hww : ∀ j, j < 4 → ww.testBit (k + j) = true := by
      intro j hj
      change (lowBits h ^^^ b).testBit (k + j) = true
      rw [Nat.testBit_xor, testBit_lowBits, decide_eq_true (by omega)]
      rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3) with rfl | rfl | rfl | rfl <;>
        simp [b0, b1, b2, b3]
    simp only [Nat.testBit_and, Nat.testBit_shiftRight, Nat.zero_testBit] at htb
    have t0 : ww.testBit k = true := by simpa using hww 0 (by omega)
    have t1 := hww 1 (by omega)
    have t2 := hww 2 (by omega); have t3 := hww 3 (by omega)
    rw [show 1 + k = k + 1 by omega, show 2 + k = k + 2 by omega, show 3 + k = k + 3 by omega] at htb
    rw [t0, t1, t2, t3] at htb; cases htb
  have h234 : (2 ≤ c.val) → colVertW4 (r.bm c.val) (r.ht c.val) = false → False := fun hc hvc => by
    cases hst : cfg.stretch
    · have hD0 := g.hDfix hst; subst hD0
      obtain ⟨hh, _, _, hvis⟩ := g.col234_fix hst c hc
      have hbf : ∀ k < r.ht c.val, stone (R c) k = some .white → (r.bm c.val).testBit k = false := by
        intro k hk hw; have hs := hvis k hk; rw [hw] at hs
        cases h' : (r.bm c.val).testBit k <;> simp_all
      exact contra_col _ _ r0 hvc (by omega) (hbf _ (by omega) w0) (hbf _ (by omega) w1)
        (hbf _ (by omega) w2) (hbf _ (by omega) w3)
    · by_cases hlo : r0 + 3 < cfg.K c.val
      · have hge : r0 + 3 < r.ht c.val := by
          by_cases h1 : (R c).length < cfg.K c.val
          · rw [(g.col234_lo hst c hc h1).1]; omega
          · by_cases h2 : (R c).length ≤ cfg.K c.val + D
            · rw [(g.col234_gap hst c hc (by omega) h2).1]; omega
            · rw [(g.col234_hi hst c hc (by omega)).1]; omega
        have hbf : ∀ k < min (r.ht c.val) (cfg.K c.val), stone (R c) k = some .white → (r.bm c.val).testBit k = false := by
          intro k hk hw; have hs := g.col234_vis_lo hst c hc k hk; rw [hw] at hs
          cases h' : (r.bm c.val).testBit k <;> simp_all
        exact contra_col _ _ r0 hvc (by omega) (hbf _ (by omega) w0) (hbf _ (by omega) w1)
          (hbf _ (by omega) w2) (hbf _ (by omega) w3)
      · by_cases hhi : cfg.K c.val + D ≤ r0
        · have hh := (g.col234_hi hst c hc (by omega)).1
          have hbf : ∀ k, cfg.K c.val ≤ k → k < r.ht c.val → stone (R c) (k + D) = some .white → (r.bm c.val).testBit k = false := by
            intro k hk1 hk2 hw; have hs := g.col234_vis_hi hst c hc k hk1 hk2; rw [hw] at hs
            cases h' : (r.bm c.val).testBit k <;> simp_all
          exact contra_col _ _ (r0 - D) hvc (by omega)
            (hbf _ (by omega) (by omega) (by rwa [show r0 - D + D = r0 by omega]))
            (hbf _ (by omega) (by omega) (by rwa [show r0 - D + 1 + D = r0 + 1 by omega]))
            (hbf _ (by omega) (by omega) (by rwa [show r0 - D + 2 + D = r0 + 2 by omega]))
            (hbf _ (by omega) (by omega) (by rwa [show r0 - D + 3 + D = r0 + 3 by omega]))
        · -- One of `r0+1, r0+2, r0+3` lies in `[K, K+D]` and has White immediately below it — contradicting `gap_no_exc`!
          have hhit : (cfg.K c.val ≤ r0 + 1 ∧ r0 + 1 ≤ cfg.K c.val + D) ∨
                      (cfg.K c.val ≤ r0 + 2 ∧ r0 + 2 ≤ cfg.K c.val + D) ∨
                      (cfg.K c.val ≤ r0 + 3 ∧ r0 + 3 ≤ cfg.K c.val + D) := by omega
          rcases hhit with ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩
          · have hb := g.gap_no_exc hst c hc (r0 + 1) a b w1; rw [show r0 + 1 - 1 = r0 by omega] at hb; rw [hb] at w0; cases w0
          · have hb := g.gap_no_exc hst c hc (r0 + 2) a b w2; rw [show r0 + 2 - 1 = r0 + 1 by omega] at hb; rw [hb] at w1; cases w1
          · have hb := g.gap_no_exc hst c hc (r0 + 3) a b w3; rw [show r0 + 3 - 1 = r0 + 2 by omega] at hb; rw [hb] at w2; cases w2
  rcases fin5_cases' c with rfl | rfl | rfl | rfl | rfl
  · by_cases h8 : r0 + 3 < 8
    · have hh : r0 + 3 < r.h0 := by rw [g.col0_h]; omega
      have hbf : ∀ k < r.h0, stone (R 0) k = some .white → r.b0.testBit k = false := by
        intro k hk hw; have hs := g.col0_vis k hk; rw [hw] at hs
        cases h' : r.b0.testBit k <;> simp_all
      exact contra_col _ _ r0 hv0 hh (hbf _ (by omega) w0) (hbf _ (by omega) w1)
        (hbf _ (by omega) w2) (hbf _ (by omega) w3)
    · -- At least one of `r0+2, r0+3` is `≥ 8` and odd, or `r0+3 = 8` (then `r0+2 = 7` is Black!)
      by_cases h9 : 8 ≤ r0 + 2
      · by_cases hp : (r0 + 2) % 2 = 1
        · have hb := g.col0_hi (r0 + 2) h9 (by omega); rw [if_neg (by omega)] at hb; rw [hb] at w2; cases w2
        · have hb := g.col0_hi (r0 + 3) (by omega) (by omega); rw [if_neg (by omega)] at hb; rw [hb] at w3; cases w3
      · have heq : r0 + 3 = 8 := by omega
        have hb7 := g.col0_7_black (by omega)
        rw [show r0 + 2 = 7 by omega] at w2; rw [hb7] at w2; cases w2
  · -- Col 1: wall ends at `wallLen - 1` (Black), and only `≤ 3` cells lie above wall!
    have hlow1 : cfg.low 1 = cfg.N - cfg.M := rfl
    have hv1 := g.valid 1
    by_cases hltw : r0 < cfg.low 1 + D
    · have h1 := g.col1_wall r0 hltw; rw [w0] at h1
      have hev : r0 + 1 < cfg.low 1 + D ∧ r0 % 2 = 0 := by
        by_contra hne; rw [if_neg hne] at h1; cases h1
      have h2 := g.col1_wall (r0 + 1) hev.1
      rw [if_neg (by omega)] at h2; rw [h2] at w1; cases w1
    · omega
  · exact h234 (by decide) hv2
  · exact h234 (by decide) hv3
  · exact h234 (by decide) hv4

/-- Key projection correspondence for a non-vertical line `L = (x, y, dy)` inside `H = cfg.N + D`. -/
theorem projCellW_spec (g : BoardGeom cfg D R r) (i row : Nat) (hi : i < 5) (hrow : row < cfg.N + D) :
    (stone (R ⟨i, hi⟩) row = some .white → (projCellW cfg D i row).2.1 = true) ∧
    ((projCellW cfg D i row).2.2 = true ↔ i = 1 ∧ row = 0) ∧
    ((projCellW cfg D i row).1 ≠ 0 → ∃ yv, cfg.low i ≤ yv ∧ yv < cfg.low i + cfg.size i ∧
      realRow cfg D i yv = row ∧ (projCellW cfg D i row).1 = 1 <<< (17 * i + yv)) ∧
    (∀ yv, cfg.low i ≤ yv → yv < cfg.low i + cfg.size i → realRow cfg D i yv = row →
      (projCellW cfg D i row).1 = 1 <<< (17 * i + yv) ∧ (projCellW cfg D i row).2.1 = true) := by
  have hf := g.facts
  have hMN := hf.M_le_N
  have hlow1_11 := hf.low1_ge11
  unfold projCellW
  dsimp only
  by_cases hwall : (i == 1 && decide (row < cfg.low 1 + D)) = true
  · rw [if_pos hwall]
    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hwall
    obtain ⟨rfl, hrlt⟩ := hwall
    refine ⟨fun hw => ?_, ?_, fun h => absurd rfl h, fun yv hy0 _ hrr => ?_⟩
    · have h1 := g.col1_wall row hrlt; change stone (R 1) row = some .white at hw; rw [hw] at h1
      by_contra hne
      have hnot : ¬ (row + 1 < cfg.low 1 + D ∧ row % 2 = 0) := by
        intro ⟨a, b⟩; apply hne; simp [a, b]
      rw [if_neg hnot] at h1; cases h1
    · simp
    · exfalso; have : realRow cfg D 1 yv = yv + D := by unfold realRow; simp
      rw [this] at hrr; omega
  · rw [if_neg hwall]
    by_cases hskip : ((i == 0 && decide (8 ≤ row)) ||
        (cfg.stretch && decide (2 ≤ i) && decide (cfg.K i ≤ row) && decide (row < cfg.K i + D))) = true
    · rw [if_pos hskip]
      simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hskip
      refine ⟨fun _ => rfl, ?_, fun h => absurd rfl h, fun yv hy0 hy1 hrr => ?_⟩
      · simp; intro hi1 _; rcases hskip with ⟨h0, _⟩ | ⟨⟨⟨_, h2⟩, _⟩, _⟩ <;> omega
      · exfalso
        rcases hskip with ⟨rfl, h8⟩ | ⟨⟨⟨hst, h2⟩, hK1⟩, hK2⟩
        · have hl0 : cfg.low 0 = 0 := rfl; have hs0 : cfg.size 0 = 8 := rfl
          have : realRow cfg D 0 yv = yv := by unfold realRow; simp
          rw [this] at hrr; omega
        · unfold realRow at hrr
          have hi1 : (i == 1) = false := beq_eq_false_iff_ne.mpr (by omega)
          rw [hi1, Bool.false_or] at hrr
          by_cases hyK : cfg.K i ≤ yv
          · simp [hst, h2, hyK] at hrr; omega
          · simp [hst, h2, hyK] at hrr; omega
    · rw [if_neg hskip]
      simp only [Bool.not_eq_true, Bool.and_eq_false_iff, Bool.or_eq_false_iff,
        beq_eq_false_iff_ne, decide_eq_false_iff_not] at hwall hskip
      refine ⟨fun _ => rfl, ?_, ?_, ?_⟩
      · simp; rintro rfl rfl; rcases hwall with h | h; exact h rfl; omega
      · intro _
        by_cases hi1 : i = 1
        · subst hi1
          have hge : cfg.low 1 + D ≤ row := by rcases hwall with h | h; exact absurd rfl h; omega
          have hlow1 : cfg.low 1 = cfg.N - cfg.M := rfl
          have hs1 : cfg.size 1 = cfg.M := rfl
          refine ⟨row - D, by omega, by rw [hlow1, hs1]; omega,
            by unfold realRow; simp; omega, by simp⟩
        · by_cases hi0 : i = 0
          · subst hi0
            have hlt8 : row < 8 := by rcases hskip.1 with h | h; exact absurd rfl h; omega
            refine ⟨row, by simp [Cfg.low], by simp [Cfg.low, Cfg.size]; omega,
              by unfold realRow; simp, by simp⟩
          · have hge2 : 2 ≤ i := by omega
            have hl0 : cfg.low i = 0 := by
              match i with | 0 | 1 => omega | 2 | 3 | 4 => rfl | _ + 5 => omega
            have hsN : cfg.size i = cfg.N := by
              match i with | 0 | 1 => omega | 2 | 3 | 4 => rfl | _ + 5 => omega
            cases hst : cfg.stretch
            · have hD0 := g.hDfix hst; subst hD0
              refine ⟨row, by omega, by omega, by unfold realRow; simp [hst, hi1], by simp [hst, hi1]⟩
            · by_cases htop : cfg.K i + D ≤ row
              · refine ⟨row - D, by omega, by omega,
                  by unfold realRow; simp [hst, hge2, show cfg.K i ≤ row - D by omega]; omega,
                  by simp [hst, hi1, hge2, htop]⟩
              · have hlo : row < cfg.K i := by
                  rcases hskip.2 with h | h
                  · rcases h with h | h
                    · rcases h with h | h
                      · rw [hst] at h; cases h
                      · omega
                    · omega
                  · omega
                have hN12 := hf.N_ge12
                have hK8 : cfg.K i ≤ 8 := by
                  match i with | 0 | 1 => omega | 2 | 3 | 4 => unfold Cfg.K; simp [hst] | _ + 5 => omega
                refine ⟨row, by omega, by omega,
                  by unfold realRow; simp [hst, hi1, show ¬ cfg.K i ≤ row by omega],
                  by simp [hst, hi1, hge2, htop]⟩
      · intro yv hy0 hy1 hrr
        refine ⟨?_, rfl⟩
        unfold realRow at hrr
        by_cases hi1 : i = 1
        · subst hi1; simp at hrr ⊢; rw [show row - D = yv by omega]
        · cases hst : cfg.stretch
          · simp [hi1, hst] at hrr ⊢; rw [hrr]
          · have hge2 : 2 ≤ i ∨ i = 0 := by omega
            rcases hge2 with hge2 | rfl
            · by_cases hyK : cfg.K i ≤ yv
              · simp [hi1, hst, hge2, hyK] at hrr
                simp [hi1, hst, hge2, show cfg.K i + D ≤ row by omega]; rw [show row - D = yv by omega]
              · simp [hi1, hst, hge2, hyK] at hrr
                have hnot : ¬ cfg.K i + D ≤ row := by omega
                simp [hi1, hst, hge2, hnot]; rw [hrr]
            · simp at hrr ⊢; rw [hrr]

/-- Unpacking `projLineW`: its mask is the OR of its 4 `projCellW` masks, `mayW` is AND, `e0` is OR. -/
theorem projLineW_unpack (cfg : Cfg) (D x : Nat) (y dy : Int) :
    let res := projLineW cfg D x y dy
    let c := fun j : Nat => projCellW cfg D (x + j) (y + (j : Int) * dy).toNat
    res.1 = (c 0).1 ||| (c 1).1 ||| (c 2).1 ||| (c 3).1 ∧
    res.2.1 = ((c 0).2.1 && (c 1).2.1 && (c 2).2.1 && (c 3).2.1) ∧
    res.2.2 = ((c 0).2.2 || (c 1).2.2 || (c 2).2.2 || (c 3).2.2) := by
  unfold projLineW; simp

theorem testBit_projLineW (cfg : Cfg) (D x : Nat) (y dy : Int) (k : Nat) :
    (projLineW cfg D x y dy).1.testBit k = true ↔
      ∃ j : Fin 4, (projCellW cfg D (x + j.val) (y + (j.val : Int) * dy).toNat).1.testBit k = true := by
  have ⟨hm, _, _⟩ := projLineW_unpack cfg D x y dy
  rw [hm]
  simp only [Nat.testBit_or, Bool.or_eq_true]
  constructor
  · rintro (((h0 | h1) | h2) | h3)
    · exact ⟨0, h0⟩
    · exact ⟨1, h1⟩
    · exact ⟨2, h2⟩
    · exact ⟨3, h3⟩
  · rintro ⟨j, hj⟩
    fin_cases j
    · exact Or.inl (Or.inl (Or.inl hj))
    · exact Or.inl (Or.inl (Or.inr hj))
    · exact Or.inl (Or.inr hj)
    · exact Or.inr hj

/-- `bad_sound`: if `¬ HasFour H R .black` and `badMasks cfg r w ex = false`, then `¬ HasFour H R .white`. -/
theorem bad_sound (g : BoardGeom cfg D R r)
    (hnb : ¬ HasFour (cfg.N + D) R .black)
    (hbad : badMasks cfg r (Nat.xor (Rec.occMask cfg r) (Rec.bMask cfg r))
      (Nat.land (Nat.land (Nat.xor (Rec.occMask cfg r) (Rec.bMask cfg r))
        (Nat.lor cfg.floorMask (Nat.shiftLeft (Nat.xor (Rec.occMask cfg r) (Rec.bMask cfg r)) 1)))
        cfg.nonFirstMask) = false) :
    ¬ HasFour (cfg.N + D) R .white := by
  unfold badMasks at hbad
  simp only [Bool.or_eq_false_iff] at hbad
  obtain ⟨⟨hvert, hw0⟩, hw1⟩ := hbad
  set wm := Nat.xor (Rec.occMask cfg r) (Rec.bMask cfg r)
  set ex := Nat.land (Nat.land wm (Nat.lor cfg.floorMask (Nat.shiftLeft wm 1))) cfg.nonFirstMask
  intro hf
  obtain ⟨d, hd, x, y, hdir⟩ := exists_dir hf
  by_cases hd0 : d = 0
  · subst hd0
    have hdir' : HasFourDir (cfg.N + D) R .white x y 0 1 := by
      intro i; have := hdir i; simpa [dxI, dyI] using this
    exact g.noVertWhite4_of_hasVertW4_false hvert x y hdir'
  · have hdx : dxI d = 1 := by simp [dxI, hd0]
    have hdy_cases : dyI d = 0 ∨ dyI d = 1 ∨ dyI d = -1 := by
      have : d = 1 ∨ d = 2 ∨ d = 3 := by omega
      rcases this with rfl | rfl | rfl <;> simp [dyI]
    have hdy_mem : dyI d ∈ ([0, 1, -1] : List Int) := by
      rcases hdy_cases with h | h | h <;> rw [h] <;> decide
    have hdirs : (dxI d = 0 ∧ dyI d = 1) ∨ (dxI d = 1 ∧ dyI d = 0) ∨
        (dxI d = 1 ∧ dyI d = 1) ∨ (dxI d = 1 ∧ dyI d = -1) := by
      rcases hdy_cases with h | h | h
      · exact Or.inr (Or.inl ⟨hdx, h⟩)
      · exact Or.inr (Or.inr (Or.inl ⟨hdx, h⟩))
      · exact Or.inr (Or.inr (Or.inr ⟨hdx, h⟩))
    obtain ⟨ia, ca, hxa, hexc⟩ := exists_exceptional_in_line hdirs hnb hdir
    -- Show x = 0 or x = 1, and all 4 cells are in bounds and White
    have hx01 : x = 0 ∨ x = 1 := by
      obtain ⟨c0, hx0, _, _, _⟩ := cellAtInt_some (hdir 0)
      obtain ⟨c3, hx3, _, _, _⟩ := cellAtInt_some (hdir 3)
      have h0 := c0.isLt; have h3 := c3.isLt
      simp only [Fin.val_zero, Nat.cast_zero, zero_mul, add_zero] at hx0
      rw [hdx] at hx3
      have v3 : ((3 : Fin 4).val : Int) = 3 := rfl; rw [v3] at hx3; omega
    set xn := x.toNat
    have hxn_eq : (xn : Int) = x := by rcases hx01 with rfl | rfl <;> rfl
    have hxn01 : xn = 0 ∨ xn = 1 := by rcases hx01 with rfl | rfl <;> simp [xn]
    have hin : ∀ j : Fin 4, 0 ≤ y + (j : Int) * dyI d ∧ y + (j : Int) * dyI d < ((cfg.N + D : Nat) : Int) := by
      intro j; obtain ⟨_, _, h1, h2, _⟩ := cellAtInt_some (hdir j); exact ⟨h1, h2⟩
    have hwhite : ∀ j : Fin 4, stone (R ⟨xn + j.val, by have := j.isLt; omega⟩) (y + (j : Int) * dyI d).toNat = some .white := by
      intro j
      obtain ⟨cj, hxj, _, _, hst⟩ := cellAtInt_some (hdir j)
      have hceq : cj = ⟨xn + j.val, by have := j.isLt; omega⟩ := by
        apply Fin.ext; dsimp only; rw [hdx, mul_one, ← hxn_eq] at hxj; omega
      rwa [← hceq]
    -- Use `projLineW cfg D xn y (dyI d)`
    set res := projLineW cfg D xn y (dyI d)
    obtain ⟨hm_eq, hmw_eq, he0_eq⟩ := projLineW_unpack cfg D xn y (dyI d)
    have hmayW : res.2.1 = true := by
      change (projLineW cfg D xn y (dyI d)).2.1 = true
      rw [hmw_eq]
      have hmwj : ∀ j : Fin 4, (projCellW cfg D (xn + j.val) (y + (j.val : Int) * dyI d).toNat).2.1 = true := by
        intro j
        exact (g.projCellW_spec (xn + j.val) (y + (j.val : Int) * dyI d).toNat
          (by have := j.isLt; omega) (by have := hin j; omega)).1 (hwhite j)
      have m0 := hmwj 0; have m1 := hmwj 1; have m2 := hmwj 2; have m3 := hmwj 3
      simp only [Fin.val_zero, Fin.val_one, Fin.val_two, Nat.add_zero, Nat.cast_zero, zero_mul, add_zero, Nat.cast_one, one_mul, Nat.cast_ofNat] at m0 m1 m2 m3
      have v3 : (3 : Fin 4).val = 3 := rfl; rw [v3] at m3; simp only [Nat.cast_ofNat] at m3
      dsimp only; simp [m0, m1, m2, m3]
    -- Show `res.1 &&& wm = res.1`
    have hsub_w : Nat.land res.1 wm = res.1 := by
      apply Nat.eq_of_testBit_eq; intro k
      change (res.1 &&& wm).testBit k = res.1.testBit k
      rw [Nat.testBit_and]
      cases hm_k : res.1.testBit k
      · rfl
      · rw [Bool.true_and]
        obtain ⟨j, hjk⟩ := (testBit_projLineW cfg D xn y (dyI d) k).mp hm_k
        have hnz : (projCellW cfg D (xn + j.val) (y + (j.val : Int) * dyI d).toNat).1 ≠ 0 := by
          intro h0; rw [h0, Nat.zero_testBit] at hjk; cases hjk
        obtain ⟨yv, hy0, hy1, hrr, hbm⟩ :=
          (g.projCellW_spec (xn + j.val) (y + (j.val : Int) * dyI d).toNat
            (by have := j.isLt; omega) (by have := hin j; omega)).2.2.1 hnz
        rw [hbm, testBit_one_shl_op, decide_eq_true_eq] at hjk
        subst hjk
        have := g.testBit_wMask_vis ⟨xn + j.val, by have := j.isLt; omega⟩ yv hy0 hy1
        rw [hrr, hwhite j] at this; exact this
    -- Use `exceptional_to_ex` on `(ca, (y + ia*dy).toNat)` to get anchor, `res.1 ≠ 0`, and either `e0 = true` or `ex &&& res.1 ≠ 0`!
    have hca_eq : ca = ⟨xn + ia.val, by have := ia.isLt; omega⟩ := by
      apply Fin.ext; dsimp only; rw [hdx, mul_one, ← hxn_eq] at hxa; omega
    have hya_nn : 0 ≤ y + (ia : Int) * dyI d := (hin ia).1
    have hex_res := g.exceptional_to_ex hexc
    rcases hex_res with ⟨hca1, hrow0⟩ | ⟨yv, hy0, hy1, hrr, hex_tb, hanch_r⟩
    · -- Anchor is `(1, 0)`: `e0 = true`, low anchor `≤ 7`, and col 2 is at row `≤ 1 < 7` so `res.1 ≠ 0`!
      have he0_true : res.2.2 = true := by
        have heia : (projCellW cfg D (xn + ia.val) (y + (ia.val : Int) * dyI d).toNat).2.2 = true := by
          have := (g.projCellW_spec (xn + ia.val) (y + (ia.val : Int) * dyI d).toNat
            (by have := ia.isLt; omega) (by have := hin ia; omega)).2.1
          rw [this]; refine ⟨?_, hrow0⟩
          have : ca.val = 1 := by rw [hca1]; rfl
          rw [hca_eq] at this; exact this
        change (projLineW cfg D xn y (dyI d)).2.2 = true
        rw [he0_eq]; fin_cases ia <;> simp_all
      have hanch : (∃ ja : Fin 4, y + (ja : Int) * dyI d ≤ 7) ∨
          (∃ ja : Fin 4, ((7 + D : Nat) : Int) ≤ y + (ja : Int) * dyI d) :=
        Or.inl ⟨ia, by omega⟩
      -- Show `res.1 ≠ 0` via col 2 (which is at index `j2 = 2 - xn ∈ {1, 2}` and row `r2 ≤ 1 < 7`)
      have hm_nz : res.1 ≠ 0 := by
        have hia_val : xn + ia.val = 1 := by
          have : ca.val = 1 := by rw [hca1]; rfl
          rw [hca_eq] at this; exact this
        let j2 : Fin 4 := ⟨2 - xn, by omega⟩
        have hj2_col : xn + j2.val = 2 := by dsimp [j2]; omega
        have hr2_le1 : (y + (j2.val : Int) * dyI d).toNat ≤ 1 := by
          have h1 : y + (ia.val : Int) * dyI d = 0 := by omega
          have h2 := (hin j2).1
          rcases hdy_cases with hdy | hdy | hdy <;> simp [hdy] at h1 h2 ⊢ <;> (try dsimp [j2]) <;> omega
        have hN12 := g.facts.N_ge12
        have hrr2 : realRow cfg D 2 (y + (j2.val : Int) * dyI d).toNat = (y + (j2.val : Int) * dyI d).toNat := by
          unfold realRow Cfg.K; cases cfg.stretch <;> simp <;> omega
        have hbm2 := ((g.projCellW_spec (xn + j2.val) (y + (j2.val : Int) * dyI d).toNat
          (by omega) (by have := hin j2; omega)).2.2.2 (y + (j2.val : Int) * dyI d).toNat
          (by rw [hj2_col]; change 0 ≤ _; omega) (by rw [hj2_col]; change _ < 0 + cfg.N; omega) (by rw [hj2_col]; exact hrr2)).1
        intro h0
        have htb := (testBit_projLineW cfg D xn y (dyI d) (17 * (xn + j2.val) + (y + (j2.val : Int) * dyI d).toNat)).mpr
          ⟨j2, by rw [hbm2, testBit_one_shl_op]; simp⟩
        change res.1.testBit _ = true at htb
        rw [h0, Nat.zero_testBit] at htb; cases htb
      have hmem := (projLineW_in_W g.hspec g.hDe g.hDfix hxn01 hdy_mem hin hanch hmayW hm_nz).1 he0_true
      exact listAnyW0_false_mem hw0 hmem hsub_w
    · -- Anchor is visible `(ca, yv)`: its bit `17*ca + yv` is in BOTH `res.1` and `ex`!
      have hca_val : xn + ia.val = ca.val := by rw [hca_eq]
      have hbm_a := ((g.projCellW_spec (xn + ia.val) (y + (ia.val : Int) * dyI d).toNat
        (by have := ia.isLt; omega) (by have := hin ia; omega)).2.2.2 yv
        (by rw [hca_val]; exact hy0) (by rw [hca_val]; exact hy1) (by rw [hca_val]; exact hrr)).1
      have hres_tb : res.1.testBit (17 * ca.val + yv) = true := by
        apply (testBit_projLineW cfg D xn y (dyI d) (17 * ca.val + yv)).mpr
        refine ⟨ia, ?_⟩
        rw [hbm_a, testBit_one_shl_op, decide_eq_true_eq, hca_val]
      have hm_nz : res.1 ≠ 0 := by intro h0; rw [h0, Nat.zero_testBit] at hres_tb; cases hres_tb
      have hanch : (∃ ja : Fin 4, y + (ja : Int) * dyI d ≤ 7) ∨
          (∃ ja : Fin 4, ((7 + D : Nat) : Int) ≤ y + (ja : Int) * dyI d) := by
        rcases hanch_r with h1 | h2
        · exact Or.inl ⟨ia, by omega⟩
        · exact Or.inr ⟨ia, by omega⟩
      have hmem := projLineW_in_W g.hspec g.hDe g.hDfix hxn01 hdy_mem hin hanch hmayW hm_nz
      cases he0 : res.2.2
      · have h1 := hmem.2 he0
        have hzero := listAnyW1_false_mem hw1 h1 hsub_w
        have hf := testBit_land_eq_zero hzero (17 * ca.val + yv) hex_tb
        rw [hres_tb] at hf; cases hf
      · exact listAnyW0_false_mem hw0 (hmem.1 he0) hsub_w

/-- Incremental white-move bad check soundness: if `!badMasks cfg r w ex`, and White adds a single
    stone at `(c, hi)` (`hi = r.ht c < cfg.size c`), then `!colTop3W` + `!(listAnyW0 wW (wAt0 c hi) || listAnyW1 wW exW (wAt1 c hi))`
    implies full `!badMasks cfg (r.push c false) wW exW`! -/
theorem incremental_bad_sound (g : BoardGeom cfg D R r)
    (c : Fin 5) (hi_lt : r.ht c.val < cfg.size c.val)
    (hbad0 : badMasks cfg r (Nat.xor (Rec.occMask cfg r) (Rec.bMask cfg r))
      (Nat.land (Nat.land (Nat.xor (Rec.occMask cfg r) (Rec.bMask cfg r))
        (Nat.lor cfg.floorMask (Nat.shiftLeft (Nat.xor (Rec.occMask cfg r) (Rec.bMask cfg r)) 1)))
        cfg.nonFirstMask) = false)
    (htop3 : colTop3W (r.bm c.val) (r.ht c.val) = false)
    (hwAt0 : listAnyW0 (Nat.lor (Nat.xor (Rec.occMask cfg r) (Rec.bMask cfg r))
      (Nat.shiftLeft 1 (Nat.add (cfg.colOff c.val) (r.ht c.val)))) (cfg.wAt0 c.val (r.ht c.val)) = false)
    (hwAt1 : listAnyW1 (Nat.lor (Nat.xor (Rec.occMask cfg r) (Rec.bMask cfg r))
      (Nat.shiftLeft 1 (Nat.add (cfg.colOff c.val) (r.ht c.val))))
      (Nat.lor (Nat.land (Nat.land (Nat.xor (Rec.occMask cfg r) (Rec.bMask cfg r))
        (Nat.lor cfg.floorMask (Nat.shiftLeft (Nat.xor (Rec.occMask cfg r) (Rec.bMask cfg r)) 1)))
        cfg.nonFirstMask)
        (Nat.land (Nat.land (Nat.shiftLeft 1 (Nat.add (cfg.colOff c.val) (r.ht c.val)))
          (Nat.lor cfg.floorMask (Nat.shiftLeft (Nat.xor (Rec.occMask cfg r) (Rec.bMask cfg r)) 1)))
          cfg.nonFirstMask))
      (cfg.wAt1 c.val (r.ht c.val)) = false) :
    let rw := r.push c.val false
    let wW := Nat.xor (Rec.occMask cfg rw) (Rec.bMask cfg rw)
    let exW := Nat.land (Nat.land wW (Nat.lor cfg.floorMask (Nat.shiftLeft wW 1))) cfg.nonFirstMask
    badMasks cfg rw wW exW = false := by
  have hf := g.facts
  unfold badMasks at hbad0 ⊢
  simp only [Bool.or_eq_false_iff] at hbad0 ⊢
  obtain ⟨⟨hvert0, hw0_old⟩, hw1_old⟩ := hbad0
  set w0 := Nat.xor (Rec.occMask cfg r) (Rec.bMask cfg r)
  set ex0 := Nat.land (Nat.land w0 (Nat.lor cfg.floorMask (Nat.shiftLeft w0 1))) cfg.nonFirstMask
  set pos := Nat.add (cfg.colOff c.val) (r.ht c.val)
  set bitI := Nat.shiftLeft 1 pos
  set rw := r.push c.val false
  -- Step 1: `Rec.bMask cfg rw = Rec.bMask cfg r` and `Rec.occMask cfg rw = Rec.occMask cfg r ||| bitI`
  have hb_eq : Rec.bMask cfg rw = Rec.bMask cfg r := by
    rcases fin5_cases' c with rfl | rfl | rfl | rfl | rfl <;> rfl
  have hocc_eq : Rec.occMask cfg rw = Nat.lor (Rec.occMask cfg r) bitI := by
    have hlow_shl : ∀ (s h k : Nat),
        ((lowBits (h + 1)) <<< s).testBit k =
          (((lowBits h) <<< s).testBit k || (1 <<< (s + h)).testBit k) := by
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
    · simp only [rw, bitI, pos, Fin.val_zero, Rec.push, Cfg.colOff, Rec.ht]
      have h0 := hlow_shl 0 r.h0 k
      simp only [Nat.shiftLeft_zero] at h0
      change ((lowBits (r.h0 + 1)) ||| _).testBit k = (((lowBits r.h0) ||| _) ||| (1 <<< (0 + r.h0))).testBit k
      simp only [Nat.testBit_or]; rw [h0]; ac_rfl
    · dsimp only [rw, bitI, pos, Rec.push, Cfg.colOff, Rec.ht]
      have h1 := hlow_shl (17 + (cfg.N - cfg.M)) r.h1 k
      change (_ ||| (((lowBits (r.h1 + 1)) <<< (17 + (cfg.N - cfg.M))) ||| _)).testBit k =
             ((_ ||| (((lowBits r.h1) <<< (17 + (cfg.N - cfg.M))) ||| _)) ||| (1 <<< (17 + (cfg.N - cfg.M) + r.h1))).testBit k
      simp only [Nat.testBit_or]; rw [h1]; ac_rfl
    · dsimp only [rw, bitI, pos, Rec.push, Cfg.colOff, Rec.ht]
      have h2 := hlow_shl 34 r.h2 k
      change (_ ||| (_ ||| (((lowBits (r.h2 + 1)) <<< 34) ||| _))).testBit k =
             ((_ ||| (_ ||| (((lowBits r.h2) <<< 34) ||| _))) ||| (1 <<< (34 + r.h2))).testBit k
      simp only [Nat.testBit_or]; rw [h2]; ac_rfl
    · dsimp only [rw, bitI, pos, Rec.push, Cfg.colOff, Rec.ht]
      have h3 := hlow_shl 51 r.h3 k
      change (_ ||| (_ ||| (_ ||| (((lowBits (r.h3 + 1)) <<< 51) ||| _)))).testBit k =
             ((_ ||| (_ ||| (_ ||| (((lowBits r.h3) <<< 51) ||| _)))) ||| (1 <<< (51 + r.h3))).testBit k
      simp only [Nat.testBit_or]; rw [h3]; ac_rfl
    · dsimp only [rw, bitI, pos, Rec.push, Cfg.colOff, Rec.ht]
      have h4 := hlow_shl 68 r.h4 k
      change (_ ||| (_ ||| (_ ||| (_ ||| ((lowBits (r.h4 + 1)) <<< 68))))).testBit k =
             ((_ ||| (_ ||| (_ ||| (_ ||| ((lowBits r.h4) <<< 68))))) ||| (1 <<< (68 + r.h4))).testBit k
      simp only [Nat.testBit_or]; rw [h4]; ac_rfl
  -- Even simpler: prove `wW = w0 ||| bitI` and `exW = ex0 ||| ((bitI &&& (floorMask ||| (w0 <<< 1))) &&& nonFirstMask)`
  have hbit_not_occ : (Rec.occMask cfg r).testBit pos = false := by
    have hpos_eq : pos = 17 * c.val + (cfg.low c.val + r.ht c.val) := by
      dsimp [pos]; rw [cfg_colOff_eq cfg c.val c.isLt]; omega
    rw [hpos_eq, g.testBit_occMask_vis c (cfg.low c.val + r.ht c.val) (by omega) (by omega)]
    have := (g.vis_occ_iff c (cfg.low c.val + r.ht c.val) (by omega) (by omega)).not.mp (by omega)
    simp [this]
  have hbit_not_b : (Rec.bMask cfg r).testBit pos = false := by
    have hpos_eq : pos = 17 * c.val + (cfg.low c.val + r.ht c.val) := by
      dsimp [pos]; rw [cfg_colOff_eq cfg c.val c.isLt]; omega
    rw [hpos_eq, g.testBit_bMask_vis c (cfg.low c.val + r.ht c.val) (by omega) (by omega)]
    have hge := (g.vis_occ_iff c (cfg.low c.val + r.ht c.val) (by omega) (by omega)).not.mp (by omega)
    rw [stone_none _ _ (by omega)]; rfl
  have hbit_succ_not_w : w0.testBit (pos + 1) = false := by
    -- Either `pos + 1` is still in column `c` at `r.ht c + 1` (unoccupied!), or `pos + 1 = 17*c + 16` (always 0!)
    have hN16 := hf.N_le16; have hMN := hf.M_le_N
    have hpos_eq : pos = 17 * c.val + (cfg.low c.val + r.ht c.val) := by
      dsimp [pos]; rw [cfg_colOff_eq cfg c.val c.isLt]; omega
    by_cases hlt1 : r.ht c.val + 1 < cfg.size c.val
    · have h1 : pos + 1 = 17 * c.val + (cfg.low c.val + r.ht c.val + 1) := by omega
      rw [h1, g.testBit_wMask_vis c (cfg.low c.val + r.ht c.val + 1) (by omega) (by omega)]
      have hge := (g.vis_occ_iff c (cfg.low c.val + r.ht c.val + 1) (by omega) (by omega)).not.mp (by omega)
      rw [stone_none _ _ (by omega)]; rfl
    · -- `r.ht c + 1 = cfg.size c`: bit `17*c + low c + size c` is outside `occMask`!
      have h0 : lowBits r.h0 < 2 ^ 17 := lowBits_lt_pow (by have := g.ht_le_size 0; simp [Cfg.size, Rec.ht] at this; omega)
      have h1 : lowBits r.h1 < 2 ^ (17 - (cfg.N - cfg.M)) :=
        lowBits_lt_pow (by have := g.ht_le_size 1; simp [Cfg.size, Rec.ht] at this; omega)
      have h2 : lowBits r.h2 < 2 ^ 17 := lowBits_lt_pow (by have := g.ht_le_size 2; simp [Cfg.size, Rec.ht] at this; omega)
      have h3 : lowBits r.h3 < 2 ^ 17 := lowBits_lt_pow (by have := g.ht_le_size 3; simp [Cfg.size, Rec.ht] at this; omega)
      have h4 : lowBits r.h4 < 2 ^ 17 := lowBits_lt_pow (by have := g.ht_le_size 4; simp [Cfg.size, Rec.ht] at this; omega)
      have hocc_f : (Rec.occMask cfg r).testBit (pos + 1) = false := by
        have hy17 : cfg.low c.val + r.ht c.val + 1 < 17 := by
          rcases fin5_cases' c with rfl | rfl | rfl | rfl | rfl
          · change 0 + r.h0 + 1 < 17; change r.h0 < 8 at hi_lt; omega
          · change cfg.N - cfg.M + r.h1 + 1 < 17; change r.h1 < cfg.M at hi_lt; omega
          · change 0 + r.h2 + 1 < 17; change r.h2 < cfg.N at hi_lt; omega
          · change 0 + r.h3 + 1 < 17; change r.h3 < cfg.N at hi_lt; omega
          · change 0 + r.h4 + 1 < 17; change r.h4 < cfg.N at hi_lt; omega
        rw [show pos + 1 = 17 * c.val + (cfg.low c.val + r.ht c.val + 1) by omega]
        unfold Rec.occMask
        rw [testBit_pack5 _ _ _ _ _ (Nat.sub cfg.N cfg.M) h0 h1 (by change cfg.N - cfg.M ≤ 17; omega) h2 h3 h4 c _ hy17]
        rcases fin5_cases' c with rfl | rfl | rfl | rfl | rfl
        · change (lowBits r.h0).testBit (0 + r.h0 + 1) = false
          rw [testBit_lowBits]; exact decide_eq_false (by omega)
        · have hlow : cfg.low 1 = cfg.N - cfg.M := rfl
          change (decide (cfg.N - cfg.M ≤ cfg.low 1 + r.h1 + 1) &&
            (lowBits r.h1).testBit (cfg.low 1 + r.h1 + 1 - (cfg.N - cfg.M))) = false
          rw [hlow, testBit_lowBits]; exact Bool.and_eq_false_iff.mpr (Or.inr (decide_eq_false (by omega)))
        · change (lowBits r.h2).testBit (0 + r.h2 + 1) = false
          rw [testBit_lowBits]; exact decide_eq_false (by omega)
        · change (lowBits r.h3).testBit (0 + r.h3 + 1) = false
          rw [testBit_lowBits]; exact decide_eq_false (by omega)
        · change (lowBits r.h4).testBit (0 + r.h4 + 1) = false
          rw [testBit_lowBits]; exact decide_eq_false (by omega)
      have hb_f : (Rec.bMask cfg r).testBit (pos + 1) = false := by
        have hb0 : r.b0 < 2 ^ 17 := g.bm_lt_pow (i := 0) (n := 17) (by omega) (by have := g.ht_le_size 0; change r.h0 ≤ 8 at this; change r.h0 ≤ 17; omega)
        have hb1 : r.b1 < 2 ^ (17 - (cfg.N - cfg.M)) := g.bm_lt_pow (i := 1) (n := 17 - (cfg.N - cfg.M)) (by omega) (by have := g.ht_le_size 1; change r.h1 ≤ cfg.M at this; change r.h1 ≤ 17 - (cfg.N - cfg.M); omega)
        have hb2 : r.b2 < 2 ^ 17 := g.bm_lt_pow (i := 2) (n := 17) (by omega) (by have := g.ht_le_size 2; change r.h2 ≤ cfg.N at this; change r.h2 ≤ 17; omega)
        have hb3 : r.b3 < 2 ^ 17 := g.bm_lt_pow (i := 3) (n := 17) (by omega) (by have := g.ht_le_size 3; change r.h3 ≤ cfg.N at this; change r.h3 ≤ 17; omega)
        have hb4 : r.b4 < 2 ^ 17 := g.bm_lt_pow (i := 4) (n := 17) (by omega) (by have := g.ht_le_size 4; change r.h4 ≤ cfg.N at this; change r.h4 ≤ 17; omega)
        have hy17 : cfg.low c.val + r.ht c.val + 1 < 17 := by
          rcases fin5_cases' c with rfl | rfl | rfl | rfl | rfl
          · change 0 + r.h0 + 1 < 17; change r.h0 < 8 at hi_lt; omega
          · change cfg.N - cfg.M + r.h1 + 1 < 17; change r.h1 < cfg.M at hi_lt; omega
          · change 0 + r.h2 + 1 < 17; change r.h2 < cfg.N at hi_lt; omega
          · change 0 + r.h3 + 1 < 17; change r.h3 < cfg.N at hi_lt; omega
          · change 0 + r.h4 + 1 < 17; change r.h4 < cfg.N at hi_lt; omega
        rw [show pos + 1 = 17 * c.val + (cfg.low c.val + r.ht c.val + 1) by omega]
        unfold Rec.bMask
        rw [testBit_pack5 _ _ _ _ _ (Nat.sub cfg.N cfg.M) hb0 hb1 (by change cfg.N - cfg.M ≤ 17; omega) hb2 hb3 hb4 c _ hy17]
        rcases fin5_cases' c with rfl | rfl | rfl | rfl | rfl
        · change r.b0.testBit (0 + r.h0 + 1) = false
          exact testBit_lt_of_lt_pow (g.b_lt 0 (by omega)) (by change r.h0 ≤ 0 + r.h0 + 1; omega)
        · have hlow : cfg.low 1 = cfg.N - cfg.M := rfl
          have hb1_lt : r.b1 < Nat.shiftLeft 1 r.h1 := g.b_lt 1 (by omega)
          change (decide (cfg.N - cfg.M ≤ cfg.low 1 + r.h1 + 1) &&
            r.b1.testBit (cfg.low 1 + r.h1 + 1 - (cfg.N - cfg.M))) = false
          rw [hlow, testBit_lt_of_lt_pow hb1_lt (by omega : r.h1 ≤ cfg.N - cfg.M + r.h1 + 1 - (cfg.N - cfg.M))]; simp
        · change r.b2.testBit (0 + r.h2 + 1) = false
          exact testBit_lt_of_lt_pow (g.b_lt 2 (by omega)) (by change r.h2 ≤ 0 + r.h2 + 1; omega)
        · change r.b3.testBit (0 + r.h3 + 1) = false
          exact testBit_lt_of_lt_pow (g.b_lt 3 (by omega)) (by change r.h3 ≤ 0 + r.h3 + 1; omega)
        · change r.b4.testBit (0 + r.h4 + 1) = false
          exact testBit_lt_of_lt_pow (g.b_lt 4 (by omega)) (by change r.h4 ≤ 0 + r.h4 + 1; omega)
      change (Rec.occMask cfg r ^^^ Rec.bMask cfg r).testBit (pos + 1) = false
      rw [Nat.testBit_xor, hocc_f, hb_f]; rfl
  have hwW_eq : Nat.xor (Rec.occMask cfg rw) (Rec.bMask cfg rw) = Nat.lor w0 bitI := by
    rw [hocc_eq, hb_eq]
    apply Nat.eq_of_testBit_eq; intro k
    change (((Rec.occMask cfg r ||| bitI) ^^^ Rec.bMask cfg r)).testBit k = ((w0 ||| bitI)).testBit k
    simp only [w0, bitI, Nat.testBit_xor, Nat.testBit_or, testBit_one_shl]
    by_cases hk : pos = k
    · subst hk; simp [hbit_not_occ, hbit_not_b]
    · simp [hk]
  have hexW_eq : Nat.land (Nat.land (Nat.xor (Rec.occMask cfg rw) (Rec.bMask cfg rw))
      (Nat.lor cfg.floorMask (Nat.shiftLeft (Nat.xor (Rec.occMask cfg rw) (Rec.bMask cfg rw)) 1))) cfg.nonFirstMask =
      Nat.lor ex0 (Nat.land (Nat.land bitI (Nat.lor cfg.floorMask (Nat.shiftLeft w0 1))) cfg.nonFirstMask) := by
    rw [hwW_eq]
    apply Nat.eq_of_testBit_eq; intro k
    change ((((w0 ||| bitI) &&& (cfg.floorMask ||| ((w0 ||| bitI) <<< 1))) &&& cfg.nonFirstMask)).testBit k =
      ((((w0 &&& (cfg.floorMask ||| (w0 <<< 1))) &&& cfg.nonFirstMask) ||| ((bitI &&& (cfg.floorMask ||| (w0 <<< 1))) &&& cfg.nonFirstMask))).testBit k
    simp only [bitI, Nat.testBit_and, Nat.testBit_or, Nat.testBit_shiftLeft, testBit_one_shl]
    by_cases hk : pos = k
    · subst hk
      by_cases h1 : 1 ≤ pos
      · have hne : pos ≠ pos - 1 := by omega
        simp only [h1, decide_true, Bool.true_and, decide_eq_false hne, Bool.or_false, Bool.or_true, Bool.true_and]
        cases w0.testBit pos <;> cases cfg.floorMask.testBit pos <;>
          cases w0.testBit (pos - 1) <;> cases cfg.nonFirstMask.testBit pos <;> rfl
      · simp only [h1, decide_false, Bool.false_and, Bool.or_false, Bool.or_true, Bool.true_and]
        cases w0.testBit pos <;> cases cfg.floorMask.testBit pos <;>
          cases cfg.nonFirstMask.testBit pos <;> rfl
    · by_cases hk1 : 1 ≤ k ∧ pos = k - 1
      · have hkeq : k = pos + 1 := by omega
        subst hkeq
        simp [hk, hbit_succ_not_w]
      · by_cases h1 : 1 ≤ k
        · have hne : pos ≠ k - 1 := fun h => hk1 ⟨h1, h⟩
          simp [hk, h1, hne]
        · simp [hk, h1]
  -- Step 2: `hasVertW4 rw = false` (from `hasVertW4 r = false` and `colTop3W (r.bm c) (r.ht c) = false`)
  have hvertW : hasVertW4 rw = false := by
    have step_col : ∀ b h, b < Nat.shiftLeft 1 h → colVertW4 b h = false → colTop3W b h = false →
        colVertW4 b (h + 1) = false := by
      intro b h hblt hv ht3
      unfold colVertW4 at hv ⊢
      by_cases h4 : h + 1 < 4
      · rw [Nat.blt_eq.mpr h4]; rfl
      · have hblt_f : Nat.blt (h + 1) 4 = false := by
          cases h' : Nat.blt (h + 1) 4; rfl; exact absurd (Nat.blt_eq.mp h') h4
        rw [hblt_f]; simp only [Bool.false_eq_true, ↓reduceIte, force_eq, Bool.not_eq_false']
        apply nat_beq_true_of_eq
        apply Nat.eq_of_testBit_eq; intro k
        set ww1 := Nat.xor (lowBits (h + 1)) b
        change (((ww1 &&& (ww1 >>> 1)) &&& ((ww1 >>> 2) &&& (ww1 >>> 3)))).testBit k = (0 : Nat).testBit k
        simp only [Nat.testBit_and, Nat.testBit_shiftRight, Nat.zero_testBit]
        by_contra hne
        have hall : ww1.testBit k = true ∧ ww1.testBit (k + 1) = true ∧
                    ww1.testBit (k + 2) = true ∧ ww1.testBit (k + 3) = true := by
          cases a0 : ww1.testBit k <;> cases a1 : ww1.testBit (1 + k) <;>
          cases a2 : ww1.testBit (2 + k) <;> cases a3 : ww1.testBit (3 + k) <;>
            simp_all [Nat.add_comm]
        have hww1_lt : ∀ j, ww1.testBit j = true → j < h + 1 ∧ b.testBit j = false := by
          intro j hj
          change (lowBits (h + 1) ^^^ b).testBit j = true at hj
          rw [Nat.testBit_xor, testBit_lowBits] at hj
          by_cases hjlt : j < h + 1
          · rw [decide_eq_true hjlt] at hj
            exact ⟨hjlt, by cases h' : b.testBit j <;> simp_all⟩
          · rw [decide_eq_false hjlt, testBit_lt_of_lt_pow hblt (by omega)] at hj; cases hj
        have c0 := hww1_lt k hall.1; have c1 := hww1_lt (k + 1) hall.2.1
        have c2 := hww1_lt (k + 2) hall.2.2.1; have c3 := hww1_lt (k + 3) hall.2.2.2
        by_cases htop : k + 3 = h
        · have ht3' := colTop3W_of_bits (b := b) (h := h) (by omega)
            (by rw [show h - 1 = k + 2 by omega]; exact c2.2)
            (by rw [show h - 2 = k + 1 by omega]; exact c1.2)
            (by rw [show h - 3 = k by omega]; exact c0.2)
          rw [ht3'] at ht3; cases ht3
        · -- `k + 3 < h`: contradicts `colVertW4 b h = false`!
          have hblt0 : Nat.blt h 4 = false := by
            cases h' : Nat.blt h 4; rfl; have := Nat.blt_eq.mp h'; omega
          rw [hblt0] at hv; simp only [Bool.false_eq_true, ↓reduceIte, force_eq, Bool.not_eq_false'] at hv
          have hz := Nat.eq_of_beq_eq_true hv
          have htb := congrArg (fun n => n.testBit k) hz
          set ww0 := Nat.xor (lowBits h) b
          change (((ww0 &&& (ww0 >>> 1)) &&& ((ww0 >>> 2) &&& (ww0 >>> 3)))).testBit k = (0 : Nat).testBit k at htb
          simp only [Nat.testBit_and, Nat.testBit_shiftRight, Nat.zero_testBit] at htb
          have hww0 : ∀ j, j < h → b.testBit j = false → ww0.testBit j = true := by
            intro j hj hb; change (lowBits h ^^^ b).testBit j = true
            rw [Nat.testBit_xor, testBit_lowBits, decide_eq_true hj, hb]; rfl
          rw [show 1 + k = k + 1 by omega, show 2 + k = k + 2 by omega, show 3 + k = k + 3 by omega,
              hww0 k (by omega) c0.2, hww0 (k+1) (by omega) c1.2, hww0 (k+2) (by omega) c2.2, hww0 (k+3) (by omega) c3.2] at htb
          cases htb
    unfold hasVertW4 at hvert0 ⊢
    simp only [Bool.or_eq_false_iff] at hvert0 ⊢
    obtain ⟨⟨⟨⟨v0, v1⟩, v2⟩, v3⟩, v4⟩ := hvert0
    rcases fin5_cases' c with rfl | rfl | rfl | rfl | rfl
    · exact ⟨⟨⟨⟨step_col r.b0 r.h0 (g.b_lt 0 (by omega)) v0 htop3, v1⟩, v2⟩, v3⟩, v4⟩
    · exact ⟨⟨⟨⟨v0, step_col r.b1 r.h1 (g.b_lt 1 (by omega)) v1 htop3⟩, v2⟩, v3⟩, v4⟩
    · exact ⟨⟨⟨⟨v0, v1⟩, step_col r.b2 r.h2 (g.b_lt 2 (by omega)) v2 htop3⟩, v3⟩, v4⟩
    · exact ⟨⟨⟨⟨v0, v1⟩, v2⟩, step_col r.b3 r.h3 (g.b_lt 3 (by omega)) v3 htop3⟩, v4⟩
    · exact ⟨⟨⟨⟨v0, v1⟩, v2⟩, v3⟩, step_col r.b4 r.h4 (g.b_lt 4 (by omega)) v4 htop3⟩
  -- Step 3: `listAnyW0 wW cfg.W0 = false` and `listAnyW1 wW exW cfg.W1 = false`!
  rw [hexW_eq, hwW_eq]
  have hW0_all : listAnyW0 (Nat.lor w0 bitI) cfg.W0 = false := by
    have aux : ∀ L : List Nat, (∀ m ∈ L, m ∈ cfg.W0) → listAnyW0 (Nat.lor w0 bitI) L = false := by
      intro L hsub
      induction L with
      | nil => rfl
      | cons m rest ih =>
        unfold listAnyW0
        have hm := hsub m (List.mem_cons_self ..)
        have hne : Nat.land m (Nat.lor w0 bitI) ≠ m := by
          by_cases htouch : Nat.land m bitI = 0
          · have heq : Nat.land m (Nat.lor w0 bitI) = Nat.land m w0 := by
              apply Nat.eq_of_testBit_eq; intro k
              change (m &&& (w0 ||| bitI)).testBit k = (m &&& w0).testBit k
              rw [Nat.testBit_and, Nat.testBit_or, Nat.testBit_and]
              cases hmk : m.testBit k
              · simp
              · have hbf := testBit_land_eq_zero htouch k hmk; simp [hbf]
            rw [heq]; exact listAnyW0_false_mem hw0_old hm
          · have hmem := hf.wAt0OK c.val c.isLt (r.ht c.val) hi_lt m hm htouch
            exact listAnyW0_false_mem hwAt0 hmem
        have hbf : Nat.beq (Nat.land m (Nat.lor w0 bitI)) m = false := by
          cases h' : Nat.beq (Nat.land m (Nat.lor w0 bitI)) m
          · rfl
          · exact absurd (Nat.eq_of_beq_eq_true h') hne
        rw [hbf]; exact ih (fun x hx => hsub x (List.mem_cons_of_mem _ hx))
    exact aux cfg.W0 (fun _ h => h)
  have hW1_all : listAnyW1 (Nat.lor w0 bitI)
      (Nat.lor ex0 (Nat.land (Nat.land bitI (Nat.lor cfg.floorMask (Nat.shiftLeft w0 1))) cfg.nonFirstMask))
      cfg.W1 = false := by
    set dex := Nat.land (Nat.land bitI (Nat.lor cfg.floorMask (Nat.shiftLeft w0 1))) cfg.nonFirstMask
    have aux : ∀ L : List Nat, (∀ m ∈ L, m ∈ cfg.W1) →
        listAnyW1 (Nat.lor w0 bitI) (Nat.lor ex0 dex) L = false := by
      intro L hsub
      induction L with
      | nil => rfl
      | cons m rest ih =>
        unfold listAnyW1
        have hm := hsub m (List.mem_cons_self ..)
        by_cases hsubw : Nat.land m (Nat.lor w0 bitI) = m
        · rw [nat_beq_true_of_eq hsubw]
          have hzero : Nat.land (Nat.lor ex0 dex) m = 0 := by
            by_cases htouch : Nat.land m bitI = 0
            · have heqW : Nat.land m w0 = m := by
                apply Nat.eq_of_testBit_eq; intro k
                have := congrArg (fun n => n.testBit k) hsubw
                change (m &&& (w0 ||| bitI)).testBit k = m.testBit k at this
                change (m &&& w0).testBit k = m.testBit k
                rw [Nat.testBit_and, Nat.testBit_or] at this
                rw [Nat.testBit_and]
                cases hmk : m.testBit k
                · rfl
                · have hbf := testBit_land_eq_zero htouch k hmk; simp [hmk, hbf] at this ⊢; exact this
              have hz0 := listAnyW1_false_mem hw1_old hm heqW
              apply Nat.eq_of_testBit_eq; intro k
              change ((ex0 ||| dex) &&& m).testBit k = (0 : Nat).testBit k
              rw [Nat.testBit_and, Nat.testBit_or, Nat.zero_testBit]
              cases hmk : m.testBit k
              · simp
              · have hz0' : Nat.land m ex0 = 0 := by change m &&& ex0 = 0; rw [Nat.and_comm]; exact hz0
                have h1 := testBit_land_eq_zero hz0' k hmk
                have h2 : dex.testBit k = false := by
                  change (((bitI &&& (cfg.floorMask ||| (w0 <<< 1))) &&& cfg.nonFirstMask)).testBit k = false
                  rw [Nat.testBit_and, Nat.testBit_and, testBit_land_eq_zero htouch k hmk]; simp
                simp [h1, h2]
            · have hmem := hf.wAt1OK c.val c.isLt (r.ht c.val) hi_lt m hm htouch
              exact listAnyW1_false_mem hwAt1 hmem hsubw
          rw [nat_beq_true_of_eq hzero]; exact ih (fun x hx => hsub x (List.mem_cons_of_mem _ hx))
        · have hbf : Nat.beq (Nat.land m (Nat.lor w0 bitI)) m = false := by
            cases h' : Nat.beq (Nat.land m (Nat.lor w0 bitI)) m
            · rfl
            · exact absurd (Nat.eq_of_beq_eq_true h') hsubw
          rw [hbf]; exact ih (fun x hx => hsub x (List.mem_cons_of_mem _ hx))
    exact aux cfg.W1 (fun _ h => h)
  exact ⟨⟨hvertW, hW0_all⟩, hW1_all⟩

/-! ## Unified danger-coverage bridge (`line_danger_covered`) -/

/-- If `listAllDanger0 b ze cfg.W0 = true` and `listAllDanger1 b exStop ze cfg.W1 = true`,
    then for ANY `(c, row)` with `Exceptional R c row ∨ PotExc H R c row` and ANY non-vertical
    line `(x, y, dy)` passing through `(c, row)`, either:
    - a cell is out of bounds,
    - a cell is already `some .black` on `R`, or
    - some cell `(x + j, y + j * dy)` is a visible cell `(c', yv)` with `ze.testBit (17 * c' + yv) = true`! -/
theorem line_danger_covered (g : BoardGeom cfg D R r)
    (h0e : 8 ≤ (R 0).length → (R 0).length % 2 = 0 ∧ (8 < (R 0).length ∨ stone (R 0) 7 = some .black))
    (hgapTop : cfg.stretch = true → ∀ c : Fin 5, 2 ≤ c.val →
      cfg.K c.val ≤ (R c).length → (R c).length ≤ cfg.K c.val + D →
      stone (R c) ((R c).length - 1) = some .black)
    {ze : Nat}
    (hd0 : listAllDanger0 (Rec.bMask cfg r) ze cfg.W0 = true)
    (hd1 : listAllDanger1 (Rec.bMask cfg r)
      (Nat.land (Nat.land (Nat.lor (Nat.xor (Rec.occMask cfg r) (Rec.bMask cfg r)) (Rec.nextMask cfg r))
        (Nat.lor cfg.floorMask (Nat.shiftLeft (Nat.xor (Rec.occMask cfg r) (Rec.bMask cfg r)) 1)))
        cfg.nonFirstMask)
      ze cfg.W1 = true)
    {c : Fin 5} {row : Nat} (hcell : Exceptional R c row ∨ PotExc (cfg.N + D) R c row)
    {dy : Int} (hdy : dy ∈ ([0, 1, -1] : List Int)) (ia : Fin 4) :
    let x := (c.val : Int) - (ia : Int) * 1
    let y := (row : Int) - (ia : Int) * dy
    (∃ j : Fin 4, cellAtInt (cfg.N + D) R (x + (j : Int) * 1) (y + (j : Int) * dy) = some .black) ∨
    (∃ j : Fin 4, ¬ (0 ≤ x + (j : Int) * 1 ∧ x + (j : Int) * 1 < 5 ∧
                     0 ≤ y + (j : Int) * dy ∧ y + (j : Int) * dy < ((cfg.N + D : Nat) : Int))) ∨
    (∃ j : Fin 4, ∃ cj : Fin 5, ∃ yv : Nat,
      x + (j : Int) * 1 = (cj.val : Int) ∧
      y + (j : Int) * dy = (realRow cfg D cj.val yv : Int) ∧
      cfg.low cj.val ≤ yv ∧ yv < cfg.low cj.val + cfg.size cj.val ∧
      ze.testBit (17 * cj.val + yv) = true) := by
  intro x y
  by_cases hoob : ∃ j : Fin 4, ¬ (0 ≤ x + (j : Int) * 1 ∧ x + (j : Int) * 1 < 5 ∧
      0 ≤ y + (j : Int) * dy ∧ y + (j : Int) * dy < ((cfg.N + D : Nat) : Int))
  · exact Or.inr (Or.inl hoob)
  by_cases hblk : ∃ j : Fin 4, cellAtInt (cfg.N + D) R (x + (j : Int) * 1) (y + (j : Int) * dy) = some .black
  · exact Or.inl hblk
  right; right
  have hin_all : ∀ j : Fin 4, 0 ≤ x + (j : Int) * 1 ∧ x + (j : Int) * 1 < 5 ∧
      0 ≤ y + (j : Int) * dy ∧ y + (j : Int) * dy < ((cfg.N + D : Nat) : Int) := fun j => by
    by_contra h; exact hoob ⟨j, h⟩
  have hnb_all : ∀ j : Fin 4, cellAtInt (cfg.N + D) R (x + (j : Int) * 1) (y + (j : Int) * dy) ≠ some .black :=
    fun j h => hblk ⟨j, h⟩
  have hx01 : x = 0 ∨ x = 1 := by
    have h0 := hin_all 0; have h3 := hin_all 3
    simp only [Fin.val_zero, Nat.cast_zero, zero_mul, add_zero] at h0
    have v3 : ((3 : Fin 4).val : Int) = 3 := rfl; rw [v3] at h3; omega
  set xn := x.toNat
  have hxn_eq : (xn : Int) = x := by rcases hx01 with hx | hx <;> simp [xn, hx]
  have hxn01 : xn = 0 ∨ xn = 1 := by rcases hx01 with hx | hx <;> simp [xn, hx]
  have hin : ∀ j : Fin 4, 0 ≤ y + (j : Int) * dy ∧ y + (j : Int) * dy < ((cfg.N + D : Nat) : Int) :=
    fun j => ⟨(hin_all j).2.2.1, (hin_all j).2.2.2⟩
  have hnb_st : ∀ j : Fin 4,
      stone (R ⟨xn + j.val, by have := j.isLt; omega⟩) (y + (j : Int) * dy).toNat ≠ some .black := by
    intro j hst
    apply hnb_all j
    have hfin := cellAtInt_fin (h := cfg.N + D) R ⟨xn + j.val, by have := j.isLt; omega⟩
      (y + (j : Int) * dy) (hin j).1 (hin j).2
    have hxe : x + (j : Int) * 1 = ((⟨xn + j.val, by have := j.isLt; omega⟩ : Fin 5).val : Int) := by
      simp; omega
    rw [hxe, hfin]; exact hst
  set res := projLineW cfg D xn y dy
  obtain ⟨hm_eq, hmw_eq, he0_eq⟩ := projLineW_unpack cfg D xn y dy
  -- `mayW = true` (since no cell on the line is a fixed Black wall cell!)
  have hmayW : res.2.1 = true := by
    change (projLineW cfg D xn y dy).2.1 = true
    rw [hmw_eq]
    have hmwj : ∀ j : Fin 4, (projCellW cfg D (xn + j.val) (y + (j.val : Int) * dy).toNat).2.1 = true := by
      intro j
      unfold projCellW
      dsimp only
      by_cases hw : (xn + j.val == 1 && decide ((y + (j.val : Int) * dy).toNat < cfg.low 1 + D)) = true
      · rw [if_pos hw]
        simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hw
        obtain ⟨hcol1, hrlt⟩ := hw
        by_contra hne
        have hnot : ¬ ((y + (j.val : Int) * dy).toNat + 1 < cfg.low 1 + D ∧ (y + (j.val : Int) * dy).toNat % 2 = 0) := by
          intro ⟨a, b⟩; apply hne; simp [a, b]
        have hst := g.col1_wall (y + (j.val : Int) * dy).toNat hrlt
        rw [if_neg hnot] at hst
        have hc1 : (⟨xn + j.val, by have := j.isLt; omega⟩ : Fin 5) = 1 := Fin.ext hcol1
        have hnbj := hnb_st j; rw [hc1] at hnbj
        exact hnbj hst
      · rw [if_neg hw]
        split <;> rfl
    have m0 := hmwj 0; have m1 := hmwj 1; have m2 := hmwj 2; have m3 := hmwj 3
    simp only [Fin.val_zero, Fin.val_one, Fin.val_two, Nat.add_zero, Nat.cast_zero, zero_mul, add_zero, Nat.cast_one, one_mul, Nat.cast_ofNat] at m0 m1 m2 m3
    have v3 : (3 : Fin 4).val = 3 := rfl; rw [v3] at m3; simp only [Nat.cast_ofNat] at m3
    dsimp only; simp [m0, m1, m2, m3]
  -- `res.1 &&& b = 0` (since no visible cell on the line is Black!)
  have hmb0 : Nat.land res.1 (Rec.bMask cfg r) = 0 := by
    apply Nat.eq_of_testBit_eq; intro k
    change (res.1 &&& Rec.bMask cfg r).testBit k = (0 : Nat).testBit k
    rw [Nat.testBit_and, Nat.zero_testBit]
    cases hmk : res.1.testBit k
    · rfl
    · obtain ⟨j, hjk⟩ := (testBit_projLineW cfg D xn y dy k).mp hmk
      have hnz : (projCellW cfg D (xn + j.val) (y + (j.val : Int) * dy).toNat).1 ≠ 0 := by
        intro h0; rw [h0, Nat.zero_testBit] at hjk; cases hjk
      obtain ⟨yv, hy0, hy1, hrr, hbm⟩ :=
        (g.projCellW_spec (xn + j.val) (y + (j.val : Int) * dy).toNat
          (by have := j.isLt; omega) (by have := hin j; omega)).2.2.1 hnz
      rw [hbm, testBit_one_shl_op, decide_eq_true_eq] at hjk
      subst hjk
      have htb := g.testBit_bMask_vis ⟨xn + j.val, by have := j.isLt; omega⟩ yv hy0 hy1
      rw [hrr] at htb
      have hnbj := hnb_st j
      rw [htb, decide_eq_false hnbj]; rfl
  -- Show `Nat.land res.1 ze ≠ 0` by checking whether anchor is `(1, 0)` or visible!
  set wm := Nat.xor (Rec.occMask cfg r) (Rec.bMask cfg r)
  set exS := Nat.land (Nat.land (Nat.lor wm (Rec.nextMask cfg r))
    (Nat.lor cfg.floorMask (Nat.shiftLeft wm 1))) cfg.nonFirstMask
  have hca_eq : c = ⟨xn + ia.val, by have := ia.isLt; omega⟩ := by
    apply Fin.ext; dsimp only
    have h1 : (xn : Int) = (c.val : Int) - (ia.val : Int) := by rw [hxn_eq]; simp [x]
    omega
  have hya_eq : y + (ia : Int) * dy = (row : Int) := by dsimp [y]; omega
  have hya_toNat : (y + (ia : Int) * dy).toNat = row := by rw [hya_eq]; exact Int.toNat_natCast row
  have hze_nz : Nat.land res.1 ze ≠ 0 := by
    have hcell_ex : (c = 1 ∧ row = 0) ∨
        (∃ yv, cfg.low c.val ≤ yv ∧ yv < cfg.low c.val + cfg.size c.val ∧
          realRow cfg D c.val yv = row ∧ exS.testBit (17 * c.val + yv) = true ∧
          (row ≤ 7 ∨ 7 + D ≤ row)) := by
      rcases hcell with hE | hP
      · rcases g.exceptional_to_ex hE with h1 | ⟨yv, hy0, hy1, hrr, hex_tb, hanch⟩
        · exact Or.inl h1
        · right; refine ⟨yv, hy0, hy1, hrr, ?_, hanch⟩
          change (((wm ||| Rec.nextMask cfg r) &&& (cfg.floorMask ||| (wm <<< 1))) &&& cfg.nonFirstMask).testBit _ = true
          change ((wm &&& (cfg.floorMask ||| (wm <<< 1))) &&& cfg.nonFirstMask).testBit _ = true at hex_tb
          simp only [Nat.testBit_and, Nat.testBit_or, Bool.and_eq_true, Bool.or_eq_true] at hex_tb ⊢
          exact ⟨⟨Or.inl hex_tb.1.1, hex_tb.1.2⟩, hex_tb.2⟩
      · exact Or.inr (g.potExc_to_ex h0e hgapTop hP)
    rcases hcell_ex with ⟨hc1, hrow0⟩ | ⟨yv, hy0, hy1, hrr, hex_tb, hanch_r⟩
    · have he0_true : res.2.2 = true := by
        have heia : (projCellW cfg D (xn + ia.val) (y + (ia.val : Int) * dy).toNat).2.2 = true := by
          have := (g.projCellW_spec (xn + ia.val) (y + (ia.val : Int) * dy).toNat
            (by have := ia.isLt; omega) (by have := hin ia; omega)).2.1
          rw [this]; refine ⟨?_, by rw [hya_toNat]; exact hrow0⟩
          have : c.val = 1 := by rw [hc1]; rfl
          rw [hca_eq] at this; exact this
        change (projLineW cfg D xn y dy).2.2 = true
        rw [he0_eq]; fin_cases ia <;> simp_all
      have hanch : (∃ ja : Fin 4, y + (ja : Int) * dy ≤ 7) ∨
          (∃ ja : Fin 4, ((7 + D : Nat) : Int) ≤ y + (ja : Int) * dy) :=
        Or.inl ⟨ia, by omega⟩
      have hm_nz : res.1 ≠ 0 := by
        have hia_val : xn + ia.val = 1 := by
          have : c.val = 1 := by rw [hc1]; rfl
          rw [hca_eq] at this; exact this
        let j2 : Fin 4 := ⟨2 - xn, by omega⟩
        have hj2_col : xn + j2.val = 2 := by dsimp [j2]; omega
        have hdy_cases : dy = 0 ∨ dy = 1 ∨ dy = -1 := by
          simp only [List.mem_cons, List.mem_nil_iff, or_false] at hdy; exact hdy
        have hr2_le1 : (y + (j2.val : Int) * dy).toNat ≤ 1 := by
          have h1 : y + (ia.val : Int) * dy = 0 := by omega
          have h2 := (hin j2).1
          rcases hdy_cases with rfl | rfl | rfl <;> simp at h1 h2 ⊢ <;> (try dsimp [j2]) <;> omega
        have hN12 := g.facts.N_ge12
        have hrr2 : realRow cfg D 2 (y + (j2.val : Int) * dy).toNat = (y + (j2.val : Int) * dy).toNat := by
          unfold realRow Cfg.K; cases cfg.stretch <;> simp <;> omega
        have hbm2 := ((g.projCellW_spec (xn + j2.val) (y + (j2.val : Int) * dy).toNat
          (by omega) (by have := hin j2; omega)).2.2.2 (y + (j2.val : Int) * dy).toNat
          (by rw [hj2_col]; change 0 ≤ _; omega) (by rw [hj2_col]; change _ < 0 + cfg.N; omega) (by rw [hj2_col]; exact hrr2)).1
        intro h0
        have htb := (testBit_projLineW cfg D xn y dy (17 * (xn + j2.val) + (y + (j2.val : Int) * dy).toNat)).mpr
          ⟨j2, by rw [hbm2, testBit_one_shl_op]; simp⟩
        change res.1.testBit _ = true at htb
        rw [h0, Nat.zero_testBit] at htb; cases htb
      have hmem := (projLineW_in_W g.hspec g.hDe g.hDfix hxn01 hdy hin hanch hmayW hm_nz).1 he0_true
      exact listAllDanger0_true_mem hd0 hmem hmb0
    · have hca_val : xn + ia.val = c.val := by rw [hca_eq]
      have hbm_a := ((g.projCellW_spec (xn + ia.val) (y + (ia.val : Int) * dy).toNat
        (by have := ia.isLt; omega) (by have := hin ia; omega)).2.2.2 yv
        (by rw [hca_val]; exact hy0) (by rw [hca_val]; exact hy1) (by rw [hca_val, hya_toNat]; exact hrr)).1
      have hres_tb : res.1.testBit (17 * c.val + yv) = true := by
        apply (testBit_projLineW cfg D xn y dy (17 * c.val + yv)).mpr
        refine ⟨ia, ?_⟩
        rw [hbm_a, testBit_one_shl_op, decide_eq_true_eq, hca_val]
      have hm_nz : res.1 ≠ 0 := by intro h0; rw [h0, Nat.zero_testBit] at hres_tb; cases hres_tb
      have hanch : (∃ ja : Fin 4, y + (ja : Int) * dy ≤ 7) ∨
          (∃ ja : Fin 4, ((7 + D : Nat) : Int) ≤ y + (ja : Int) * dy) := by
        rcases hanch_r with h1 | h2
        · exact Or.inl ⟨ia, by omega⟩
        · exact Or.inr ⟨ia, by omega⟩
      have hmem := projLineW_in_W g.hspec g.hDe g.hDfix hxn01 hdy hin hanch hmayW hm_nz
      cases he0 : res.2.2
      · have hex_nz : Nat.land exS res.1 ≠ 0 := by
          intro h0; have hf := testBit_land_eq_zero h0 (17 * c.val + yv) hex_tb
          rw [hres_tb] at hf; cases hf
        exact listAllDanger1_true_mem hd1 (hmem.2 he0) hmb0 hex_nz
      · exact listAllDanger0_true_mem hd0 (hmem.1 he0) hmb0
  -- Extract the witness bit `k` from `Nat.land res.1 ze ≠ 0`!
  obtain ⟨k, hmk, hzek⟩ := exists_testBit_of_land_ne_zero hze_nz
  obtain ⟨j, hjk⟩ := (testBit_projLineW cfg D xn y dy k).mp hmk
  have hnzj : (projCellW cfg D (xn + j.val) (y + (j.val : Int) * dy).toNat).1 ≠ 0 := by
    intro h0; rw [h0, Nat.zero_testBit] at hjk; cases hjk
  obtain ⟨yv, hy0, hy1, hrr, hbm⟩ :=
    (g.projCellW_spec (xn + j.val) (y + (j.val : Int) * dy).toNat
      (by have := j.isLt; omega) (by have := hin j; omega)).2.2.1 hnzj
  rw [hbm, testBit_one_shl_op, decide_eq_true_eq] at hjk
  subst hjk
  refine ⟨j, ⟨xn + j.val, by have := j.isLt; omega⟩, yv, ?_, ?_, hy0, hy1, hzek⟩
  · simp; omega
  · change y + (j.val : Int) * dy = (realRow cfg D (xn + j.val) yv : Int)
    rw [hrr, Int.toNat_of_nonneg (hin j).1]

end BoardGeom
end C4W5.Compact.SG5Zero
