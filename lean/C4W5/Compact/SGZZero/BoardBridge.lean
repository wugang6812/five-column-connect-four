import C4W5.Compact.SGZZero.Geometry

/-!
# `SGZZero` Board Bridge (`BoardGeom`)

Connects real 5-column boards `R : Board 5` of any even height `H ≥ Z + 2` (`Z = cfg.N + D`, `D` even)
to projected `SGZZero` records `r : Rec` (with high-zone parity `tags` on cols 1..4).
-/

namespace C4W5.Compact.SGZZero
open Connect4 (Player opponent)
open Connect4.NarrowBoards
open C4W5

set_option linter.deprecated false

theorem fin5_cases' (c : Fin 5) : c = 0 ∨ c = 1 ∨ c = 2 ∨ c = 3 ∨ c = 4 := by
  rcases c with ⟨v, hv⟩
  match v with
  | 0 => exact Or.inl rfl
  | 1 => exact Or.inr (Or.inl rfl)
  | 2 => exact Or.inr (Or.inr (Or.inl rfl))
  | 3 => exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
  | 4 => exact Or.inr (Or.inr (Or.inr (Or.inr rfl)))
  | _ + 5 => omega

/-! ## Spec projection helpers -/

structure CfgFacts (cfg : Cfg) : Prop where
  nEq : if cfg.stretch then cfg.N = 16 else cfg.N = 14
  nTLEq : cfg.nTL = cfg.TL.length
  nBEq : cfg.nB = cfg.B.length
  allEq : cfg.allMask = (1 <<< 85) - 1
  floorEq : cfg.floorMask = ((1 <<< 0) ||| (1 <<< 34) ||| (1 <<< 51) ||| (1 <<< 68))
  nonFirstEq : cfg.nonFirstMask = (cfg.allMask ^^^ (if cfg.stretch then ((1 <<< 41) ||| (1 <<< 59) ||| (1 <<< 75)) else 0))
  cellsEq : ∀ i < 5, cfg.cellsM i = mkCellsMask cfg i
  evenEq : ∀ i < 5, cfg.evenM i = mkEvenMask cfg i
  oddEq : ∀ i < 5, cfg.oddM i = (cfg.cellsM i ^^^ cfg.evenM i)
  wAt0OK : ∀ i < 5, ∀ h < cfg.size i, ∀ m ∈ cfg.W0,
    Nat.land m (1 <<< (cfg.colOff i + h)) ≠ 0 → m ∈ cfg.wAt0 i h
  wAt1OK : ∀ i < 5, ∀ h < cfg.size i, ∀ m ∈ cfg.W1,
    Nat.land m (1 <<< (cfg.colOff i + h)) ≠ 0 → m ∈ cfg.wAt1 i h
  tlOK : ∀ e ∈ cfg.TL, checkTLEntry cfg e = true
  bOK : ∀ m ∈ cfg.B, (∃ e ∈ cfg.TL, e.1 = m) ∨ m ∈ validVertBMasks cfg

theorem cfgFacts_of_spec {cfg : Cfg} (hspec : checkCfgSpec cfg = true) : CfgFacts cfg := by
  unfold checkCfgSpec at hspec
  simp only [Bool.and_eq_true] at hspec
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, _⟩, h10⟩, h11⟩ := hspec
  have hi5 : ∀ i < 5, i ∈ ([0, 1, 2, 3, 4] : List Nat) := fun i hi => by
    match i with | 0 | 1 | 2 | 3 | 4 => decide | _ + 5 => omega
  refine
    { nEq := by cases hst : cfg.stretch <;> simp [hst, beq_iff_eq] at h1 ⊢ <;> exact h1
      nTLEq := beq_iff_eq.mp h2
      nBEq := beq_iff_eq.mp h3
      allEq := beq_iff_eq.mp h4
      floorEq := beq_iff_eq.mp h5
      nonFirstEq := beq_iff_eq.mp h6
      cellsEq := fun i hi => by
        have hm := List.all_eq_true.mp h7 i (hi5 i hi)
        simp only [Bool.and_eq_true, beq_iff_eq] at hm; exact hm.1.1
      evenEq := fun i hi => by
        have hm := List.all_eq_true.mp h7 i (hi5 i hi)
        simp only [Bool.and_eq_true, beq_iff_eq] at hm; exact hm.1.2
      oddEq := fun i hi => by
        have hm := List.all_eq_true.mp h7 i (hi5 i hi)
        simp only [Bool.and_eq_true, beq_iff_eq] at hm; exact hm.2
      wAt0OK := fun i hi h hh m hm hnz => by
        have h8i := List.all_eq_true.mp h8 i (hi5 i hi)
        have h8h := List.all_eq_true.mp h8i h (List.mem_range.mpr hh)
        simp only [Bool.and_eq_true] at h8h
        have h8m := List.all_eq_true.mp h8h.1 m hm
        simp only [Bool.or_eq_true, beq_iff_eq] at h8m
        rcases h8m with h0 | hmem
        · exact absurd h0 hnz
        · exact List.contains_iff_mem.mp hmem
      wAt1OK := fun i hi h hh m hm hnz => by
        have h8i := List.all_eq_true.mp h8 i (hi5 i hi)
        have h8h := List.all_eq_true.mp h8i h (List.mem_range.mpr hh)
        simp only [Bool.and_eq_true] at h8h
        have h8m := List.all_eq_true.mp h8h.2 m hm
        simp only [Bool.or_eq_true, beq_iff_eq] at h8m
        rcases h8m with h0 | hmem
        · exact absurd h0 hnz
        · exact List.contains_iff_mem.mp hmem
      tlOK := fun e he => List.all_eq_true.mp h10 e he
      bOK := fun m hm => by
        have h11m := List.all_eq_true.mp h11 m hm
        simp only [Bool.or_eq_true, List.contains_iff_mem, List.mem_map] at h11m
        exact h11m }

theorem testBit_one_shl_op (p k : Nat) : (1 <<< p).testBit k = decide (p = k) :=
  testBit_one_shl p k

theorem CfgFacts.nEven {cfg : Cfg} (hf : CfgFacts cfg) : cfg.N % 2 = 0 := by
  have hN := hf.nEq; cases hst : cfg.stretch <;> rw [hst] at hN <;> simp at hN <;> omega

theorem CfgFacts.N_ge14 {cfg : Cfg} (hf : CfgFacts cfg) : 14 ≤ cfg.N := by
  have hN := hf.nEq; cases hst : cfg.stretch <;> rw [hst] at hN <;> simp at hN <;> omega

theorem CfgFacts.N_le16 {cfg : Cfg} (hf : CfgFacts cfg) : cfg.N ≤ 16 := by
  have hN := hf.nEq; cases hst : cfg.stretch <;> rw [hst] at hN <;> simp at hN <;> omega

theorem CfgFacts.low1_ge11 {cfg : Cfg} (hf : CfgFacts cfg) : 11 ≤ cfg.low 1 := by
  rw [cfg_low_1]; have := hf.N_ge14; omega

theorem foldl_or_shl_testBit (f : Nat → Nat) (p : Nat → Bool) (n init k : Nat) :
    ((List.range n).foldl (fun acc h => if p h then acc ||| (1 <<< f h) else acc) init).testBit k =
      (init.testBit k || decide (∃ h < n, p h = true ∧ f h = k)) := by
  induction n generalizing init with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
    by_cases hp : p n = true
    · simp only [hp, ite_true, Nat.testBit_or, ih, testBit_one_shl_op]
      cases init.testBit k
      · simp only [Bool.false_or]
        by_cases h1 : ∃ h < n, p h = true ∧ f h = k
        · obtain ⟨h, hh, hph, hfh⟩ := h1
          rw [decide_eq_true ⟨h, hh, hph, hfh⟩, Bool.true_or, decide_eq_true ⟨h, by omega, hph, hfh⟩]
        · rw [decide_eq_false h1, Bool.false_or]
          by_cases h2 : f n = k
          · rw [decide_eq_true h2, decide_eq_true ⟨n, by omega, hp, h2⟩]
          · rw [decide_eq_false h2, decide_eq_false]
            rintro ⟨h, hh, hph, hfh⟩
            by_cases hlt : h < n
            · exact h1 ⟨h, hlt, hph, hfh⟩
            · have : h = n := by omega
              subst this; exact h2 hfh
      · simp
    · have hpf : p n = false := by cases h' : p n <;> simp_all
      simp only [hpf, Bool.false_eq_true, ite_false, ih]
      congr 1; simp only [decide_eq_decide]
      constructor
      · rintro ⟨h, hh, hph, hfh⟩; exact ⟨h, by omega, hph, hfh⟩
      · rintro ⟨h, hh, hph, hfh⟩
        have hne : h ≠ n := fun hEq => by subst hEq; rw [hpf] at hph; cases hph
        exact ⟨h, by omega, hph, hfh⟩

theorem testBit_mkCellsMask (cfg : Cfg) (i k : Nat) :
    (mkCellsMask cfg i).testBit k = decide (∃ h < cfg.size i, 17 * i + cfg.low i + h = k) := by
  unfold mkCellsMask
  have h := foldl_or_shl_testBit (fun h => 17 * i + cfg.low i + h) (fun _ => true) (cfg.size i) 0 k
  simpa using h

theorem testBit_mkEvenMask (cfg : Cfg) (i k : Nat) :
    (mkEvenMask cfg i).testBit k =
      decide (∃ h < cfg.size i, (cfg.low i + h) % 2 = 0 ∧ 17 * i + cfg.low i + h = k) := by
  unfold mkEvenMask
  have h := foldl_or_shl_testBit (fun h => 17 * i + (cfg.low i + h))
    (fun h => (cfg.low i + h) % 2 == 0) (cfg.size i) 0 k
  simpa [beq_iff_eq, Nat.add_assoc] using h

/-! ## Visible cell coordinate mapping -/

def realRow (cfg : Cfg) (D i y : Nat) : Nat :=
  if i == 1 || (cfg.stretch && 2 ≤ i && cfg.K i ≤ y) then y + D else y

theorem realRow_mod2 (cfg : Cfg) {D : Nat} (hDe : D % 2 = 0) (i y : Nat) :
    realRow cfg D i y % 2 = y % 2 := by
  unfold realRow; split <;> omega

theorem realRow_lt_Z {cfg : Cfg} (hf : CfgFacts cfg) (D i y : Nat)
    (hi : i < 5) (hy : cfg.low i ≤ y) (hylt : y < cfg.low i + cfg.size i) :
    realRow cfg D i y < cfg.N + D := by
  have hN14 := hf.N_ge14
  match i with
  | 0 =>
    have h1 : cfg.low 0 = 0 := rfl; have h2 : cfg.size 0 = 6 := rfl
    rw [h1, h2] at hylt; unfold realRow; simp; omega
  | 1 =>
    have h1 : cfg.low 1 = cfg.N - 3 := rfl; have h2 : cfg.size 1 = 3 := rfl
    rw [h1, h2] at hylt; unfold realRow; simp; omega
  | 2 =>
    have h1 : cfg.low 2 = 0 := rfl; have h2 : cfg.size 2 = cfg.N := rfl
    rw [h1, h2] at hylt; unfold realRow; simp; split <;> omega
  | 3 =>
    have h1 : cfg.low 3 = 0 := rfl; have h2 : cfg.size 3 = cfg.N := rfl
    rw [h1, h2] at hylt; unfold realRow; simp; split <;> omega
  | 4 =>
    have h1 : cfg.low 4 = 0 := rfl; have h2 : cfg.size 4 = cfg.N := rfl
    rw [h1, h2] at hylt; unfold realRow; simp; split <;> omega
  | _ + 5 => omega

theorem realRow_mono {cfg : Cfg} (D i y1 y2 : Nat) (h : y1 ≤ y2) :
    realRow cfg D i y1 ≤ realRow cfg D i y2 := by
  unfold realRow
  split <;> split <;> try omega
  · next h1 h2 =>
    simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h1 h2
    rcases h1 with rfl | ⟨⟨hst, hi⟩, hK⟩
    · exact absurd (Or.inl rfl) h2
    · exact absurd (Or.inr ⟨⟨hst, hi⟩, by omega⟩) h2

theorem realRow_strict_mono {cfg : Cfg} (D i y1 y2 : Nat) (h : y1 < y2) :
    realRow cfg D i y1 < realRow cfg D i y2 := by
  unfold realRow
  split <;> split <;> try omega
  · next h1 h2 =>
    simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h1 h2
    rcases h1 with rfl | ⟨⟨hst, hi⟩, hK⟩
    · exact absurd (Or.inl rfl) h2
    · exact absurd (Or.inr ⟨⟨hst, hi⟩, by omega⟩) h2

theorem cfg_colOff_eq (cfg : Cfg) (i : Nat) (hi : i < 5) :
    cfg.colOff i = 17 * i + cfg.low i := by
  unfold Cfg.colOff Cfg.low
  match i with
  | 0 | 1 | 2 | 3 | 4 => simp [Nat.add_comm]
  | _ + 5 => omega

theorem vis_y_lt_17 {cfg : Cfg} (hf : CfgFacts cfg) (c : Fin 5) (y : Nat)
    (hy1 : y < cfg.low c.val + cfg.size c.val) : y < 17 := by
  have hN16 := hf.N_le16
  have hN14 := hf.N_ge14
  rcases fin5_cases' c with rfl | rfl | rfl | rfl | rfl
  · have h1 : cfg.low 0 = 0 := rfl; have h2 : cfg.size 0 = 6 := rfl
    change y < cfg.low 0 + cfg.size 0 at hy1; rw [h1, h2] at hy1; omega
  · have h1 : cfg.low 1 = cfg.N - 3 := rfl; have h2 : cfg.size 1 = 3 := rfl
    change y < cfg.low 1 + cfg.size 1 at hy1; rw [h1, h2] at hy1; omega
  · have h1 : cfg.low 2 = 0 := rfl; have h2 : cfg.size 2 = cfg.N := rfl
    change y < cfg.low 2 + cfg.size 2 at hy1; rw [h1, h2] at hy1; omega
  · have h1 : cfg.low 3 = 0 := rfl; have h2 : cfg.size 3 = cfg.N := rfl
    change y < cfg.low 3 + cfg.size 3 at hy1; rw [h1, h2] at hy1; omega
  · have h1 : cfg.low 4 = 0 := rfl; have h2 : cfg.size 4 = cfg.N := rfl
    change y < cfg.low 4 + cfg.size 4 at hy1; rw [h1, h2] at hy1; omega

/-! ## `BoardGeom`: correspondence between real board `R` (height `H ≥ Z + 2`) and projected `Rec` -/

structure BoardGeom (cfg : Cfg) (D H : Nat) (R : Board 5) (r : Rec) : Prop where
  hspec : checkCfgSpec cfg = true
  hDe : D % 2 = 0
  hDfix : cfg.stretch = false → D = 0
  hHe : H % 2 = 0
  hZH : cfg.N + D + 2 ≤ H
  valid : Valid H R
  col0_h : r.h0 = min 6 (R 0).length
  col0_vis : ∀ y < r.h0, stone (R 0) y = some (if r.b0.testBit y then .black else .white)
  col0_5_black : 6 < (R 0).length → stone (R 0) 5 = some .black
  col0_hi : ∀ y, 6 ≤ y → y < (R 0).length → stone (R 0) y = some (if y % 2 = 0 then .white else .black)
  col1_ge : cfg.low 1 + D ≤ (R 1).length
  col1_wall : ∀ y < cfg.low 1 + D,
    stone (R 1) y = some (if y + 1 < cfg.low 1 + D ∧ y % 2 = 0 then .white else .black)
  col1_h : r.h1 = min 3 ((R 1).length - (cfg.low 1 + D))
  col1_vis : ∀ y < r.h1,
    stone (R 1) (cfg.low 1 + D + y) = some (if r.b1.testBit y then .black else .white)
  col234_fix : cfg.stretch = false → ∀ c : Fin 5, 2 ≤ c.val →
    r.ht c.val = min cfg.N (R c).length ∧ r.q.testBit c.val = false ∧ r.d.testBit c.val = false ∧
    ∀ y < r.ht c.val, stone (R c) y = some (if (r.bm c.val).testBit y then .black else .white)
  col234_lo : cfg.stretch = true → ∀ c : Fin 5, 2 ≤ c.val → (R c).length < cfg.K c.val →
    r.ht c.val = (R c).length ∧ r.q.testBit c.val = false ∧ r.d.testBit c.val = false
  col234_gap : cfg.stretch = true → ∀ c : Fin 5, 2 ≤ c.val →
    cfg.K c.val ≤ (R c).length → (R c).length ≤ cfg.K c.val + D →
    r.ht c.val = cfg.K c.val ∧ r.q.testBit c.val = decide (((R c).length - cfg.K c.val) % 2 = 1)
  col234_hi : cfg.stretch = true → ∀ c : Fin 5, 2 ≤ c.val → cfg.K c.val + D < (R c).length →
    r.ht c.val = min cfg.N ((R c).length - D) ∧ r.q.testBit c.val = false
  col234_vis_lo : cfg.stretch = true → ∀ c : Fin 5, 2 ≤ c.val → ∀ y < min (r.ht c.val) (cfg.K c.val),
    stone (R c) y = some (if (r.bm c.val).testBit y then .black else .white)
  col234_vis_hi : cfg.stretch = true → ∀ c : Fin 5, 2 ≤ c.val → ∀ y, cfg.K c.val ≤ y → y < r.ht c.val →
    stone (R c) (y + D) = some (if (r.bm c.val).testBit y then .black else .white)
  gap_no_exc : cfg.stretch = true → ∀ c : Fin 5, 2 ≤ c.val → ∀ y, cfg.K c.val ≤ y → y ≤ cfg.K c.val + D →
    stone (R c) y = some .white → stone (R c) (y - 1) = some .black
  d_inv : cfg.stretch = true → ∀ c : Fin 5, (c.val = 2 ∨ c.val = 4) → r.d.testBit c.val = false →
    ∀ y, cfg.K c.val ≤ y → y < cfg.K c.val + D → y % 2 = 0 → y < (R c).length →
    stone (R c) y = some .black
  tags_0 : r.tags.testBit 0 = false
  tags_hi : ∀ c : Fin 5, 1 ≤ c.val →
    r.tags.testBit c.val = decide (cfg.N + D < (R c).length ∧ (R c).length % 2 = 1)
  b_lt : ∀ i < 5, r.bm i < Nat.shiftLeft 1 (r.ht i)
  q_mask : ∀ i, r.q.testBit i = true → i = 2 ∨ i = 3 ∨ i = 4
  d_mask : ∀ i, r.d.testBit i = true → i = 2 ∨ i = 4
  tags_mask : ∀ i, r.tags.testBit i = true → i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4

namespace BoardGeom

variable {cfg : Cfg} {D H : Nat} {R : Board 5} {r : Rec}

theorem facts (g : BoardGeom cfg D H R r) : CfgFacts cfg := cfgFacts_of_spec g.hspec

theorem ht_le_size (g : BoardGeom cfg D H R r) (c : Fin 5) : r.ht c.val ≤ cfg.size c.val := by
  have hf := g.facts
  have hN14 := hf.N_ge14
  have h234 : ∀ (c : Fin 5), 2 ≤ c.val → r.ht c.val ≤ cfg.N := by
    intro c hc
    cases hst : cfg.stretch
    · rw [(g.col234_fix hst c hc).1]; omega
    · have hK8 : cfg.K c.val ≤ 8 := by
        rcases fin5_cases' c with rfl | rfl | rfl | rfl | rfl <;> unfold Cfg.K <;> simp [hst] at hc ⊢
      by_cases h1 : (R c).length < cfg.K c.val
      · rw [(g.col234_lo hst c hc h1).1]; omega
      · by_cases h2 : (R c).length ≤ cfg.K c.val + D
        · rw [(g.col234_gap hst c hc (by omega) h2).1]; omega
        · rw [(g.col234_hi hst c hc (by omega)).1]; omega
  rcases fin5_cases' c with rfl | rfl | rfl | rfl | rfl
  · show r.h0 ≤ 6; rw [g.col0_h]; omega
  · show r.h1 ≤ 3; rw [g.col1_h]; omega
  · exact h234 2 (by decide)
  · exact h234 3 (by decide)
  · exact h234 4 (by decide)

theorem vis_occ_iff (g : BoardGeom cfg D H R r) (c : Fin 5) (y : Nat)
    (hy0 : cfg.low c.val ≤ y) (hy1 : y < cfg.low c.val + cfg.size c.val) :
    y - cfg.low c.val < r.ht c.val ↔ realRow cfg D c.val y < (R c).length := by
  have hf := g.facts
  have hN14 := hf.N_ge14
  have h234 : ∀ (c : Fin 5), 2 ≤ c.val → y < cfg.N →
      (y < r.ht c.val ↔ realRow cfg D c.val y < (R c).length) := by
    intro c hc hyN
    cases hst : cfg.stretch
    · have hD0 := g.hDfix hst; subst hD0
      have hrr : realRow cfg 0 c.val y = y := by
        unfold realRow; simp [hst, show c.val ≠ 1 by omega]
      rw [hrr, (g.col234_fix hst c hc).1]; omega
    · by_cases hyK : y < cfg.K c.val
      · have hrr : realRow cfg D c.val y = y := by
          unfold realRow; simp [hst, show c.val ≠ 1 by omega, show ¬ cfg.K c.val ≤ y by omega]
        rw [hrr]
        by_cases h1 : (R c).length < cfg.K c.val
        · rw [(g.col234_lo hst c hc h1).1]
        · by_cases h2 : (R c).length ≤ cfg.K c.val + D
          · rw [(g.col234_gap hst c hc (by omega) h2).1]; omega
          · rw [(g.col234_hi hst c hc (by omega)).1]
            have hK8 : cfg.K c.val ≤ 8 := by
              rcases fin5_cases' c with rfl | rfl | rfl | rfl | rfl <;> unfold Cfg.K <;> simp [hst] at hc ⊢
            omega
      · have hrr : realRow cfg D c.val y = y + D := by
          unfold realRow; simp [hst, hc, show cfg.K c.val ≤ y by omega]
        rw [hrr]
        by_cases h1 : (R c).length < cfg.K c.val
        · rw [(g.col234_lo hst c hc h1).1]; omega
        · by_cases h2 : (R c).length ≤ cfg.K c.val + D
          · rw [(g.col234_gap hst c hc (by omega) h2).1]; omega
          · rw [(g.col234_hi hst c hc (by omega)).1]; omega
  rcases fin5_cases' c with rfl | rfl | rfl | rfl | rfl
  · have hrr : realRow cfg D 0 y = y := by unfold realRow; simp
    have hy6 : y < 6 := by
      have h1 : cfg.low 0 = 0 := rfl; have h2 : cfg.size 0 = 6 := rfl
      change y < cfg.low 0 + cfg.size 0 at hy1; rw [h1, h2] at hy1; omega
    change y - 0 < r.h0 ↔ realRow cfg D 0 y < (R 0).length
    rw [hrr, Nat.sub_zero, g.col0_h]; omega
  · have hrr : realRow cfg D 1 y = y + D := by unfold realRow; simp
    have hlow1 : cfg.low 1 = cfg.N - 3 := rfl
    have hsz1 : cfg.size 1 = 3 := rfl
    change cfg.low 1 ≤ y at hy0
    change y < cfg.low 1 + cfg.size 1 at hy1
    change y - cfg.low 1 < r.h1 ↔ realRow cfg D 1 y < (R 1).length
    rw [hrr, g.col1_h]; have := g.col1_ge; omega
  · exact h234 2 (by decide) (by change y < 0 + cfg.N at hy1; omega)
  · exact h234 3 (by decide) (by change y < 0 + cfg.N at hy1; omega)
  · exact h234 4 (by decide) (by change y < 0 + cfg.N at hy1; omega)

theorem vis_stone (g : BoardGeom cfg D H R r) (c : Fin 5) (y : Nat)
    (hy0 : cfg.low c.val ≤ y) (hy1 : y < cfg.low c.val + cfg.size c.val)
    (hocc : y - cfg.low c.val < r.ht c.val) :
    stone (R c) (realRow cfg D c.val y) =
      some (if (r.bm c.val).testBit (y - cfg.low c.val) then .black else .white) := by
  have h234 : ∀ (c : Fin 5), 2 ≤ c.val → y < r.ht c.val →
      stone (R c) (realRow cfg D c.val y) =
        some (if (r.bm c.val).testBit y then .black else .white) := by
    intro c hc hocc'
    cases hst : cfg.stretch
    · have hD0 := g.hDfix hst; subst hD0
      have hrr : realRow cfg 0 c.val y = y := by
        unfold realRow; simp [hst, show c.val ≠ 1 by omega]
      rw [hrr]; exact (g.col234_fix hst c hc).2.2.2 y hocc'
    · by_cases hyK : y < cfg.K c.val
      · have hrr : realRow cfg D c.val y = y := by
          unfold realRow; simp [hst, show c.val ≠ 1 by omega, show ¬ cfg.K c.val ≤ y by omega]
        rw [hrr]; exact g.col234_vis_lo hst c hc y (by omega)
      · have hrr : realRow cfg D c.val y = y + D := by
          unfold realRow; simp [hst, hc, show cfg.K c.val ≤ y by omega]
        rw [hrr]; exact g.col234_vis_hi hst c hc y (by omega) hocc'
  rcases fin5_cases' c with rfl | rfl | rfl | rfl | rfl
  · have hrr : realRow cfg D 0 y = y := by unfold realRow; simp
    change stone (R 0) (realRow cfg D 0 y) = _
    rw [hrr]; exact g.col0_vis y hocc
  · have hrr : realRow cfg D 1 y = cfg.low 1 + D + (y - cfg.low 1) := by
      change cfg.low 1 ≤ y at hy0
      unfold realRow; simp; omega
    change stone (R 1) (realRow cfg D 1 y) = _
    rw [hrr]; exact g.col1_vis (y - cfg.low 1) hocc
  · exact h234 2 (by decide) hocc
  · exact h234 3 (by decide) hocc
  · exact h234 4 (by decide) hocc

theorem testBit_pack5 (a0 a1 a2 a3 a4 : Nat) (off1 : Nat)
    (h0 : a0 < 2 ^ 17) (h1 : a1 < 2 ^ (17 - off1)) (hoff1 : off1 ≤ 17)
    (h2 : a2 < 2 ^ 17) (h3 : a3 < 2 ^ 17) (h4 : a4 < 2 ^ 17)
    (c : Fin 5) (y : Nat) (hy : y < 17) :
    (Nat.lor a0 (Nat.lor (Nat.shiftLeft a1 (Nat.add 17 off1))
      (Nat.lor (Nat.shiftLeft a2 34) (Nat.lor (Nat.shiftLeft a3 51) (Nat.shiftLeft a4 68))))).testBit
        (17 * c.val + y) =
      match c.val with
      | 0 => a0.testBit y
      | 1 => decide (off1 ≤ y) && a1.testBit (y - off1)
      | 2 => a2.testBit y
      | 3 => a3.testBit y
      | _ => a4.testBit y := by
  change (a0 ||| ((a1 <<< (17 + off1)) ||| ((a2 <<< 34) ||| ((a3 <<< 51) ||| (a4 <<< 68))))).testBit (17 * c.val + y) = _
  simp only [Nat.testBit_or, Nat.testBit_shiftLeft]
  have hlt : ∀ {x m k : Nat}, x < 2 ^ m → m ≤ k → x.testBit k = false := fun hx hk =>
    Nat.testBit_lt_two_pow (lt_of_lt_of_le hx (Nat.pow_le_pow_right (by omega) hk))
  rcases fin5_cases' c with rfl | rfl | rfl | rfl | rfl
  · simp [show ¬ 17 + off1 ≤ y by omega, show ¬ 34 ≤ y by omega, show ¬ 51 ≤ y by omega, show ¬ 68 ≤ y by omega]
  · have e0 : a0.testBit (17 + y) = false := hlt h0 (by omega)
    simp only [Fin.val_one, Nat.mul_one, e0, Bool.false_or, show ¬ 34 ≤ 17 + y by omega,
      show ¬ 51 ≤ 17 + y by omega, show ¬ 68 ≤ 17 + y by omega, Bool.false_and, Bool.or_false]
    have hge : (17 + off1 ≤ 17 + y) ↔ (off1 ≤ y) := by omega
    have hsub : 17 + y - (17 + off1) = y - off1 := by omega
    simp [hge, hsub]
  · have e0 : a0.testBit (34 + y) = false := hlt h0 (by omega)
    have e1 : a1.testBit (34 + y - (17 + off1)) = false := hlt h1 (by omega)
    simp [e0, e1, show ¬ 51 ≤ 34 + y by omega, show ¬ 68 ≤ 34 + y by omega]
  · have e0 : a0.testBit (51 + y) = false := hlt h0 (by omega)
    have e1 : a1.testBit (51 + y - (17 + off1)) = false := hlt h1 (by omega)
    have e2 : a2.testBit (51 + y - 34) = false := hlt h2 (by omega)
    simp [e0, e1, e2, show ¬ 68 ≤ 51 + y by omega]
  · have e0 : a0.testBit (68 + y) = false := hlt h0 (by omega)
    have e1 : a1.testBit (68 + y - (17 + off1)) = false := hlt h1 (by omega)
    have e2 : a2.testBit (68 + y - 34) = false := hlt h2 (by omega)
    have e3 : a3.testBit (68 + y - 51) = false := hlt h3 (by omega)
    simp [e0, e1, e2, e3]

theorem lowBits_lt_pow {h n : Nat} (hle : h ≤ n) : lowBits h < 2 ^ n := by
  unfold lowBits
  change (1 <<< h) - 1 < 2 ^ n
  rw [Nat.shiftLeft_eq, Nat.one_mul]
  have : 2 ^ h ≤ 2 ^ n := Nat.pow_le_pow_right (by omega) hle
  have : 1 ≤ 2 ^ h := Nat.one_le_two_pow
  omega

theorem bm_lt_pow (g : BoardGeom cfg D H R r) {i n : Nat} (hi : i < 5) (hle : r.ht i ≤ n) :
    r.bm i < 2 ^ n := by
  have hb := g.b_lt i hi
  change r.bm i < 1 <<< r.ht i at hb
  rw [Nat.shiftLeft_eq, Nat.one_mul] at hb
  exact lt_of_lt_of_le hb (Nat.pow_le_pow_right (by omega) hle)

theorem testBit_occMask_vis (g : BoardGeom cfg D H R r) (c : Fin 5) (y : Nat)
    (hy0 : cfg.low c.val ≤ y) (hy1 : y < cfg.low c.val + cfg.size c.val) :
    (Rec.occMask cfg r).testBit (17 * c.val + y) = decide (realRow cfg D c.val y < (R c).length) := by
  have hf := g.facts
  have hN14 := hf.N_ge14
  have hN16 := hf.N_le16
  have hy17 := vis_y_lt_17 hf c y hy1
  have h0 : lowBits r.h0 < 2 ^ 17 := lowBits_lt_pow (by have := g.ht_le_size 0; simp [Cfg.size, Rec.ht] at this; omega)
  have h1 : lowBits r.h1 < 2 ^ (17 - (cfg.N - 3)) :=
    lowBits_lt_pow (by have := g.ht_le_size 1; simp [Cfg.size, Rec.ht] at this; omega)
  have h2 : lowBits r.h2 < 2 ^ 17 := lowBits_lt_pow (by have := g.ht_le_size 2; simp [Cfg.size, Rec.ht] at this; omega)
  have h3 : lowBits r.h3 < 2 ^ 17 := lowBits_lt_pow (by have := g.ht_le_size 3; simp [Cfg.size, Rec.ht] at this; omega)
  have h4 : lowBits r.h4 < 2 ^ 17 := lowBits_lt_pow (by have := g.ht_le_size 4; simp [Cfg.size, Rec.ht] at this; omega)
  unfold Rec.occMask
  rw [testBit_pack5 _ _ _ _ _ (Nat.sub cfg.N 3) h0 h1 (by change cfg.N - 3 ≤ 17; omega) h2 h3 h4 c y hy17]
  simp only [← g.vis_occ_iff c y hy0 hy1]
  rcases fin5_cases' c with rfl | rfl | rfl | rfl | rfl
  · simp [testBit_lowBits, Cfg.low, Rec.ht]
  · have hlow : cfg.low 1 = cfg.N - 3 := rfl
    change cfg.low 1 ≤ y at hy0
    change (decide (cfg.N - 3 ≤ y) && (lowBits r.h1).testBit (y - (cfg.N - 3))) = decide (y - cfg.low 1 < r.h1)
    rw [hlow] at hy0 ⊢
    simp [testBit_lowBits, hy0]
  · simp [testBit_lowBits, Cfg.low, Rec.ht]
  · simp [testBit_lowBits, Cfg.low, Rec.ht]
  · simp [testBit_lowBits, Cfg.low, Rec.ht]

theorem testBit_bMask_vis (g : BoardGeom cfg D H R r) (c : Fin 5) (y : Nat)
    (hy0 : cfg.low c.val ≤ y) (hy1 : y < cfg.low c.val + cfg.size c.val) :
    (Rec.bMask cfg r).testBit (17 * c.val + y) = decide (stone (R c) (realRow cfg D c.val y) = some .black) := by
  have hf := g.facts
  have hN14 := hf.N_ge14
  have hN16 := hf.N_le16
  have hy17 := vis_y_lt_17 hf c y hy1
  have h0 : r.b0 < 2 ^ 17 := g.bm_lt_pow (i := 0) (by omega) (by have := g.ht_le_size 0; simp [Cfg.size] at this; exact le_trans this (by omega))
  have h1 : r.b1 < 2 ^ (17 - (cfg.N - 3)) := g.bm_lt_pow (i := 1) (by omega) (by have := g.ht_le_size 1; simp [Cfg.size] at this; omega)
  have h2 : r.b2 < 2 ^ 17 := g.bm_lt_pow (i := 2) (by omega) (by have := g.ht_le_size 2; simp [Cfg.size] at this; omega)
  have h3 : r.b3 < 2 ^ 17 := g.bm_lt_pow (i := 3) (by omega) (by have := g.ht_le_size 3; simp [Cfg.size] at this; omega)
  have h4 : r.b4 < 2 ^ 17 := g.bm_lt_pow (i := 4) (by omega) (by have := g.ht_le_size 4; simp [Cfg.size] at this; omega)
  unfold Rec.bMask
  rw [testBit_pack5 _ _ _ _ _ (Nat.sub cfg.N 3) h0 h1 (by change cfg.N - 3 ≤ 17; omega) h2 h3 h4 c y hy17]
  have hbm : (match c.val with
      | 0 => r.b0.testBit y
      | 1 => decide (Nat.sub cfg.N 3 ≤ y) && r.b1.testBit (y - (Nat.sub cfg.N 3))
      | 2 => r.b2.testBit y
      | 3 => r.b3.testBit y
      | _ => r.b4.testBit y) = (r.bm c.val).testBit (y - cfg.low c.val) := by
    rcases fin5_cases' c with rfl | rfl | rfl | rfl | rfl
    · rfl
    · have hlow : cfg.low 1 = cfg.N - 3 := rfl
      change cfg.low 1 ≤ y at hy0
      change (decide (cfg.N - 3 ≤ y) && r.b1.testBit (y - (cfg.N - 3))) = r.b1.testBit (y - cfg.low 1)
      rw [hlow] at hy0 ⊢; simp [hy0]
    · rfl
    · rfl
    · rfl
  rw [hbm]
  by_cases hocc : y - cfg.low c.val < r.ht c.val
  · rw [g.vis_stone c y hy0 hy1 hocc]
    cases (r.bm c.val).testBit (y - cfg.low c.val) <;> decide
  · have hge : (R c).length ≤ realRow cfg D c.val y := by
      have := (g.vis_occ_iff c y hy0 hy1).not.mp hocc; omega
    have hnone : stone (R c) (realRow cfg D c.val y) = none := stone_none _ _ hge
    have hbf : (r.bm c.val).testBit (y - cfg.low c.val) = false :=
      testBit_lt_of_lt_pow (g.b_lt c.val c.isLt) (by omega)
    rw [hnone, hbf]; rfl

theorem testBit_wMask_vis (g : BoardGeom cfg D H R r) (c : Fin 5) (y : Nat)
    (hy0 : cfg.low c.val ≤ y) (hy1 : y < cfg.low c.val + cfg.size c.val) :
    (Nat.xor (Rec.occMask cfg r) (Rec.bMask cfg r)).testBit (17 * c.val + y) =
      decide (stone (R c) (realRow cfg D c.val y) = some .white) := by
  change (Rec.occMask cfg r ^^^ Rec.bMask cfg r).testBit (17 * c.val + y) = _
  rw [Nat.testBit_xor, g.testBit_occMask_vis c y hy0 hy1, g.testBit_bMask_vis c y hy0 hy1]
  by_cases hlt : realRow cfg D c.val y < (R c).length
  · have hocc := (g.vis_occ_iff c y hy0 hy1).mpr hlt
    rw [g.vis_stone c y hy0 hy1 hocc]
    cases (r.bm c.val).testBit (y - cfg.low c.val) <;> simp [hlt]
  · have hnone : stone (R c) (realRow cfg D c.val y) = none := stone_none _ _ (by omega)
    simp [hlt, hnone]

theorem testBit_empMask_vis (g : BoardGeom cfg D H R r) (c : Fin 5) (y : Nat)
    (hy0 : cfg.low c.val ≤ y) (hy1 : y < cfg.low c.val + cfg.size c.val) :
    (Nat.xor cfg.allMask (Rec.occMask cfg r)).testBit (17 * c.val + y) =
      decide ((R c).length ≤ realRow cfg D c.val y) := by
  have hf := g.facts
  have hy17 := vis_y_lt_17 hf c y hy1
  have h85 : 17 * c.val + y < 85 := by have := c.isLt; omega
  change (cfg.allMask ^^^ Rec.occMask cfg r).testBit (17 * c.val + y) = _
  rw [Nat.testBit_xor, hf.allEq, show ((1 <<< 85) - 1) = lowBits 85 from rfl,
      testBit_lowBits, decide_eq_true h85, g.testBit_occMask_vis c y hy0 hy1]
  by_cases hlt : realRow cfg D c.val y < (R c).length
  · simp [hlt, show ¬ (R c).length ≤ realRow cfg D c.val y by omega]
  · simp [hlt, show (R c).length ≤ realRow cfg D c.val y by omega]

theorem colIsOdd_iff (g : BoardGeom cfg D H R r) (c : Fin 5)
    (h0e : c = 0 → 6 ≤ (R 0).length → (R 0).length % 2 = 0) :
    colIsOdd cfg r c.val = decide ((R c).length % 2 = 1) := by
  have hf := g.facts
  have hNe := hf.nEven
  have hN14 := hf.N_ge14
  have hDe := g.hDe
  have hbit : ∀ (x i : Nat), Nat.land (Nat.shiftRight x i) 1 = if x.testBit i then 1 else 0 := by
    intro x i
    change (x >>> i &&& 1) = _
    rw [Nat.and_one_is_mod, Nat.testBit_eq_decide_div_mod_eq, Nat.shiftRight_eq_div_pow]
    by_cases h1 : x / 2 ^ i % 2 = 1
    · simp [h1]
    · have h0 : x / 2 ^ i % 2 = 0 := by omega
      simp [h0]
  unfold colIsOdd
  rw [hbit r.tags, hbit r.q]
  change Nat.beq (((r.ht c.val + cfg.low c.val + (if r.tags.testBit c.val then 1 else 0) +
    if r.q.testBit c.val then 1 else 0) &&& 1)) 1 = _
  rw [Nat.and_one_is_mod]
  have hbeq : ∀ a, Nat.beq (a % 2) 1 = decide (a % 2 = 1) := fun a => by
    by_cases h : a % 2 = 1
    · rw [h, decide_eq_true rfl]; rfl
    · have h0 : a % 2 = 0 := by omega
      rw [h0, decide_eq_false (by omega)]; rfl
  rw [hbeq]
  have h234 : ∀ (c : Fin 5), 2 ≤ c.val →
      decide ((r.ht c.val + 0 + (if r.tags.testBit c.val then 1 else 0) +
        if r.q.testBit c.val then 1 else 0) % 2 = 1) =
        decide ((R c).length % 2 = 1) := by
    intro c hc
    rw [g.tags_hi c (by omega)]
    cases hst : cfg.stretch
    · have hD0 := g.hDfix hst; subst hD0
      obtain ⟨hh, hq, _⟩ := g.col234_fix hst c hc
      rw [hh, hq]
      by_cases hgt : cfg.N < (R c).length
      · rw [Nat.min_eq_left (by omega)]
        by_cases hp : (R c).length % 2 = 1 <;> simp [hgt, hp, hNe] <;> omega
      · rw [Nat.min_eq_right (by omega)]
        simp [hgt]
    · by_cases h1 : (R c).length < cfg.K c.val
      · obtain ⟨hh, hq, _⟩ := g.col234_lo hst c hc h1
        have hK8 : cfg.K c.val ≤ 8 := by
          rcases fin5_cases' c with rfl | rfl | rfl | rfl | rfl <;> unfold Cfg.K <;> simp [hst] at hc ⊢
        rw [hh, hq]; simp [show ¬ cfg.N + D < (R c).length by omega]
      · by_cases h2 : (R c).length ≤ cfg.K c.val + D
        · obtain ⟨hh, hq⟩ := g.col234_gap hst c hc (by omega) h2
          have hK8 : cfg.K c.val ≤ 8 := by
            rcases fin5_cases' c with rfl | rfl | rfl | rfl | rfl <;> unfold Cfg.K <;> simp [hst] at hc ⊢
          rw [hh, hq, decide_eq_false (show ¬ (cfg.N + D < (R c).length ∧ (R c).length % 2 = 1) by omega)]
          by_cases hp : ((R c).length - cfg.K c.val) % 2 = 1
          · simp [hp]; congr 1; omega
          · simp [hp]; congr 1; omega
        · obtain ⟨hh, hq⟩ := g.col234_hi hst c hc (by omega)
          rw [hh, hq]
          by_cases hgt : cfg.N + D < (R c).length
          · rw [Nat.min_eq_left (by omega)]
            by_cases hp : (R c).length % 2 = 1 <;> simp [hgt, hp] <;> omega
          · rw [Nat.min_eq_right (by omega)]
            simp [hgt]; congr 1; omega
  rcases fin5_cases' c with rfl | rfl | rfl | rfl | rfl
  · have hq0 : r.q.testBit 0 = false := by
      cases h' : r.q.testBit 0; rfl; have := g.q_mask 0 h'; omega
    change decide ((r.h0 + 0 + (if r.tags.testBit 0 then 1 else 0) +
      if r.q.testBit 0 then 1 else 0) % 2 = 1) = decide ((R 0).length % 2 = 1)
    rw [hq0, g.tags_0, g.col0_h]
    by_cases h6 : (R 0).length < 6
    · rw [Nat.min_eq_right (by omega)]; simp
    · rw [Nat.min_eq_left (by omega)]
      have he := h0e rfl (by omega)
      simp [he]
  · have hq1 : r.q.testBit 1 = false := by
      cases h' : r.q.testBit 1; rfl; have := g.q_mask 1 h'; omega
    have ht1 : r.tags.testBit 1 = decide (cfg.N + D < (R 1).length ∧ (R 1).length % 2 = 1) := g.tags_hi 1 (by decide)
    have hlow1 : cfg.low 1 = cfg.N - 3 := rfl
    change decide ((r.h1 + cfg.low 1 + (if r.tags.testBit 1 then 1 else 0) +
      if r.q.testBit 1 then 1 else 0) % 2 = 1) = decide ((R 1).length % 2 = 1)
    rw [hq1, ht1, g.col1_h]
    have hge := g.col1_ge
    by_cases hgt : cfg.N + D < (R 1).length
    · rw [Nat.min_eq_left (by rw [hlow1] at hge ⊢; omega)]
      by_cases hp : (R 1).length % 2 = 1 <;> simp [hgt, hp, hlow1] <;> omega
    · rw [Nat.min_eq_right (by rw [hlow1] at hge ⊢; omega)]
      simp only [hgt, false_and, decide_false, Bool.false_eq_true, ↓reduceIte, Nat.add_zero, decide_eq_decide]
      rw [hlow1] at hge ⊢; omega
  · exact h234 2 (by decide)
  · exact h234 3 (by decide)
  · exact h234 4 (by decide)

/-! ## Exceptional classification and anchor bounds (using `DiscE (cfg.N + D) R`) -/

theorem exceptional_to_ex (g : BoardGeom cfg D H R r) (hE : DiscE (cfg.N + D) R)
    {c : Fin 5} {row : Nat} (hexc : Exceptional R c row) :
    (c = 1 ∧ row = 0) ∨
    (∃ y, cfg.low c.val ≤ y ∧ y < cfg.low c.val + cfg.size c.val ∧
      realRow cfg D c.val y = row ∧
      (Nat.land (Nat.land (Nat.xor (Rec.occMask cfg r) (Rec.bMask cfg r))
        (Nat.lor cfg.floorMask (Nat.shiftLeft (Nat.xor (Rec.occMask cfg r) (Rec.bMask cfg r)) 1)))
        cfg.nonFirstMask).testBit (17 * c.val + y) = true ∧
      (row ≤ 7 ∨ 7 + D ≤ row)) := by
  have hf := g.facts
  obtain ⟨hw, hbelow⟩ := hexc
  have hlt := stone_bound _ _ _ hw
  have hrowZ : row + 4 ≤ cfg.N + D := hE c row ⟨hw, hbelow⟩
  have hN14 := hf.N_ge14
  have hlow1_11 := hf.low1_ge11
  have h85 : ∀ y, y < cfg.low c.val + cfg.size c.val → 17 * c.val + y < 85 := by
    intro y hy1; have := vis_y_lt_17 hf c y hy1; have := c.isLt; omega
  have mk_vis : ∀ y, cfg.low c.val ≤ y → y < cfg.low c.val + cfg.size c.val →
      realRow cfg D c.val y = row →
      (cfg.stretch = true → 2 ≤ c.val → y ≠ cfg.K c.val) →
      (c ≠ 1 → row = 0 → y = 0) →
      (0 < row → cfg.low c.val + 1 ≤ y ∧ realRow cfg D c.val (y - 1) = row - 1) →
      (Nat.land (Nat.land (Nat.xor (Rec.occMask cfg r) (Rec.bMask cfg r))
        (Nat.lor cfg.floorMask (Nat.shiftLeft (Nat.xor (Rec.occMask cfg r) (Rec.bMask cfg r)) 1)))
        cfg.nonFirstMask).testBit (17 * c.val + y) = true := by
    intro y hy0 hy1 hrr hnf hfl hprev
    set wm := Nat.xor (Rec.occMask cfg r) (Rec.bMask cfg r)
    change (((wm &&& (cfg.floorMask ||| (wm <<< 1))) &&& cfg.nonFirstMask)).testBit (17 * c.val + y) = true
    rw [Nat.testBit_and, Nat.testBit_and, Nat.testBit_or, Nat.testBit_shiftLeft]
    have hwm_y : wm.testBit (17 * c.val + y) = true := by
      rw [g.testBit_wMask_vis c y hy0 hy1, hrr, hw]; rfl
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
    rw [hwm_y, hnf_y, Bool.true_and, Bool.and_true]
    by_cases hr0 : row = 0
    · subst hr0
      have hcne1 : c ≠ 1 := by
        intro hc1; subst hc1
        change cfg.low 1 ≤ y at hy0
        have : realRow cfg D 1 y = y + D := by unfold realRow; simp
        change realRow cfg D 1 y = 0 at hrr; rw [this] at hrr; omega
      have hy00 := hfl hcne1 rfl
      subst hy00
      rw [hf.floorEq]
      simp only [Nat.testBit_or, testBit_one_shl_op, Nat.add_zero]
      rcases fin5_cases' c with rfl | rfl | rfl | rfl | rfl
      · simp
      · exact absurd rfl hcne1
      · simp
      · simp
      · simp
    · rcases hbelow with rfl | hbw
      · exact absurd rfl hr0
      · obtain ⟨hy_ge, hprev_rr⟩ := hprev (by omega)
        have hge1 : 1 ≤ 17 * c.val + y := by omega
        have hsub : 17 * c.val + y - 1 = 17 * c.val + (y - 1) := by omega
        rw [decide_eq_true hge1, Bool.true_and, hsub, g.testBit_wMask_vis c (y - 1) (by omega) (by omega), hprev_rr, hbw]
        simp
  have handle234 : (2 ≤ c.val) →
      (c = 1 ∧ row = 0) ∨
      (∃ y, cfg.low c.val ≤ y ∧ y < cfg.low c.val + cfg.size c.val ∧
        realRow cfg D c.val y = row ∧
        (Nat.land (Nat.land (Nat.xor (Rec.occMask cfg r) (Rec.bMask cfg r))
          (Nat.lor cfg.floorMask (Nat.shiftLeft (Nat.xor (Rec.occMask cfg r) (Rec.bMask cfg r)) 1)))
          cfg.nonFirstMask).testBit (17 * c.val + y) = true ∧
        (row ≤ 7 ∨ 7 + D ≤ row)) := fun hc => by
    have hl0 : cfg.low c.val = 0 := by
      rcases fin5_cases' c with rfl | rfl | rfl | rfl | rfl <;> first | omega | rfl
    have hsN : cfg.size c.val = cfg.N := by
      rcases fin5_cases' c with rfl | rfl | rfl | rfl | rfl <;> first | omega | rfl
    cases hst : cfg.stretch
    · have hD0 := g.hDfix hst; subst hD0
      right
      have hrr : ∀ z, realRow cfg 0 c.val z = z := fun z => by
        unfold realRow; simp [hst, show c.val ≠ 1 by omega]
      refine ⟨row, by omega, by omega, hrr row, ?_, by omega⟩
      exact mk_vis row (by omega) (by omega) (hrr row)
        (fun h => by rw [hst] at h; cases h) (fun _ h => h)
        (fun _ => ⟨by omega, hrr (row - 1)⟩)
    · have hK_le8 : cfg.K c.val ≤ 8 := by
        rcases fin5_cases' c with rfl | rfl | rfl | rfl | rfl <;> unfold Cfg.K <;> simp [hst] at hc ⊢
      have hK_ge7 : 7 ≤ cfg.K c.val := by
        rcases fin5_cases' c with rfl | rfl | rfl | rfl | rfl <;> unfold Cfg.K <;> simp [hst] at hc ⊢
      have hnot_gap : ¬ (cfg.K c.val ≤ row ∧ row ≤ cfg.K c.val + D) := by
        intro ⟨h1, h2⟩
        have hb := g.gap_no_exc hst c hc row h1 h2 hw
        rcases hbelow with rfl | hbw
        · omega
        · rw [hb] at hbw; cases hbw
      by_cases hlo : row < cfg.K c.val
      · right
        have hrr : ∀ z, z < cfg.K c.val → realRow cfg D c.val z = z := fun z hz => by
          unfold realRow; simp [hst, show c.val ≠ 1 by omega, show ¬ cfg.K c.val ≤ z by omega]
        refine ⟨row, by omega, by omega, hrr row hlo, ?_, Or.inl (by omega)⟩
        exact mk_vis row (by omega) (by omega) (hrr row hlo)
          (fun _ _ => by omega) (fun _ h => h)
          (fun _ => ⟨by omega, hrr (row - 1) (by omega)⟩)
      · have hhi : cfg.K c.val + D < row := by omega
        right
        have hrr : ∀ z, cfg.K c.val ≤ z → realRow cfg D c.val z = z + D := fun z hz => by
          unfold realRow; simp [hst, hc, hz]
        refine ⟨row - D, by omega, by omega, by rw [hrr (row - D) (by omega)]; omega, ?_, Or.inr (by omega)⟩
        exact mk_vis (row - D) (by omega) (by omega) (by rw [hrr (row - D) (by omega)]; omega)
          (fun _ _ => by omega) (fun _ h => by omega)
          (fun _ => ⟨by omega, by rw [hrr (row - D - 1) (by omega)]; omega⟩)
  rcases fin5_cases' c with rfl | rfl | rfl | rfl | rfl
  · by_cases h6 : row < 6
    · right
      have hrr : ∀ z, realRow cfg D 0 z = z := fun z => by unfold realRow; simp
      have hl0 : cfg.low 0 = 0 := rfl; have hs0 : cfg.size 0 = 6 := rfl
      refine ⟨row, by change cfg.low 0 ≤ row; omega, by change row < cfg.low 0 + cfg.size 0; omega,
        hrr row, ?_, Or.inl (by omega)⟩
      exact mk_vis row (by change cfg.low 0 ≤ row; omega) (by change row < cfg.low 0 + cfg.size 0; omega)
        (hrr row) (fun _ h => by simp at h) (fun _ h => h) (fun _ => ⟨by change cfg.low 0 + 1 ≤ row; omega, hrr (row - 1)⟩)
    · exfalso
      have hev : row % 2 = 0 := by
        have h1 := g.col0_hi row (by omega) hlt
        rw [hw] at h1; by_contra hne; rw [if_neg hne] at h1; cases h1
      rcases hbelow with rfl | hbw
      · omega
      · by_cases h7 : 7 ≤ row
        · have h1 := g.col0_hi (row - 1) (by omega) (by omega)
          rw [if_neg (by omega)] at h1; rw [h1] at hbw; cases hbw
        · have hr6 : row = 6 := by omega
          subst hr6
          have hb5 := g.col0_5_black (by omega)
          rw [show 6 - 1 = 5 by rfl, hb5] at hbw; cases hbw
  · by_cases hw0 : row = 0
    · left; exact ⟨rfl, hw0⟩
    · by_cases hwall : row < cfg.low 1 + D
      · exfalso
        have h1 := g.col1_wall row hwall
        rw [hw] at h1
        have hev : row + 1 < cfg.low 1 + D ∧ row % 2 = 0 := by
          by_contra hne; rw [if_neg hne] at h1; cases h1
        rcases hbelow with rfl | hbw
        · omega
        · have h2 := g.col1_wall (row - 1) (by omega)
          rw [if_neg (by omega)] at h2; rw [h2] at hbw; cases hbw
      · have hrow_gt_wall : cfg.low 1 + D < row := by
          by_contra hle
          have heq : row = cfg.low 1 + D := by omega
          rcases hbelow with h0 | hbw
          · omega
          · have h2 := g.col1_wall (row - 1) (by omega)
            rw [if_neg (by omega)] at h2; rw [h2] at hbw; cases hbw
        right
        have hlow1 : cfg.low 1 = cfg.N - 3 := rfl
        have hs1 : cfg.size 1 = 3 := rfl
        have hrr : ∀ z, realRow cfg D (1 : Fin 5).val z = z + D := fun z => by unfold realRow; simp
        refine ⟨row - D, by change cfg.low 1 ≤ row - D; omega,
          by change row - D < cfg.low 1 + cfg.size 1; rw [hlow1, hs1]; omega,
          by rw [hrr]; omega, ?_, Or.inr (by omega)⟩
        exact mk_vis (row - D) (by change cfg.low 1 ≤ row - D; omega)
          (by change row - D < cfg.low 1 + cfg.size 1; rw [hlow1, hs1]; omega)
          (by rw [hrr]; omega) (fun _ h => by simp at h) (fun h _ => absurd rfl h)
          (fun _ => ⟨by change cfg.low 1 + 1 ≤ row - D; omega, by rw [hrr]; omega⟩)
  · exact handle234 (by decide)
  · exact handle234 (by decide)
  · exact handle234 (by decide)

end BoardGeom
end C4W5.Compact.SGZZero
