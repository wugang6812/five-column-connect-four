import C4W5.Compact.SG5Zero.Exits
import C4W5.Compact.SG5Zero.LongThreat

/-!
# `SG5Zero` Exit Soundness (`Stops.lean`)

Proves soundness of all terminal outcomes `out < 128` in `checkOutcome`:
- **B** (`0 < out ≤ cfg.nB`): immediate `HasFour (cfg.N + D) R .black` (via `TL` or `validVertBMasks`)
- **C** (`76 ≤ out ≤ 80`): `Safe (cfg.N + D) R` via `C4W5.claim_safe`
- **L** (`81 ≤ out < 81 + cfg.nTL`): `Safe (cfg.N + D) R` via `longThreat_safe`
- **D** (`116 ≤ out ≤ 119`): moving diagonal `HasFour (cfg.N + D) R .black ∨ Safe (cfg.N + D) R`
-/

namespace C4W5.Compact.SG5Zero
open Connect4 (Player opponent)
open Connect4.NarrowBoards
open C4W5

set_option linter.deprecated false

/-! ## Pure list & bit helpers -/

theorem testBit_iff_shr_and_one (x i : Nat) : x.testBit i = true ↔ ((x >>> i) &&& 1) = 1 := by
  rw [Nat.and_one_is_mod, Nat.shiftRight_eq_div_pow, Nat.testBit_eq_decide_div_mod_eq]
  simp

theorem nthNat_mem {L : List Nat} {idx : Nat} (h : idx < L.length) : nthNat L idx ∈ L := by
  induction L generalizing idx with
  | nil => simp at h
  | cons x xs ih =>
    cases idx with
    | zero => exact List.mem_cons_self ..
    | succ n => exact List.mem_cons_of_mem x (ih (by simp at h; omega))

theorem nthTLMask_mem {L : List (Nat × Nat × Nat × Int × Bool)} {idx : Nat} (h : idx < L.length) :
    ∃ e ∈ L, e.1 = nthTLMask L idx := by
  induction L generalizing idx with
  | nil => simp at h
  | cons e xs ih =>
    rcases e with ⟨m, x0, y0, dy, isTop⟩
    cases idx with
    | zero => exact ⟨(m, x0, y0, dy, isTop), List.mem_cons_self .., rfl⟩
    | succ n =>
      obtain ⟨e', he', hm⟩ := ih (by simp at h; omega)
      exact ⟨e', List.mem_cons_of_mem _ he', hm⟩

theorem exists_shl_of_land_sub_one_zero : ∀ n : Nat, n ≠ 0 → Nat.land n (Nat.sub n 1) = 0 →
    ∃ k : Nat, n = 1 <<< k := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro hne hz
    by_cases h1 : n = 1
    · exact ⟨0, h1⟩
    · by_cases hev : n % 2 = 0
      · have hq0 : n / 2 ≠ 0 := by omega
        have hqz : Nat.land (n / 2) (Nat.sub (n / 2) 1) = 0 := by
          apply Nat.eq_of_testBit_eq; intro k
          have htb := congrArg (fun x => x.testBit (k + 1)) hz
          change (n &&& (n - 1)).testBit (k + 1) = (0 : Nat).testBit (k + 1) at htb
          change ((n / 2) &&& (n / 2 - 1)).testBit k = (0 : Nat).testBit k
          rw [Nat.testBit_and, Nat.zero_testBit] at htb ⊢
          have h1' : n.testBit (k + 1) = (n / 2).testBit k := by
            rw [Nat.testBit_succ]
          have h2' : (n - 1).testBit (k + 1) = (n / 2 - 1).testBit k := by
            rw [Nat.testBit_succ]; congr 1; omega
          rwa [h1', h2'] at htb
        obtain ⟨k, hk⟩ := ih (n / 2) (by omega) hq0 hqz
        refine ⟨k + 1, ?_⟩
        rw [Nat.shiftLeft_eq, Nat.one_mul] at hk ⊢
        rw [Nat.pow_succ]; omega
      · -- `n` is odd and `n > 1`: `n / 2 > 0`, so some bit `k` of `n / 2` is set in both `n` and `n - 1`!
        have hq0 : n / 2 ≠ 0 := by omega
        have hlt : 0 < n / 2 := by omega
        have hex : ∃ k, (n / 2).testBit k = true := by
          have : Nat.land (n / 2) (n / 2) ≠ 0 := by
            change (n / 2) &&& (n / 2) ≠ 0; rw [Nat.and_self]; exact hq0
          obtain ⟨k, hk, _⟩ := exists_testBit_of_land_ne_zero this
          exact ⟨k, hk⟩
        obtain ⟨k, hk⟩ := hex
        have htb := congrArg (fun x => x.testBit (k + 1)) hz
        change (n &&& (n - 1)).testBit (k + 1) = (0 : Nat).testBit (k + 1) at htb
        rw [Nat.testBit_and, Nat.zero_testBit, Nat.testBit_succ, Nat.testBit_succ] at htb
        rw [show (n - 1) / 2 = n / 2 by omega, hk] at htb
        cases htb

theorem singleBitCol_shl {k : Nat} (hk : k < 85) : singleBitCol (1 <<< k) = k / 17 := by
  have hlt_shl : ∀ a b : Nat, Nat.blt (1 <<< a) (Nat.shiftLeft 1 b) = decide (a < b) := by
    intro a b
    change Nat.blt (1 <<< a) (1 <<< b) = decide (a < b)
    rw [Nat.shiftLeft_eq, Nat.shiftLeft_eq, Nat.one_mul, Nat.one_mul]
    by_cases h : a < b
    · rw [decide_eq_true h, Nat.blt_eq.mpr (Nat.pow_lt_pow_right (by omega) h)]
    · rw [decide_eq_false h]
      cases h' : Nat.blt (2 ^ a) (2 ^ b)
      · rfl
      · have hpow := Nat.blt_eq.mp h'
        have := (Nat.pow_lt_pow_iff_right (a := 2) (by omega)).mp hpow
        omega
  unfold singleBitCol
  rw [hlt_shl k 34, hlt_shl k 17, hlt_shl k 68, hlt_shl k 51]
  by_cases h34 : k < 34
  · simp only [h34, decide_true, ↓reduceIte]
    by_cases h17 : k < 17
    · simp only [h17, decide_true, ↓reduceIte]; omega
    · simp only [h17, decide_false, Bool.false_eq_true, ↓reduceIte]; omega
  · simp only [h34, decide_false, Bool.false_eq_true, ↓reduceIte]
    by_cases h68 : k < 68
    · simp only [h68, decide_true, ↓reduceIte]
      by_cases h51 : k < 51
      · simp only [h51, decide_true, ↓reduceIte]; omega
      · simp only [h51, decide_false, Bool.false_eq_true, ↓reduceIte]; omega
    · simp only [h68, decide_false, Bool.false_eq_true, ↓reduceIte]; omega

theorem testBit_guardMask (cfg : Cfg) (r : Rec) (hf : CfgFacts cfg) (c : Fin 5) (yv : Nat)
    (hy0 : cfg.low c.val ≤ yv) (hy1 : yv < cfg.low c.val + cfg.size c.val) :
    (guardMask cfg r).testBit (17 * c.val + yv) = (!colIsOdd cfg r c.val && decide (yv % 2 = 1)) := by
  have hy17 := vis_y_lt_17 hf c yv hy1
  have hodd : ∀ i < 5, ∀ k, (cfg.oddM i).testBit k =
      decide (∃ h < cfg.size i, (cfg.low i + h) % 2 = 1 ∧ 17 * i + cfg.low i + h = k) := by
    intro i hi k
    rw [hf.oddEq i hi, hf.cellsEq i hi, hf.evenEq i hi]
    rw [Nat.testBit_xor, testBit_mkCellsMask, testBit_mkEvenMask]
    by_cases h1 : ∃ h < cfg.size i, 17 * i + cfg.low i + h = k
    · obtain ⟨h, hh, hkh⟩ := h1
      rw [decide_eq_true ⟨h, hh, hkh⟩]
      by_cases hp : (cfg.low i + h) % 2 = 0
      · have h2 : ∃ h' < cfg.size i, (cfg.low i + h') % 2 = 0 ∧ 17 * i + cfg.low i + h' = k := ⟨h, hh, hp, hkh⟩
        rw [decide_eq_true h2]
        symm; exact decide_eq_false (by rintro ⟨h', hh', hp', hkh'⟩; omega)
      · have h2 : ¬ ∃ h' < cfg.size i, (cfg.low i + h') % 2 = 0 ∧ 17 * i + cfg.low i + h' = k := by
          rintro ⟨h', hh', hp', hkh'⟩; omega
        rw [decide_eq_false h2]
        symm; exact decide_eq_true ⟨h, hh, by omega, hkh⟩
    · rw [decide_eq_false h1]
      have h2 : ¬ ∃ h' < cfg.size i, (cfg.low i + h') % 2 = 0 ∧ 17 * i + cfg.low i + h' = k := by
        rintro ⟨h', hh', _, hkh'⟩; exact h1 ⟨h', hh', hkh'⟩
      have h3 : ¬ ∃ h' < cfg.size i, (cfg.low i + h') % 2 = 1 ∧ 17 * i + cfg.low i + h' = k := by
        rintro ⟨h', hh', _, hkh'⟩; exact h1 ⟨h', hh', hkh'⟩
      rw [decide_eq_false h2, decide_eq_false h3]; rfl
  have hodd_other : ∀ i < 5, i ≠ c.val → (cfg.oddM i).testBit (17 * c.val + yv) = false := by
    intro i hi hne
    rw [hodd i hi]
    apply decide_eq_false
    rintro ⟨h, hh, _, hkh⟩
    have hi17 : cfg.low i + h < 17 := vis_y_lt_17 hf ⟨i, hi⟩ (cfg.low i + h) (by change cfg.low i + h < cfg.low i + cfg.size i; omega)
    omega
  have hodd_self : (cfg.oddM c.val).testBit (17 * c.val + yv) = decide (yv % 2 = 1) := by
    rw [hodd c.val c.isLt]
    by_cases hp : yv % 2 = 1
    · rw [decide_eq_true hp]
      exact decide_eq_true ⟨yv - cfg.low c.val, by omega, by omega, by omega⟩
    · rw [decide_eq_false hp]
      exact decide_eq_false (by rintro ⟨h, _, hp', hkh⟩; omega)
  have hite : ∀ (b : Bool) (i : Nat), (if b then cfg.oddM i else 0).testBit (17 * c.val + yv) =
      (b && (cfg.oddM i).testBit (17 * c.val + yv)) := fun b i => by
    cases b <;> simp
  unfold guardMask
  change ((if !colIsOdd cfg r 0 then cfg.oddM 0 else 0) |||
    ((if !colIsOdd cfg r 1 then cfg.oddM 1 else 0) |||
    ((if !colIsOdd cfg r 2 then cfg.oddM 2 else 0) |||
    ((if !colIsOdd cfg r 3 then cfg.oddM 3 else 0) |||
     (if !colIsOdd cfg r 4 then cfg.oddM 4 else 0))))).testBit (17 * c.val + yv) = _
  simp only [Nat.testBit_or, hite]
  rcases fin5_cases' c with rfl | rfl | rfl | rfl | rfl
  · change (cfg.oddM 0).testBit _ = _ at hodd_self
    rw [hodd_self, hodd_other 1 (by omega) (by decide), hodd_other 2 (by omega) (by decide),
        hodd_other 3 (by omega) (by decide), hodd_other 4 (by omega) (by decide)]; simp
  · change (cfg.oddM 1).testBit _ = _ at hodd_self
    rw [hodd_other 0 (by omega) (by decide), hodd_self, hodd_other 2 (by omega) (by decide),
        hodd_other 3 (by omega) (by decide), hodd_other 4 (by omega) (by decide)]; simp
  · change (cfg.oddM 2).testBit _ = _ at hodd_self
    rw [hodd_other 0 (by omega) (by decide), hodd_other 1 (by omega) (by decide), hodd_self,
        hodd_other 3 (by omega) (by decide), hodd_other 4 (by omega) (by decide)]; simp
  · change (cfg.oddM 3).testBit _ = _ at hodd_self
    rw [hodd_other 0 (by omega) (by decide), hodd_other 1 (by omega) (by decide),
        hodd_other 2 (by omega) (by decide), hodd_self, hodd_other 4 (by omega) (by decide)]; simp
  · change (cfg.oddM 4).testBit _ = _ at hodd_self
    rw [hodd_other 0 (by omega) (by decide), hodd_other 1 (by omega) (by decide),
        hodd_other 2 (by omega) (by decide), hodd_other 3 (by omega) (by decide), hodd_self]; simp

theorem testBit_evenM (cfg : Cfg) (hf : CfgFacts cfg) (t c : Fin 5) (yv : Nat)
    (hy0 : cfg.low c.val ≤ yv) (hy1 : yv < cfg.low c.val + cfg.size c.val) :
    (cfg.evenM t.val).testBit (17 * c.val + yv) = (decide (c = t) && decide (yv % 2 = 0)) := by
  have hy17 := vis_y_lt_17 hf c yv hy1
  rw [hf.evenEq t.val t.isLt, testBit_mkEvenMask]
  by_cases hct : c = t
  · subst hct; simp only [decide_true, Bool.true_and]
    by_cases hp : yv % 2 = 0
    · rw [decide_eq_true hp]
      exact decide_eq_true ⟨yv - cfg.low c.val, by omega, by omega, by omega⟩
    · rw [decide_eq_false hp]
      exact decide_eq_false (by rintro ⟨h, _, hp', hkh⟩; omega)
  · simp only [decide_eq_false hct, Bool.false_and]
    apply decide_eq_false
    rintro ⟨h, hh, _, hkh⟩
    have ht17 : cfg.low t.val + h < 17 := vis_y_lt_17 hf t (cfg.low t.val + h) (by omega)
    have : c.val ≠ t.val := fun hv => hct (Fin.ext hv)
    omega

theorem testBit_cellsM (cfg : Cfg) (hf : CfgFacts cfg) (t c : Fin 5) (yv : Nat)
    (hy0 : cfg.low c.val ≤ yv) (hy1 : yv < cfg.low c.val + cfg.size c.val) :
    (cfg.cellsM t.val).testBit (17 * c.val + yv) = decide (c = t) := by
  have hy17 := vis_y_lt_17 hf c yv hy1
  rw [hf.cellsEq t.val t.isLt, testBit_mkCellsMask]
  by_cases hct : c = t
  · subst hct; rw [decide_eq_true rfl]
    exact decide_eq_true ⟨yv - cfg.low c.val, by omega, by omega⟩
  · rw [decide_eq_false hct]
    apply decide_eq_false
    rintro ⟨h, hh, hkh⟩
    have ht17 : cfg.low t.val + h < 17 := vis_y_lt_17 hf t (cfg.low t.val + h) (by omega)
    have : c.val ≠ t.val := fun hv => hct (Fin.ext hv)
    omega

namespace BoardGeom

variable {cfg : Cfg} {D : Nat} {R : Board 5} {r : Rec}

/-! ## Static Black line `TL` correspondence for all even `D ≥ 0` -/

/-- Every entry `e = (m, x0, y0, dy, isTop) ∈ cfg.TL` yields a real 4-cell non-vertical line at
    `(x0, y0 + shift, dy)` in `H = cfg.N + D` whose visible cells correspond 1-to-1 with the bits
    of `m`, and whose non-visible cells are fixed wall Black stones in column 1! -/
theorem tl_allD_cells (g : BoardGeom cfg D R r) {e : Nat × Nat × Nat × Int × Bool}
    (he : e ∈ cfg.TL) :
    let m := e.1
    let x0 := e.2.1
    let y0 := e.2.2.1
    let dy := e.2.2.2.1
    let isTop := e.2.2.2.2
    let shift : Nat := if cfg.stretch && isTop then D else 0
    (x0 = 0 ∨ x0 = 1) ∧ dy ∈ ([0, 1, -1] : List Int) ∧
    (∀ j : Fin 4,
      let xi := x0 + j.val
      let y0j := ((y0 : Int) + (j.val : Int) * dy).toNat
      let yR := y0j + shift
      0 ≤ (y0 : Int) + (j.val : Int) * dy ∧
      ((y0 : Int) + (j.val : Int) * dy) + (shift : Int) = (yR : Int) ∧
      yR < cfg.N + D ∧
      ((∃ hlt : xi < 5, stone (R ⟨xi, hlt⟩) yR = some .black) ∨
       (cfg.low xi ≤ y0j ∧ y0j < cfg.low xi + cfg.size xi ∧
        realRow cfg D xi y0j = yR ∧
        m.testBit (17 * xi + y0j) = true))) ∧
    (∀ k : Nat, m.testBit k = true →
      ∃ j : Fin 4,
        let xi := x0 + j.val
        let y0j := ((y0 : Int) + (j.val : Int) * dy).toNat
        k = 17 * xi + y0j ∧
        cfg.low xi ≤ y0j ∧ y0j < cfg.low xi + cfg.size xi ∧
        realRow cfg D xi y0j = y0j + shift) := by
  rcases e with ⟨m, x0, y0, dy, isTop⟩
  have hf := g.facts
  have hN12 := hf.N_ge12
  have hN16 := hf.N_le16
  have hMN := hf.M_le_N
  have htl := hf.tlOK _ he
  unfold checkTLEntry at htl
  simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at htl
  obtain ⟨⟨hx0, hdy⟩, ⟨hsplit, hmask⟩⟩ := htl
  have hdy_mem : dy ∈ ([0, 1, -1] : List Int) := by
    rcases hdy with (rfl | rfl) | rfl <;> decide
  have hdy_cases : dy = 0 ∨ dy = 1 ∨ dy = -1 := by
    rcases hdy with (h | h) | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr h)
  have hsp : ∀ j : Nat, j ∈ ([0, 1, 2, 3] : List Nat) →
      (0 ≤ (y0 : Int) + (j : Int) * dy ∧ (y0 : Int) + (j : Int) * dy < (cfg.N : Int)) ∧
      (if !cfg.stretch then true
       else if !isTop then
         if x0 + j = 0 then decide ((y0 : Int) + (j : Int) * dy < 8)
         else if x0 + j = 1 then decide ((y0 : Int) + (j : Int) * dy < (cfg.low 1 : Int))
         else decide ((y0 : Int) + (j : Int) * dy < (cfg.K (x0 + j) : Int))
       else
         if x0 + j = 0 then false
         else if x0 + j = 1 then decide (0 ≤ (y0 : Int) + (j : Int) * dy)
         else decide ((cfg.K (x0 + j) : Int) ≤ (y0 : Int) + (j : Int) * dy)) = true := by
    intro j hj
    have h1 := List.all_eq_true.mp hsplit j hj
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h1
    exact h1
  -- Unpack `maskAt0 = some m` into the 4 calls to `projCellB cfg 0 (x0 + j) y0j`
  dsimp only [List.foldl] at hmask
  cases hb0 : projCellB cfg 0 (x0 + 0) ((y0 : Int) + (0 : Nat) * dy).toNat with
  | none => rw [hb0] at hmask; cases hmask
  | some bm0 =>
    rw [hb0] at hmask
    cases hb1 : projCellB cfg 0 (x0 + 1) ((y0 : Int) + (1 : Nat) * dy).toNat with
    | none => rw [hb1] at hmask; cases hmask
    | some bm1 =>
      rw [hb1] at hmask
      cases hb2 : projCellB cfg 0 (x0 + 2) ((y0 : Int) + (2 : Nat) * dy).toNat with
      | none => rw [hb2] at hmask; cases hmask
      | some bm2 =>
        rw [hb2] at hmask
        cases hb3 : projCellB cfg 0 (x0 + 3) ((y0 : Int) + (3 : Nat) * dy).toNat with
        | none => rw [hb3] at hmask; cases hmask
        | some bm3 =>
          rw [hb3] at hmask
          have hm_eq : m = ((0 ||| bm0) ||| bm1) ||| bm2 ||| bm3 := (Option.some.inj hmask).symm
          have hbm : ∀ j : Fin 4, ∃ bmj,
              projCellB cfg 0 (x0 + j.val) ((y0 : Int) + (j.val : Int) * dy).toNat = some bmj ∧
              (∀ k, bmj.testBit k = true → m.testBit k = true) := by
            intro j
            fin_cases j
            · exact ⟨bm0, hb0, fun k hk => by rw [hm_eq]; simp [Nat.testBit_or, hk]⟩
            · exact ⟨bm1, hb1, fun k hk => by rw [hm_eq]; simp [Nat.testBit_or, hk]⟩
            · exact ⟨bm2, hb2, fun k hk => by rw [hm_eq]; simp [Nat.testBit_or, hk]⟩
            · exact ⟨bm3, hb3, fun k hk => by rw [hm_eq]; simp [Nat.testBit_or, hk]⟩
          -- Core per-cell analysis for any `j : Fin 4` and its `bmj`
          have hcell : ∀ (j : Fin 4) (bmj : Nat),
              projCellB cfg 0 (x0 + j.val) ((y0 : Int) + (j.val : Int) * dy).toNat = some bmj →
              let xi := x0 + j.val
              let y0j := ((y0 : Int) + (j.val : Int) * dy).toNat
              let shift : Nat := if cfg.stretch && isTop then D else 0
              (bmj = 0 ∧ stone (R ⟨xi, by have := j.isLt; omega⟩) (y0j + shift) = some .black) ∨
              (bmj = 1 <<< (17 * xi + y0j) ∧ cfg.low xi ≤ y0j ∧ y0j < cfg.low xi + cfg.size xi ∧
               realRow cfg D xi y0j = y0j + shift) := by
            intro j bmj hproj
            have hjmem : j.val ∈ ([0, 1, 2, 3] : List Nat) := by fin_cases j <;> decide
            obtain ⟨⟨hy0_nn, hy0_lt⟩, hspj⟩ := hsp j.val hjmem
            set xi := x0 + j.val
            set y0j := ((y0 : Int) + (j.val : Int) * dy).toNat
            have hy0j_lt : y0j < cfg.N := by omega
            unfold projCellB at hproj
            dsimp only at hproj
            by_cases hw : (xi == 1 && decide (y0j < cfg.low 1 + 0)) = true
            · rw [if_pos hw] at hproj
              simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, Nat.add_zero] at hw
              obtain ⟨hxi1, hy_lt_low⟩ := hw
              by_cases hblk : (y0j % 2 == 1 || y0j + 1 == cfg.low 1 + 0) = true
              · rw [if_pos hblk] at hproj
                have hbm0 : bmj = 0 := (Option.some.inj hproj).symm
                left; refine ⟨hbm0, ?_⟩
                simp only [Bool.or_eq_true, beq_iff_eq, Nat.add_zero] at hblk
                have hfin1 : (⟨xi, by have := j.isLt; omega⟩ : Fin 5) = 1 := Fin.ext hxi1
                rw [hfin1]
                cases hst : cfg.stretch
                · have hD0 := g.hDfix hst; subst hD0
                  simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
                  have hwall := g.col1_wall y0j (by omega)
                  rw [if_neg (by omega)] at hwall; exact hwall
                · cases hisTop : isTop
                  · -- `stretch = true, isTop = false`: col 2 is in the line with `y_2 < K 2 = 7`, so `y0j ≤ 7 < 12 = low 1 - 1`!
                    simp only [Bool.and_false, Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
                    have hj2_mem : (2 - x0) ∈ ([0, 1, 2, 3] : List Nat) := by rcases hx0 with rfl | rfl <;> decide
                    have hsp2 := (hsp (2 - x0) hj2_mem).2
                    have hcol2 : x0 + (2 - x0) = 2 := by omega
                    rw [hcol2, hst, hisTop] at hsp2
                    have hK2 : cfg.K 2 = 7 := by unfold Cfg.K; simp [hst]
                    simp [hK2] at hsp2
                    have hy1_le7 : y0j ≤ 7 := by
                      have hj_eq : j.val + 1 = 2 - x0 := by omega
                      rcases hdy_cases with rfl | rfl | rfl <;> omega
                    have hlow1_13 : cfg.low 1 = 13 := by
                      rw [cfg_low_1]; have hN := hf.nEq; rw [hst] at hN; simp at hN; omega
                    have hodd : y0j % 2 = 1 := by omega
                    have hwall := g.col1_wall y0j (by omega)
                    rw [if_neg (by omega)] at hwall; exact hwall
                  · -- `stretch = true, isTop = true`: `shift = D`, `y0j + D < low 1 + D`!
                    simp only [Bool.and_true, ↓reduceIte]
                    have hDe := g.hDe
                    have hwall := g.col1_wall (y0j + D) (by omega)
                    rw [if_neg (by omega)] at hwall; exact hwall
              · rw [if_neg hblk] at hproj; cases hproj
            · rw [if_neg hw] at hproj
              by_cases hsk : ((xi == 0 && decide (8 ≤ y0j)) ||
                  (cfg.stretch && decide (2 ≤ xi) && decide (cfg.K xi ≤ y0j) && decide (y0j < cfg.K xi + 0))) = true
              · rw [if_pos hsk] at hproj; cases hproj
              · rw [if_neg hsk] at hproj
                have hbm_eq : bmj = 1 <<< (17 * xi + y0j) := by
                  have hinj := (Option.some.inj hproj).symm
                  simpa using hinj
                right
                simp only [Bool.not_eq_true, Bool.and_eq_false_iff, Bool.or_eq_false_iff,
                  beq_eq_false_iff_ne, decide_eq_false_iff_not, Nat.add_zero] at hw hsk
                have hxi5 : xi < 5 := by have := j.isLt; omega
                refine ⟨hbm_eq, ?_, ?_, ?_⟩
                · change cfg.low xi ≤ y0j
                  by_cases h1 : xi = 1
                  · rcases hw with h | h; exact absurd h1 h; rw [h1]; omega
                  · unfold Cfg.low; simp [h1]
                · change y0j < cfg.low xi + cfg.size xi
                  by_cases h0 : xi = 0
                  · rcases hsk.1 with h | h; exact absurd h0 h; rw [h0]; change y0j < 0 + 8; omega
                  · by_cases h1 : xi = 1
                    · rw [h1]; change y0j < (cfg.N - cfg.M) + cfg.M; omega
                    · have : cfg.low xi = 0 ∧ cfg.size xi = cfg.N := by
                        match xi with | 0 | 1 => omega | 2 | 3 | 4 => exact ⟨rfl, rfl⟩ | _ + 5 => omega
                      omega
                · change realRow cfg D xi y0j = y0j + (if cfg.stretch && isTop then D else 0)
                  cases hst : cfg.stretch
                  · have hD0 := g.hDfix hst; subst hD0
                    unfold realRow; simp [hst]
                  · rw [hst] at hspj; simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hspj
                    cases hisTop : isTop
                    · rw [hisTop] at hspj; simp only [Bool.not_false, ↓reduceIte] at hspj
                      simp only [Bool.and_false, Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
                      by_cases h0 : xi = 0
                      · unfold realRow; simp [h0]
                      · by_cases h1 : xi = 1
                        · simp [h1] at hspj
                          rcases hw with h | h; exact absurd h1 h; omega
                        · have hge2 : 2 ≤ xi := by omega
                          simp [h0, h1] at hspj
                          unfold realRow; simp [hst, h1, hge2, show ¬ cfg.K xi ≤ y0j by omega]
                    · rw [hisTop] at hspj; simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hspj
                      simp only [Bool.and_true, ↓reduceIte]
                      by_cases h0 : xi = 0
                      · simp [h0] at hspj
                      · by_cases h1 : xi = 1
                        · unfold realRow; simp [h1]
                        · have hge2 : 2 ≤ xi := by omega
                          simp [h0, h1] at hspj
                          unfold realRow; simp [hst, h1, hge2, show cfg.K xi ≤ y0j by omega]
          refine ⟨hx0, hdy_mem, ?_, ?_⟩
          · intro j
            dsimp only
            have hjmem : j.val ∈ ([0, 1, 2, 3] : List Nat) := by fin_cases j <;> decide
            obtain ⟨⟨hy0_nn, hy0_lt⟩, _⟩ := hsp j.val hjmem
            obtain ⟨bmj, hproj, hsub⟩ := hbm j
            refine ⟨hy0_nn, ?_, ?_, ?_⟩
            · omega
            · split <;> omega
            · rcases hcell j bmj hproj with ⟨_, hst⟩ | ⟨hbm_eq, hy0', hy1', hrr⟩
              · exact Or.inl ⟨by have := j.isLt; omega, hst⟩
              · right; refine ⟨hy0', hy1', hrr, hsub _ (by rw [hbm_eq, testBit_one_shl_op]; simp)⟩
          · intro k hk
            rw [hm_eq] at hk
            simp only [Nat.testBit_or, Nat.zero_testBit, Bool.false_or, Bool.or_eq_true] at hk
            have hpick : ∃ j : Fin 4, ∃ bmj,
                projCellB cfg 0 (x0 + j.val) ((y0 : Int) + (j.val : Int) * dy).toNat = some bmj ∧
                bmj.testBit k = true := by
              rcases hk with ((h0 | h1) | h2) | h3
              · exact ⟨0, bm0, hb0, h0⟩
              · exact ⟨1, bm1, hb1, h1⟩
              · exact ⟨2, bm2, hb2, h2⟩
              · exact ⟨3, bm3, hb3, h3⟩
            obtain ⟨j, bmj, hproj, hbk⟩ := hpick
            rcases hcell j bmj hproj with ⟨rfl, _⟩ | ⟨rfl, hy0', hy1', hrr⟩
            · rw [Nat.zero_testBit] at hbk; cases hbk
            · rw [testBit_one_shl_op, decide_eq_true_eq] at hbk
              exact ⟨j, hbk.symm, hy0', hy1', hrr⟩

/-! ## Exit B: Immediate Black 4-in-a-row -/

theorem stop_B_sound (g : BoardGeom cfg D R r) {out : Nat}
    (h1 : 0 < out) (h2 : out ≤ cfg.nB)
    (hm : Nat.land (nthNat cfg.B (out - 1)) (Rec.bMask cfg r) = nthNat cfg.B (out - 1)) :
    HasFour (cfg.N + D) R .black := by
  have hf := g.facts
  have hN12 := hf.N_ge12
  have hMN := hf.M_le_N
  have hidx : out - 1 < cfg.B.length := by rw [← hf.nBEq]; omega
  set m := nthNat cfg.B (out - 1)
  have hm_mem : m ∈ cfg.B := nthNat_mem hidx
  have hbit : ∀ k, m.testBit k = true → (Rec.bMask cfg r).testBit k = true := by
    intro k hk
    have := congrArg (fun x => x.testBit k) hm
    change (m &&& Rec.bMask cfg r).testBit k = m.testBit k at this
    rw [Nat.testBit_and, hk, Bool.true_and] at this; exact this
  rcases hf.bOK m hm_mem with ⟨e, he, hem⟩ | hv
  · -- Static `TL` non-vertical Black 4-in-a-row
    obtain ⟨hx0, hdy_mem, hcells, _⟩ := g.tl_allD_cells he
    rcases e with ⟨me, x0, y0, dy, isTop⟩
    dsimp only at hem hx0 hdy_mem hcells
    subst hem
    set shift : Nat := if cfg.stretch && isTop then D else 0
    have hdir : HasFourDir (cfg.N + D) R .black (x0 : Int) ((y0 + shift : Nat) : Int) 1 dy := by
      intro j
      obtain ⟨hnn, hy_eq, hlt, ⟨hlt5, hst⟩ | ⟨hy0', hy1', hrr, hmtb⟩⟩ := hcells j
      · have hxf : (x0 : Int) + (j.val : Int) * 1 = ((⟨x0 + j.val, hlt5⟩ : Fin 5).val : Int) := by simp
        have hyf : ((y0 + shift : Nat) : Int) + (j.val : Int) * dy =
            ((((y0 : Int) + (j.val : Int) * dy).toNat + shift : Nat) : Int) := by omega
        rw [hxf, hyf, cellAtInt_fin _ _ _ (by omega) (by omega), Int.toNat_natCast]
        exact hst
      · have hbtb := hbit _ hmtb
        have hst := g.testBit_bMask_vis ⟨x0 + j.val, by have := j.isLt; omega⟩
          ((y0 : Int) + (j.val : Int) * dy).toNat hy0' hy1'
        rw [hbtb] at hst
        have hb' := of_decide_eq_true hst.symm
        rw [hrr] at hb'
        have hxf : (x0 : Int) + (j.val : Int) * 1 = ((⟨x0 + j.val, by have := j.isLt; omega⟩ : Fin 5).val : Int) := by simp
        have hyf : ((y0 + shift : Nat) : Int) + (j.val : Int) * dy =
            ((((y0 : Int) + (j.val : Int) * dy).toNat + shift : Nat) : Int) := by omega
        rw [hxf, hyf, cellAtInt_fin _ _ _ (by omega) (by omega), Int.toNat_natCast]
        exact hb'
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hdy_mem
    rcases hdy_mem with rfl | rfl | rfl
    · exact Or.inr (Or.inl ⟨(x0 : Int), ((y0 + shift : Nat) : Int), hdir⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨(x0 : Int), ((y0 + shift : Nat) : Int), hdir⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨(x0 : Int), ((y0 + shift : Nat) : Int), hdir⟩))
  · -- Vertical Black 4-in-a-row from `validVertBMasks cfg`
    unfold validVertBMasks at hv
    have hstd : m ∈ ([0, 1, 2, 3, 4] : List Nat).flatMap (fun i =>
        (List.range cfg.N).filterMap fun r0 =>
          if cfg.low i ≤ r0 && r0 + 3 < cfg.low i + cfg.size i &&
             !(cfg.stretch && 2 ≤ i && r0 < cfg.K i && cfg.K i ≤ r0 + 3) then
            some (15 <<< (17 * i + r0))
          else none) → HasFour (cfg.N + D) R .black := by
      intro hmem
      rw [List.mem_flatMap] at hmem
      obtain ⟨i, hi_mem, hr_mem⟩ := hmem
      have hi5 : i < 5 := by simp only [List.mem_cons, List.mem_nil_iff, or_false] at hi_mem; omega
      rw [List.mem_filterMap] at hr_mem
      obtain ⟨r0, _, hcond⟩ := hr_mem
      split at hcond
      · next hok =>
        have hmeq : m = 15 <<< (17 * i + r0) := (Option.some.inj hcond).symm
        simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at hok
        obtain ⟨⟨hlow, hhi⟩, hnoseam⟩ := hok
        have hreal4 : ∀ k : Fin 4, realRow cfg D i (r0 + k.val) = realRow cfg D i r0 + k.val := by
          intro k
          unfold realRow
          by_cases h1 : i = 1
          · simp [h1]; omega
          · cases hst : cfg.stretch
            · simp [h1, hst]
            · by_cases h2 : 2 ≤ i
              · by_cases hK : cfg.K i ≤ r0
                · simp [h1, hst, h2, hK, show cfg.K i ≤ r0 + k.val by omega]; omega
                · have hK3 : r0 + 3 < cfg.K i := by
                    by_contra hge
                    have : (cfg.stretch && decide (2 ≤ i) && decide (r0 < cfg.K i) && decide (cfg.K i ≤ r0 + 3)) = true := by
                      simp [hst, h2, show r0 < cfg.K i by omega, show cfg.K i ≤ r0 + 3 by omega]
                    rw [this] at hnoseam; cases hnoseam
                  have hklt := k.isLt
                  simp [h1, hst, h2, show ¬ cfg.K i ≤ r0 by omega, show ¬ cfg.K i ≤ r0 + k.val by omega]
              · simp [h1, hst, h2]
        have hdir : HasFourDir (cfg.N + D) R .black (i : Int) (realRow cfg D i r0 : Int) 0 1 := by
          intro k
          have hklt := k.isLt
          have hmtb : m.testBit (17 * i + (r0 + k.val)) = true := by
            rw [hmeq, Nat.testBit_shiftLeft]
            rw [decide_eq_true (by omega), Bool.true_and, show 17 * i + (r0 + k.val) - (17 * i + r0) = k.val by omega]
            fin_cases k <;> decide
          have hbtb := hbit _ hmtb
          have hst := g.testBit_bMask_vis ⟨i, hi5⟩ (r0 + k.val)
            (by change cfg.low i ≤ r0 + k.val; omega) (by change r0 + k.val < cfg.low i + cfg.size i; omega)
          rw [hbtb] at hst
          have hb' := of_decide_eq_true hst.symm
          rw [hreal4 k] at hb'
          have hltH := realRow_lt_H hf D i (r0 + k.val) hi5 (by omega) (by omega)
          rw [hreal4 k] at hltH
          have hx' : (i : Int) + (k.val : Int) * 0 = ((⟨i, hi5⟩ : Fin 5).val : Int) := by simp
          have hy' : (realRow cfg D i r0 : Int) + (k.val : Int) * 1 = ((realRow cfg D i r0 + k.val : Nat) : Int) := by omega
          rw [hx', hy', cellAtInt_fin _ _ _ (by omega) (by omega), Int.toNat_natCast]
          exact hb'
        exact Or.inl ⟨(i : Int), (realRow cfg D i r0 : Int), hdir⟩
      · cases hcond
    by_cases hM3 : (cfg.M == 3) = true
    · rw [if_pos hM3] at hv
      have hM : cfg.M = 3 := beq_iff_eq.mp hM3
      rcases List.mem_cons.mp hv with hm_eq | hrest
      · -- `mid` wall+2 suffix vertical 4 in column 1: rows `wallLen - 2, wallLen - 1, wallLen, wallLen + 1`!
        rw [hm_eq] at hbit
        have hlow1 : cfg.low 1 = cfg.N - 3 := by rw [cfg_low_1, hM]
        have hlow_ge : 9 ≤ cfg.low 1 := by have := hf.low1_ge11; omega
        have hNe := hf.nEven
        have hDe := g.hDe
        set wLen := cfg.low 1 + D
        have hb_vis0 : stone (R 1) wLen = some .black := by
          have htb : ((1 <<< (17 + cfg.N - 3)) ||| (1 <<< (17 + cfg.N - 2))).testBit (17 * 1 + cfg.low 1) = true := by
            rw [Nat.testBit_or, testBit_one_shl_op, decide_eq_true (by omega)]; rfl
          have hst := g.testBit_bMask_vis 1 (cfg.low 1) (le_refl _) (by change cfg.low 1 < cfg.low 1 + cfg.M; omega)
          change (Rec.bMask cfg r).testBit (17 * 1 + cfg.low 1) = _ at hst
          rw [hbit _ htb] at hst
          have hb' := of_decide_eq_true hst.symm
          change stone (R 1) (realRow cfg D 1 (cfg.low 1)) = some .black at hb'
          have hrr : realRow cfg D 1 (cfg.low 1) = wLen := by unfold realRow; simp [wLen]
          rwa [hrr] at hb'
        have hb_vis1 : stone (R 1) (wLen + 1) = some .black := by
          have htb : ((1 <<< (17 + cfg.N - 3)) ||| (1 <<< (17 + cfg.N - 2))).testBit (17 * 1 + (cfg.low 1 + 1)) = true := by
            rw [Nat.testBit_or, testBit_one_shl_op, testBit_one_shl_op,
              decide_eq_true (by omega : 17 + cfg.N - 2 = 17 * 1 + (cfg.low 1 + 1))]; simp
          have hst := g.testBit_bMask_vis 1 (cfg.low 1 + 1) (by change cfg.low 1 ≤ cfg.low 1 + 1; omega)
            (by change cfg.low 1 + 1 < cfg.low 1 + cfg.M; omega)
          change (Rec.bMask cfg r).testBit (17 * 1 + (cfg.low 1 + 1)) = _ at hst
          rw [hbit _ htb] at hst
          have hb' := of_decide_eq_true hst.symm
          change stone (R 1) (realRow cfg D 1 (cfg.low 1 + 1)) = some .black at hb'
          have hrr : realRow cfg D 1 (cfg.low 1 + 1) = wLen + 1 := by unfold realRow; simp [wLen]; omega
          rwa [hrr] at hb'
        have hb_w2 : stone (R 1) (wLen - 2) = some .black := by
          have hw := g.col1_wall (wLen - 2) (by omega)
          rw [if_neg (by omega)] at hw; exact hw
        have hb_w1 : stone (R 1) (wLen - 1) = some .black := by
          have hw := g.col1_wall (wLen - 1) (by omega)
          rw [if_neg (by omega)] at hw; exact hw
        refine Or.inl ⟨1, ((wLen - 2 : Nat) : Int), ?_⟩
        intro k
        fin_cases k
        · dsimp only
          rw [show (1 : Int) + (0 : Nat) * 0 = ((1 : Fin 5).val : Int) by decide,
              show ((wLen - 2 : Nat) : Int) + (0 : Nat) * 1 = ((wLen - 2 : Nat) : Int) by simp]
          rw [cellAtInt_fin _ 1 _ (by omega) (by omega), Int.toNat_natCast]; exact hb_w2
        · dsimp only
          rw [show (1 : Int) + (1 : Nat) * 0 = ((1 : Fin 5).val : Int) by decide,
              show ((wLen - 2 : Nat) : Int) + (1 : Nat) * 1 = ((wLen - 1 : Nat) : Int) by omega]
          rw [cellAtInt_fin _ 1 _ (by omega) (by omega), Int.toNat_natCast]; exact hb_w1
        · dsimp only
          rw [show (1 : Int) + (2 : Nat) * 0 = ((1 : Fin 5).val : Int) by decide,
              show ((wLen - 2 : Nat) : Int) + (2 : Nat) * 1 = (wLen : Int) by omega]
          rw [cellAtInt_fin _ 1 _ (by omega) (by omega), Int.toNat_natCast]; exact hb_vis0
        · dsimp only
          rw [show (1 : Int) + (3 : Nat) * 0 = ((1 : Fin 5).val : Int) by decide,
              show ((wLen - 2 : Nat) : Int) + (3 : Nat) * 1 = ((wLen + 1 : Nat) : Int) by omega]
          rw [cellAtInt_fin _ 1 _ (by omega) (by omega), Int.toNat_natCast]; exact hb_vis1
      · exact hstd hrest
    · rw [if_neg hM3] at hv; exact hstd hv

/-! ## Exit C: Single-odd-column Claim (`76 ≤ out ≤ 80`) -/

theorem stop_C_sound (g : BoardGeom cfg D R r)
    (htm : toMove R = .white) (hnw : ¬ HasFour (cfg.N + D) R .white) (hnb : ¬ HasFour (cfg.N + D) R .black)
    (h0e : 8 ≤ (R 0).length → (R 0).length % 2 = 0 ∧ (8 < (R 0).length ∨ stone (R 0) 7 = some .black))
    (hgapTop : cfg.stretch = true → ∀ c : Fin 5, 2 ≤ c.val →
      cfg.K c.val ≤ (R c).length → (R c).length ≤ cfg.K c.val + D →
      stone (R c) ((R c).length - 1) = some .black)
    (hntr : ntrOK cfg r = true)
    {t : Fin 5} (hodd : colIsOdd cfg r t.val = true)
    (hd0 : listAllDanger0 (Rec.bMask cfg r)
      (Nat.land (cfg.evenM t.val) (Nat.xor cfg.allMask (Rec.occMask cfg r))) cfg.W0 = true)
    (hd1 : listAllDanger1 (Rec.bMask cfg r)
      (Nat.land (Nat.land (Nat.lor (Nat.xor (Rec.occMask cfg r) (Rec.bMask cfg r)) (Rec.nextMask cfg r))
        (Nat.lor cfg.floorMask (Nat.shiftLeft (Nat.xor (Rec.occMask cfg r) (Rec.bMask cfg r)) 1)))
        cfg.nonFirstMask)
      (Nat.land (cfg.evenM t.val) (Nat.xor cfg.allMask (Rec.occMask cfg r))) cfg.W1 = true) :
    Safe (cfg.N + D) R := by
  have hf := g.facts
  have hH : (cfg.N + D) % 2 = 0 := by have := hf.nEven; have := g.hDe; omega
  have htOdd : (R t).length % 2 = 1 := of_decide_eq_true ((g.colIsOdd_iff t (fun _ h => (h0e h).1)).symm.trans hodd)
  have hvt := g.valid t
  apply claim_safe hH t htm hnw hnb g.valid (by omega)
  · exact g.ntrOK_implies_noTopThree h0e hgapTop hntr
  · intro c row hcell dy hdy ia
    rcases g.line_danger_covered h0e hgapTop hd0 hd1 hcell hdy ia with
      ⟨j, hb⟩ | ⟨j, hoob⟩ | ⟨j, cj, yv, hxj, hyj, hy0, hy1, hze⟩
    · exact ⟨j, Or.inl hb⟩
    · exact ⟨j, Or.inr (Or.inr hoob)⟩
    · refine ⟨j, Or.inr (Or.inl ?_)⟩
      change ((cfg.evenM t.val) &&& (cfg.allMask ^^^ Rec.occMask cfg r)).testBit (17 * cj.val + yv) = true at hze
      rw [Nat.testBit_and, Bool.and_eq_true] at hze
      obtain ⟨hev, hemp⟩ := hze
      rw [testBit_evenM cfg hf t cj yv hy0 hy1, Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq] at hev
      obtain ⟨rfl, hyv_ev⟩ := hev
      change (Nat.xor cfg.allMask (Rec.occMask cfg r)).testBit (17 * cj.val + yv) = true at hemp
      rw [g.testBit_empMask_vis cj yv hy0 hy1, decide_eq_true_eq] at hemp
      have hrm : realRow cfg D cj.val yv % 2 = 0 := by rw [realRow_mod2 cfg g.hDe]; exact hyv_ev
      have hstrict : (R cj).length < realRow cfg D cj.val yv := by omega
      unfold Claimed
      exact ⟨hxj, by omega, by omega⟩

/-! ## Exit L: Static Black Threat + Even-Column Guard (`81 ≤ out < 81 + cfg.nTL`) -/

theorem stop_L_sound (g : BoardGeom cfg D R r)
    (htm : toMove R = .white) (hnw : ¬ HasFour (cfg.N + D) R .white) (hnb : ¬ HasFour (cfg.N + D) R .black)
    (h0e : 8 ≤ (R 0).length → (R 0).length % 2 = 0 ∧ (8 < (R 0).length ∨ stone (R 0) 7 = some .black))
    (hgapTop : cfg.stretch = true → ∀ c : Fin 5, 2 ≤ c.val →
      cfg.K c.val ≤ (R c).length → (R c).length ≤ cfg.K c.val + D →
      stone (R c) ((R c).length - 1) = some .black)
    (hntr : ntrOK cfg r = true)
    {tlIdx : Nat} (htl_lt : tlIdx < cfg.nTL)
    (hhole_nz : Nat.land (nthTLMask cfg.TL tlIdx) (Nat.xor cfg.allMask (Rec.bMask cfg r)) ≠ 0)
    (hhole_nw : Nat.land (Nat.land (nthTLMask cfg.TL tlIdx) (Nat.xor cfg.allMask (Rec.bMask cfg r)))
      (Nat.xor (Rec.occMask cfg r) (Rec.bMask cfg r)) = 0)
    (hhole_pow : Nat.land (Nat.land (nthTLMask cfg.TL tlIdx) (Nat.xor cfg.allMask (Rec.bMask cfg r)))
      (Nat.sub (Nat.land (nthTLMask cfg.TL tlIdx) (Nat.xor cfg.allMask (Rec.bMask cfg r))) 1) = 0)
    (htOddB : colIsOdd cfg r (singleBitCol (Nat.land (nthTLMask cfg.TL tlIdx) (Nat.xor cfg.allMask (Rec.bMask cfg r)))) = true)
    (hhole_ev : Nat.land (Nat.land (nthTLMask cfg.TL tlIdx) (Nat.xor cfg.allMask (Rec.bMask cfg r)))
      (cfg.evenM (singleBitCol (Nat.land (nthTLMask cfg.TL tlIdx) (Nat.xor cfg.allMask (Rec.bMask cfg r))))) ≠ 0)
    (hd0 : listAllDanger0 (Rec.bMask cfg r)
      (Nat.land (Nat.lor (Nat.lor (guardMask cfg r)
        (cfg.evenM (singleBitCol (Nat.land (nthTLMask cfg.TL tlIdx) (Nat.xor cfg.allMask (Rec.bMask cfg r))))))
        (Nat.land (cfg.cellsM (singleBitCol (Nat.land (nthTLMask cfg.TL tlIdx) (Nat.xor cfg.allMask (Rec.bMask cfg r)))))
          (Nat.xor cfg.allMask (Nat.sub (Nat.land (nthTLMask cfg.TL tlIdx) (Nat.xor cfg.allMask (Rec.bMask cfg r))) 1))))
        (Nat.xor cfg.allMask (Rec.occMask cfg r))) cfg.W0 = true)
    (hd1 : listAllDanger1 (Rec.bMask cfg r)
      (Nat.land (Nat.land (Nat.lor (Nat.xor (Rec.occMask cfg r) (Rec.bMask cfg r)) (Rec.nextMask cfg r))
        (Nat.lor cfg.floorMask (Nat.shiftLeft (Nat.xor (Rec.occMask cfg r) (Rec.bMask cfg r)) 1)))
        cfg.nonFirstMask)
      (Nat.land (Nat.lor (Nat.lor (guardMask cfg r)
        (cfg.evenM (singleBitCol (Nat.land (nthTLMask cfg.TL tlIdx) (Nat.xor cfg.allMask (Rec.bMask cfg r))))))
        (Nat.land (cfg.cellsM (singleBitCol (Nat.land (nthTLMask cfg.TL tlIdx) (Nat.xor cfg.allMask (Rec.bMask cfg r)))))
          (Nat.xor cfg.allMask (Nat.sub (Nat.land (nthTLMask cfg.TL tlIdx) (Nat.xor cfg.allMask (Rec.bMask cfg r))) 1))))
        (Nat.xor cfg.allMask (Rec.occMask cfg r))) cfg.W1 = true) :
    Safe (cfg.N + D) R := by
  have hf := g.facts
  have hH : (cfg.N + D) % 2 = 0 := by have := hf.nEven; have := g.hDe; omega
  set m := nthTLMask cfg.TL tlIdx
  set b := Rec.bMask cfg r
  set hole := Nat.land m (Nat.xor cfg.allMask b)
  obtain ⟨e, he, hem⟩ := nthTLMask_mem (by rw [← hf.nTLEq]; exact htl_lt)
  obtain ⟨hx0, hdy_mem, hcells, hbits⟩ := g.tl_allD_cells he
  rcases e with ⟨me, x0, y0, dy, isTop⟩
  dsimp only at hem hx0 hdy_mem hcells hbits
  have hme_eq : me = m := hem
  subst hme_eq
  obtain ⟨k, hk_eq⟩ := exists_shl_of_land_sub_one_zero hole hhole_nz hhole_pow
  have hk_in_hole : hole.testBit k = true := by rw [hk_eq, testBit_one_shl_op]; simp
  have hmk : m.testBit k = true := by
    change (m &&& (cfg.allMask ^^^ b)).testBit k = true at hk_in_hole
    rw [Nat.testBit_and, Bool.and_eq_true] at hk_in_hole; exact hk_in_hole.1
  obtain ⟨tk, hk_form, hρ0, hρ1, hρ_rr⟩ := hbits k hmk
  set ρv := ((y0 : Int) + (tk.val : Int) * dy).toNat
  set shift : Nat := if cfg.stretch && isTop then D else 0
  set ρ := realRow cfg D (x0 + tk.val) ρv
  have ht_lt : x0 + tk.val < 5 := by have := tk.isLt; omega
  let t : Fin 5 := ⟨x0 + tk.val, ht_lt⟩
  have hρv17 : ρv < 17 := vis_y_lt_17 hf t ρv hρ1
  have hk85 : k < 85 := by rw [hk_form]; omega
  have hbk_false : b.testBit k = false := by
    change (m &&& (cfg.allMask ^^^ b)).testBit k = true at hk_in_hole
    have ha : cfg.allMask.testBit k = true := by
      rw [hf.allEq]; change (lowBits 85).testBit k = true; rw [testBit_lowBits, decide_eq_true hk85]
    rw [Nat.testBit_and, Nat.testBit_xor, hmk, ha, Bool.true_and] at hk_in_hole
    cases h' : b.testBit k <;> simp_all
  have ht_eq : singleBitCol hole = t.val := by
    rw [hk_eq, singleBitCol_shl hk85, hk_form]; change (17 * t.val + ρv) / 17 = t.val; omega
  rw [ht_eq] at htOddB hhole_ev hd0 hd1
  have htOdd : (R t).length % 2 = 1 := of_decide_eq_true ((g.colIsOdd_iff t (fun _ h => (h0e h).1)).symm.trans htOddB)
  have hρv_ev : ρv % 2 = 0 := by
    obtain ⟨p, hp1, hp2⟩ := exists_testBit_of_land_ne_zero hhole_ev
    rw [hk_eq, testBit_one_shl_op, decide_eq_true_eq] at hp1
    subst hp1
    rw [hk_form, testBit_evenM cfg hf t t ρv hρ0 hρ1] at hp2
    simp only [decide_true, Bool.true_and, decide_eq_true_eq] at hp2; exact hp2
  have hρ_ev : ρ % 2 = 0 := by rw [realRow_mod2 cfg g.hDe]; exact hρv_ev
  have hρ_lt : ρ < cfg.N + D := realRow_lt_H hf D t.val ρv t.isLt hρ0 hρ1
  -- Hole is not White and not Black, so it is empty (`(R t).length ≤ ρ`), and odd ≠ even gives `<`!
  have hρ_gt : (R t).length < ρ := by
    have hw_f : (Nat.xor (Rec.occMask cfg r) b).testBit k = false :=
      testBit_land_eq_zero hhole_nw k hk_in_hole
    have hocc_f : (Rec.occMask cfg r).testBit k = false := by
      change (Rec.occMask cfg r ^^^ b).testBit k = false at hw_f
      rw [Nat.testBit_xor, hbk_false, Bool.xor_false] at hw_f; exact hw_f
    rw [hk_form, g.testBit_occMask_vis t ρv hρ0 hρ1, decide_eq_false_iff_not] at hocc_f
    change ¬ ρ < (R t).length at hocc_f
    omega
  -- All other 3 cells of the `TL` line are already Black!
  have hthreat : ∀ j : Fin 4, j ≠ tk →
      cellAtInt (cfg.N + D) R ((x0 : Int) + (j : Int) * 1) (((y0 + shift : Nat) : Int) + (j : Int) * dy) = some .black := by
    intro j hjne
    obtain ⟨hnn, hy_eq, hlt, ⟨hlt5, hst⟩ | ⟨hy0', hy1', hrr, hmtb⟩⟩ := hcells j
    · have hxf : (x0 : Int) + (j.val : Int) * 1 = ((⟨x0 + j.val, hlt5⟩ : Fin 5).val : Int) := by simp
      have hyf : ((y0 + shift : Nat) : Int) + (j.val : Int) * dy =
          ((((y0 : Int) + (j.val : Int) * dy).toNat + shift : Nat) : Int) := by omega
      rw [hxf, hyf, cellAtInt_fin _ _ _ (by omega) (by omega), Int.toNat_natCast]; exact hst
    · set kj := 17 * (x0 + j.val) + ((y0 : Int) + (j.val : Int) * dy).toNat
      have hne_k : kj ≠ k := by
        intro hEq
        have hj17 : ((y0 : Int) + (j.val : Int) * dy).toNat < 17 :=
          vis_y_lt_17 hf ⟨x0 + j.val, by have := j.isLt; omega⟩ _ hy1'
        have : x0 + j.val = x0 + tk.val := by rw [hk_form] at hEq; omega
        exact hjne (Fin.ext (by omega))
      have hkj85 : kj < 85 := by
        have hj17 : ((y0 : Int) + (j.val : Int) * dy).toNat < 17 :=
          vis_y_lt_17 hf ⟨x0 + j.val, by have := j.isLt; omega⟩ _ hy1'
        have := j.isLt; omega
      have hhole_f : hole.testBit kj = false := by
        rw [hk_eq, testBit_one_shl_op, decide_eq_false (Ne.symm hne_k)]
      have hb_t : b.testBit kj = true := by
        change (m &&& (cfg.allMask ^^^ b)).testBit kj = false at hhole_f
        have ha : cfg.allMask.testBit kj = true := by
          rw [hf.allEq]; change (lowBits 85).testBit kj = true; rw [testBit_lowBits, decide_eq_true hkj85]
        rw [Nat.testBit_and, Nat.testBit_xor, hmtb, ha, Bool.true_and] at hhole_f
        cases h' : b.testBit kj <;> simp_all
      have hst := g.testBit_bMask_vis ⟨x0 + j.val, by have := j.isLt; omega⟩ _ hy0' hy1'
      rw [hb_t] at hst
      have hb' := of_decide_eq_true hst.symm
      rw [hrr] at hb'
      have hxf : (x0 : Int) + (j.val : Int) * 1 = ((⟨x0 + j.val, by have := j.isLt; omega⟩ : Fin 5).val : Int) := by simp
      have hyf : ((y0 + shift : Nat) : Int) + (j.val : Int) * dy =
          ((((y0 : Int) + (j.val : Int) * dy).toNat + shift : Nat) : Int) := by omega
      rw [hxf, hyf, cellAtInt_fin _ _ _ (by omega) (by omega), Int.toNat_natCast]; exact hb'
  have htk_x : (x0 : Int) + (tk : Int) * 1 = (t.val : Int) := by dsimp [t]; omega
  have htk_y : ((y0 + shift : Nat) : Int) + (tk : Int) * dy = (ρ : Int) := by
    have hnn := (hcells tk).1
    have : ρ = ρv + shift := hρ_rr
    omega
  apply longThreat_safe hH t ρ (x0 : Int) ((y0 + shift : Nat) : Int) dy tk
    htm hnw hnb g.valid htOdd hρ_gt hρ_lt hρ_ev hdy_mem htk_x htk_y hthreat
  · exact g.ntrOK_implies_noTopThree h0e hgapTop hntr
  · intro c row hcell dy' hdy' ia
    rcases g.line_danger_covered h0e hgapTop hd0 hd1 hcell hdy' ia with
      ⟨j, hb⟩ | ⟨j, hoob⟩ | ⟨j, cj, yv, hxj, hyj, hy0, hy1, hze⟩
    · exact ⟨j, Or.inl hb⟩
    · exact ⟨j, Or.inr (Or.inr hoob)⟩
    · refine ⟨j, Or.inr (Or.inl ?_)⟩
      change ((((guardMask cfg r ||| cfg.evenM t.val) |||
        (cfg.cellsM t.val &&& (cfg.allMask ^^^ (hole - 1)))) &&&
        (cfg.allMask ^^^ Rec.occMask cfg r))).testBit (17 * cj.val + yv) = true at hze
      rw [Nat.testBit_and, Bool.and_eq_true] at hze
      obtain ⟨hprot, hemp⟩ := hze
      change (Nat.xor cfg.allMask (Rec.occMask cfg r)).testBit (17 * cj.val + yv) = true at hemp
      rw [g.testBit_empMask_vis cj yv hy0 hy1, decide_eq_true_eq] at hemp
      rw [Nat.testBit_or, Nat.testBit_or, Bool.or_eq_true, Bool.or_eq_true] at hprot
      unfold LClaimed
      rcases hprot with (hgd | hev) | habv
      · -- Guard column `cj` (initially even height, odd row `yv`)
        rw [testBit_guardMask cfg r hf cj yv hy0 hy1, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at hgd
        obtain ⟨heven_col, hyv_odd⟩ := hgd
        have hcEven : (R cj).length % 2 = 0 := by
          have h := of_decide_eq_false ((g.colIsOdd_iff cj (fun _ h => (h0e h).1)).symm.trans heven_col)
          omega
        have hrm : realRow cfg D cj.val yv % 2 = 1 := by rw [realRow_mod2 cfg g.hDe]; exact hyv_odd
        dsimp only; exact Or.inr (Or.inr ⟨cj, hxj, decide_eq_true hcEven, by omega, by omega⟩)
      · -- Even row in `t`
        rw [testBit_evenM cfg hf t cj yv hy0 hy1, Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq] at hev
        obtain ⟨rfl, hyv_ev⟩ := hev
        have hrm : realRow cfg D t.val yv % 2 = 0 := by rw [realRow_mod2 cfg g.hDe]; exact hyv_ev
        dsimp only; exact Or.inl ⟨hxj, by omega, by omega⟩
      · -- Cell in `t` at or above `ρ`!
        rw [Nat.testBit_and, Bool.and_eq_true, testBit_cellsM cfg hf t cj yv hy0 hy1, decide_eq_true_eq] at habv
        obtain ⟨rfl, hge_k⟩ := habv
        rw [hf.allEq, hk_eq] at hge_k
        change (lowBits 85 ^^^ lowBits k).testBit (17 * t.val + yv) = true at hge_k
        rw [Nat.testBit_xor, testBit_lowBits, testBit_lowBits] at hge_k
        have hlt85 : 17 * t.val + yv < 85 := by have := vis_y_lt_17 hf t yv hy1; have := t.isLt; omega
        rw [decide_eq_true hlt85, Bool.true_xor, Bool.not_eq_true', decide_eq_false_iff_not] at hge_k
        have hyv_ge : ρv ≤ yv := by rw [hk_form] at hge_k; omega
        have hrr_ge : ρ ≤ realRow cfg D t.val yv := realRow_mono D t.val ρv yv hyv_ge
        dsimp only; exact Or.inr (Or.inl ⟨hxj, by omega⟩)

/-! ## Exit D: Moving Diagonal (`116 ≤ out ≤ 119`) -/

/-- Soundness of `chkCol` inside the moving-diagonal exit (`116 ≤ out ≤ 119`). -/
theorem movingDiag_col_sound (g : BoardGeom cfg D R r)
    (hst : cfg.stretch = true) {i : Fin 5} (hi24 : i.val = 2 ∨ i.val = 4)
    {jCol : Nat} {pivot9 : Bool} {ri : Nat}
    (hri_ev : ri % 2 = 0)
    (hri_range : (i.val = jCol → 8 ≤ ri ∧ ri ≤ 8 + D) ∧
                 (i.val ≠ jCol → pivot9 = true → 8 ≤ ri ∧ ri ≤ 6 + D) ∧
                 (i.val ≠ jCol → pivot9 = false → ri = 6)) :
    let useGap : Bool := decide (i.val = jCol) || pivot9
    let v : Nat := if i.val = jCol then Nat.shiftLeft 1 (17 * i.val + 8)
                   else if pivot9 then 0 else Nat.shiftLeft 1 (17 * i.val + 6)
    let b := Rec.bMask cfg r
    let w := Nat.xor (Rec.occMask cfg r) b
    let s : Nat :=
      if !(Nat.beq (Nat.land v w) 0) || (useGap && Nat.beq (Nat.land (Nat.shiftRight r.d i.val) 1) 1) then 0
      else if !(Nat.beq (Nat.land v (Nat.xor cfg.allMask b)) 0) || (useGap && Nat.ble (r.ht i.val) 7) then 2
      else 1
    (s = 1 → stone (R i) ri = some .black) ∧
    (s = 2 → stone (R i) ri = some .black ∨ (R i).length ≤ ri) := by
  intro useGap v b w s
  have hf := g.facts
  have hN12 := hf.N_ge12
  have hDe := g.hDe
  have hKi : cfg.K i.val = 7 := by
    rcases fin5_cases' i with rfl | rfl | rfl | rfl | rfl <;> unfold Cfg.K <;> simp [hst] at hi24 ⊢
  have hlow0 : cfg.low i.val = 0 := by
    rcases fin5_cases' i with rfl | rfl | rfl | rfl | rfl <;> simp [Cfg.low] at hi24 ⊢
  have hsizeN : cfg.size i.val = cfg.N := by
    rcases fin5_cases' i with rfl | rfl | rfl | rfl | rfl <;> simp [Cfg.size] at hi24 ⊢
  have hnot0_of_s : ∀ (h12 : s = 1 ∨ s = 2),
      Nat.land v w = 0 ∧ (useGap = true → r.d.testBit i.val = false) := by
    intro h12
    have hs0 : s ≠ 0 := by rcases h12 with h | h <;> omega
    have hcond0 : (!(Nat.beq (Nat.land v w) 0) || (useGap && Nat.beq (Nat.land (Nat.shiftRight r.d i.val) 1) 1)) = false := by
      cases h' : (!(Nat.beq (Nat.land v w) 0) || (useGap && Nat.beq (Nat.land (Nat.shiftRight r.d i.val) 1) 1))
      · rfl
      · exfalso; apply hs0; dsimp only [s]; rw [if_pos h']
    simp only [Bool.or_eq_false_iff, Bool.not_eq_false', Bool.and_eq_false_iff] at hcond0
    refine ⟨Nat.eq_of_beq_eq_true hcond0.1, fun hug => ?_⟩
    rcases hcond0.2 with hf' | hf'
    · rw [hug] at hf'; cases hf'
    · change (Nat.beq ((r.d >>> i.val) &&& 1) 1) = false at hf'
      cases h' : r.d.testBit i.val
      · rfl
      · have : ((r.d >>> i.val) &&& 1) = 1 := (testBit_iff_shr_and_one r.d i.val).mp h'
        rw [this] at hf'; cases hf'
  have hs1_cond : s = 1 →
      Nat.land v (Nat.xor cfg.allMask b) = 0 ∧ (useGap = true → 7 < r.ht i.val) := by
    intro hs1
    have h0 : (!(Nat.beq (Nat.land v w) 0) || (useGap && Nat.beq (Nat.land (Nat.shiftRight r.d i.val) 1) 1)) = false := by
      cases h' : (!(Nat.beq (Nat.land v w) 0) || (useGap && Nat.beq (Nat.land (Nat.shiftRight r.d i.val) 1) 1))
      · rfl
      · exfalso; dsimp only [s] at hs1; rw [if_pos h'] at hs1; cases hs1
    have h2 : (!(Nat.beq (Nat.land v (Nat.xor cfg.allMask b)) 0) || (useGap && Nat.ble (r.ht i.val) 7)) = false := by
      cases h' : (!(Nat.beq (Nat.land v (Nat.xor cfg.allMask b)) 0) || (useGap && Nat.ble (r.ht i.val) 7))
      · rfl
      · exfalso; dsimp only [s] at hs1; rw [if_neg (by rw [h0]; decide), if_pos h'] at hs1; cases hs1
    simp only [Bool.or_eq_false_iff, Bool.not_eq_false', Bool.and_eq_false_iff] at h2
    refine ⟨Nat.eq_of_beq_eq_true h2.1, fun hug => ?_⟩
    rcases h2.2 with hf' | hf'
    · rw [hug] at hf'; cases hf'
    · by_contra hle; have := Nat.ble_eq.mpr (by omega : r.ht i.val ≤ 7); rw [this] at hf'; cases hf'
  have hgt7_len : 7 < r.ht i.val → 7 + D < (R i).length := by
    intro hht
    by_contra hle
    by_cases hlo : (R i).length < cfg.K i.val
    · rw [(g.col234_lo hst i (by omega) hlo).1] at hht; omega
    · rw [(g.col234_gap hst i (by omega) (by omega) (by omega)).1] at hht; omega
  have hvis_check : ∀ (yv : Nat), yv < cfg.N → realRow cfg D i.val yv = ri →
      v = Nat.shiftLeft 1 (17 * i.val + yv) →
      (s = 1 → stone (R i) ri = some .black) ∧
      (s = 2 → stone (R i) ri = some .black ∨ (R i).length ≤ ri) := by
    intro yv hyv hrr hv_eq
    have hk85 : 17 * i.val + yv < 85 := by have := i.isLt; have := hf.N_le16; omega
    constructor
    · intro hs1
      have hz := (hs1_cond hs1).1
      have htb := testBit_land_eq_zero hz (17 * i.val + yv) (by rw [hv_eq, testBit_one_shl]; simp)
      change (cfg.allMask ^^^ b).testBit (17 * i.val + yv) = false at htb
      have ha : cfg.allMask.testBit (17 * i.val + yv) = true := by
        rw [hf.allEq]; change (lowBits 85).testBit _ = true; rw [testBit_lowBits, decide_eq_true hk85]
      rw [Nat.testBit_xor, ha] at htb
      have hbt : b.testBit (17 * i.val + yv) = true := by cases h' : b.testBit _ <;> simp_all
      have hst' := g.testBit_bMask_vis i yv (by omega) (by omega)
      rw [hbt] at hst'; have hb := of_decide_eq_true hst'.symm; rwa [hrr] at hb
    · intro hs2
      have hvw := (hnot0_of_s (Or.inr hs2)).1
      have hwf := testBit_land_eq_zero hvw (17 * i.val + yv) (by rw [hv_eq, testBit_one_shl]; simp)
      rw [g.testBit_wMask_vis i yv (by omega) (by omega), hrr, decide_eq_false_iff_not] at hwf
      by_cases hlt : ri < (R i).length
      · left
        have hocc := (g.vis_occ_iff i yv (by omega) (by omega)).mpr (by rwa [hrr])
        have hst' := g.vis_stone i yv (by omega) (by omega) hocc
        rw [hrr] at hst'
        cases hb : (r.bm i.val).testBit (yv - cfg.low i.val)
        · rw [hb] at hst'; simp at hst'; exact absurd hst' hwf
        · rw [hb] at hst'; simpa using hst'
      · exact Or.inr (by omega)
  by_cases hij : i.val = jCol
  · obtain ⟨h8, h8D⟩ := hri_range.1 hij
    have hug : useGap = true := by dsimp [useGap]; simp [hij]
    by_cases htop : ri = 8 + D
    · apply hvis_check 8 (by omega)
      · unfold realRow; rw [hst, hKi]; simp [show i.val ≠ 1 by omega, show 2 ≤ i.val by omega, htop]
      · dsimp [v]; simp [hij]
    · -- `8 ≤ ri < 7 + D` (since `ri` is even and `7 + D` is odd!)
      have hri_gap : cfg.K i.val ≤ ri ∧ ri < cfg.K i.val + D := by omega
      constructor
      · intro hs1
        have hd0 := (hnot0_of_s (Or.inl hs1)).2 hug
        have hlt := hgt7_len ((hs1_cond hs1).2 hug)
        exact g.d_inv hst i hi24 hd0 ri hri_gap.1 hri_gap.2 hri_ev (by omega)
      · intro hs2
        have hd0 := (hnot0_of_s (Or.inr hs2)).2 hug
        by_cases hlt : ri < (R i).length
        · exact Or.inl (g.d_inv hst i hi24 hd0 ri hri_gap.1 hri_gap.2 hri_ev hlt)
        · exact Or.inr (by omega)
  · cases hp9 : pivot9
    · have hri6 : ri = 6 := hri_range.2.2 hij hp9
      apply hvis_check 6 (by omega)
      · unfold realRow; rw [hst, hKi]; simp [show i.val ≠ 1 by omega, hri6]
      · dsimp [v]; simp [hij, hp9]
    · obtain ⟨h8, h6D⟩ := hri_range.2.1 hij hp9
      have hug : useGap = true := by dsimp [useGap]; simp [hp9]
      have hri_gap : cfg.K i.val ≤ ri ∧ ri < cfg.K i.val + D := by omega
      constructor
      · intro hs1
        have hd0 := (hnot0_of_s (Or.inl hs1)).2 hug
        have hlt := hgt7_len ((hs1_cond hs1).2 hug)
        exact g.d_inv hst i hi24 hd0 ri hri_gap.1 hri_gap.2 hri_ev (by omega)
      · intro hs2
        have hd0 := (hnot0_of_s (Or.inr hs2)).2 hug
        by_cases hlt : ri < (R i).length
        · exact Or.inl (g.d_inv hst i hi24 hd0 ri hri_gap.1 hri_gap.2 hri_ev hlt)
        · exact Or.inr (by omega)

/-! ## Unified `checkOutcome` soundness for all `out < 128` -/

theorem checkOutcome_exit_sound (g : BoardGeom cfg D R r)
    (htm : toMove R = .white) (hnw : ¬ HasFour (cfg.N + D) R .white)
    (h0e : 8 ≤ (R 0).length → (R 0).length % 2 = 0 ∧ (8 < (R 0).length ∨ stone (R 0) 7 = some .black))
    (hgapTop : cfg.stretch = true → ∀ c : Fin 5, 2 ≤ c.val →
      cfg.K c.val ≤ (R c).length → (R c).length ≤ cfg.K c.val + D →
      stone (R c) ((R c).length - 1) = some .black)
    {bank : KeyBank} {fresh bOnly : Bool} {out : Nat}
    (hfresh : fresh = true → ∃ r3 : Nat, r3 % 2 = 1 ∧ 9 ≤ r3 ∧ r3 ≤ 7 + D ∧ stone (R 3) r3 = some .black)
    (hout_lt : out < 128)
    (hok : checkOutcome cfg bank r (Rec.bMask cfg r) (Rec.occMask cfg r)
      (Nat.xor (Rec.occMask cfg r) (Rec.bMask cfg r)) fresh out bOnly = true) :
    HasFour (cfg.N + D) R .black ∨ (bOnly = false ∧ Safe (cfg.N + D) R) := by
  have hf := g.facts
  have hH : (cfg.N + D) % 2 = 0 := by have := hf.nEven; have := g.hDe; omega
  unfold checkOutcome at hok
  have hnot128 : Nat.ble 128 out = false := by
    cases h' : Nat.ble 128 out; rfl; have := Nat.le_of_ble_eq_true h'; omega
  rw [hnot128] at hok; simp only [Bool.false_eq_true, ↓reduceIte] at hok
  -- Branch 1: Exit B (`0 < out ∧ out ≤ cfg.nB`)
  by_cases hB : (Nat.blt 0 out && Nat.ble out cfg.nB) = true
  · rw [if_pos hB] at hok
    simp only [Bool.and_eq_true, force_eq] at hok hB
    have h1 : 0 < out := Nat.blt_eq.mp hB.1
    have h2 : out ≤ cfg.nB := Nat.le_of_ble_eq_true hB.2
    exact Or.inl (g.stop_B_sound h1 h2 (Nat.eq_of_beq_eq_true hok))
  · rw [if_neg hB] at hok
    -- Remaining branches require `bOnly = false` and `ntrOK cfg r = true`
    cases hbO : bOnly
    swap
    · rw [hbO] at hok; simp at hok
    rw [hbO] at hok; simp only [Bool.false_eq_true, ↓reduceIte] at hok
    by_cases hnb : HasFour (cfg.N + D) R .black
    · exact Or.inl hnb
    right; refine ⟨rfl, ?_⟩
    have hntr : ntrOK cfg r = true := by
      cases h' : ntrOK cfg r
      · rw [h'] at hok; simp at hok
      · rfl
    rw [hntr] at hok; simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, force_eq] at hok
    -- Branch 2: Exit C (`76 ≤ out ∧ out ≤ 80`)
    by_cases hC : (Nat.ble 76 out && Nat.ble out 80) = true
    · rw [if_pos hC] at hok
      simp only [Bool.and_eq_true] at hC
      have h76 : 76 ≤ out := Nat.le_of_ble_eq_true hC.1
      have h80 : out ≤ 80 := Nat.le_of_ble_eq_true hC.2
      let t : Fin 5 := ⟨out - 76, by omega⟩
      have ht_val : Nat.sub out 76 = t.val := rfl
      rw [ht_val] at hok
      split at hok
      · next hodd =>
        simp only [force_eq, Bool.and_eq_true] at hok
        exact g.stop_C_sound htm hnw hnb h0e hgapTop hntr hodd hok.1 hok.2
      · cases hok
    · rw [if_neg hC] at hok
      -- Branch 3: Exit L (`81 ≤ out ∧ out < 81 + cfg.nTL`)
      by_cases hL : (Nat.ble 81 out && Nat.blt out (Nat.add 81 cfg.nTL)) = true
      · rw [if_pos hL] at hok
        simp only [Bool.and_eq_true] at hL
        have h81 : 81 ≤ out := Nat.le_of_ble_eq_true hL.1
        have hltTL : out < 81 + cfg.nTL := Nat.blt_eq.mp hL.2
        have hidx : Nat.sub out 81 < cfg.nTL := by change out - 81 < cfg.nTL; omega
        split at hok
        · cases hok
        · next hhole_ok =>
          simp only [Bool.not_eq_true, Bool.or_eq_false_iff, Bool.not_eq_false'] at hhole_ok
          obtain ⟨⟨hhole_nz_b, hhole_nw_b⟩, hhole_pow_b⟩ := hhole_ok
          have hhole_nz : Nat.land (nthTLMask cfg.TL (Nat.sub out 81)) (Nat.xor cfg.allMask (Rec.bMask cfg r)) ≠ 0 := by
            intro h0; rw [nat_beq_true_of_eq h0] at hhole_nz_b; cases hhole_nz_b
          have hhole_nw := Nat.eq_of_beq_eq_true hhole_nw_b
          have hhole_pow := Nat.eq_of_beq_eq_true hhole_pow_b
          split at hok
          · next hte =>
            simp only [Bool.and_eq_true, Bool.not_eq_true', force_eq] at hte hok
            have hev_nz : Nat.land (Nat.land (nthTLMask cfg.TL (Nat.sub out 81)) (Nat.xor cfg.allMask (Rec.bMask cfg r)))
                (cfg.evenM (singleBitCol (Nat.land (nthTLMask cfg.TL (Nat.sub out 81)) (Nat.xor cfg.allMask (Rec.bMask cfg r))))) ≠ 0 := by
              intro h0; rw [nat_beq_true_of_eq h0] at hte; simp at hte
            exact g.stop_L_sound htm hnw hnb h0e hgapTop hntr hidx hhole_nz hhole_nw hhole_pow hte.1 hev_nz hok.1 hok.2
          · cases hok
      · rw [if_neg hL] at hok
        -- Branch 4: Exit D (`116 ≤ out ∧ out ≤ 119`)
        by_cases hD : (Nat.ble 116 out && Nat.ble out 119) = true
        · rw [if_pos hD] at hok
          have hst : cfg.stretch = true := by
            cases h' : cfg.stretch
            · rw [h'] at hok; simp at hok
            · rfl
          rw [hst] at hok; simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, force_eq, forceBool_eq] at hok
          set dt := Nat.sub out 116
          set pivot9 := Nat.beq (Nat.shiftRight dt 1) 1
          set jCol := if Nat.beq (Nat.land dt 1) 0 then 2 else 4
          have hnot_p9f : (pivot9 && !fresh) = false := by
            cases h' : (pivot9 && !fresh)
            · rfl
            · rw [h'] at hok; simp at hok
          rw [hnot_p9f] at hok; simp only [Bool.false_eq_true, ↓reduceIte] at hok
          have hnot_p7 : (!pivot9 && Nat.beq (Nat.land (Rec.bMask cfg r) (Nat.shiftLeft 1 58)) 0) = false := by
            cases h' : (!pivot9 && Nat.beq (Nat.land (Rec.bMask cfg r) (Nat.shiftLeft 1 58)) 0)
            · rfl
            · rw [h'] at hok; simp at hok
          rw [hnot_p7] at hok; simp only [Bool.false_eq_true, ↓reduceIte] at hok
          -- Obtain pivot `(3, r3)` with `r3` odd, `stone (R 3) r3 = some .black`, and bounds
          have hpivot : ∃ r3 : Nat, r3 % 2 = 1 ∧ stone (R 3) r3 = some .black ∧
              (pivot9 = true → 9 ≤ r3 ∧ r3 ≤ 7 + D) ∧ (pivot9 = false → r3 = 7) := by
            cases hp : pivot9
            · rw [hp] at hnot_p7; simp only [Bool.not_false, Bool.true_and] at hnot_p7
              have hnz : Nat.land (Rec.bMask cfg r) (Nat.shiftLeft 1 58) ≠ 0 := by
                intro h0; rw [nat_beq_true_of_eq h0] at hnot_p7; cases hnot_p7
              obtain ⟨k, hbk, h58⟩ := exists_testBit_of_land_ne_zero hnz
              rw [testBit_one_shl, decide_eq_true_eq] at h58; subst h58
              have hN12 := hf.N_ge12
              have hst3 := g.testBit_bMask_vis 3 7 (by change 0 ≤ 7; omega) (by change 7 < 0 + cfg.N; omega)
              change (Rec.bMask cfg r).testBit 58 = _ at hst3
              rw [hbk] at hst3
              have hb3 := of_decide_eq_true hst3.symm
              change stone (R 3) (realRow cfg D 3 7) = some .black at hb3
              have hrr3 : realRow cfg D 3 7 = 7 := by unfold realRow Cfg.K; simp [hst]
              rw [hrr3] at hb3
              exact ⟨7, by decide, hb3, (fun h => by cases h), fun _ => rfl⟩
            · rw [hp] at hnot_p9f; simp only [Bool.true_and, Bool.not_eq_false'] at hnot_p9f
              obtain ⟨r3, hr3_odd, h9, h7D, hb3⟩ := hfresh hnot_p9f
              exact ⟨r3, hr3_odd, hb3, fun _ => ⟨h9, h7D⟩, fun h => by cases h⟩
          obtain ⟨r3, hr3_odd, hb3, hr3_p9, hr3_p7⟩ := hpivot
          have hr3_bounds : 7 ≤ r3 ∧ r3 ≤ 7 + D := by
            cases hp : pivot9
            · have := hr3_p7 hp; omega
            · exact ⟨by have := (hr3_p9 hp).1; omega, (hr3_p9 hp).2⟩
          -- Define the 4-cell diagonal line `(1, r1), (2, r2), (3, r3), (4, r4)`
          have hjCol_cases : jCol = 2 ∨ jCol = 4 := by
            dsimp [jCol]; split <;> [exact Or.inl rfl; exact Or.inr rfl]
          set tdy : Int := if jCol = 2 then -1 else 1
          have htdy_mem : tdy ∈ ([0, 1, -1] : List Int) := by dsimp [tdy]; split <;> decide
          set r1 : Nat := if jCol = 2 then r3 + 2 else r3 - 2
          set r2 : Nat := if jCol = 2 then r3 + 1 else r3 - 1
          set r4 : Nat := if jCol = 2 then r3 - 1 else r3 + 1
          have hlow1_13 : cfg.low 1 = 13 := by
            rw [cfg_low_1]; have hN := hf.nEq; rw [hst] at hN; simp at hN; omega
          have hN14 : 14 ≤ cfg.N := by have hN := hf.nEq; have hM := hf.mVal; rw [hst] at hN; simp at hN; omega
          -- Cell `(1, r1)` is wall Black!
          have hb1 : stone (R 1) r1 = some .black := by
            have hltw : r1 < cfg.low 1 + D := by dsimp [r1]; split <;> omega
            have hodd1 : r1 % 2 = 1 := by dsimp [r1]; split <;> omega
            have hw := g.col1_wall r1 hltw
            rw [if_neg (by omega)] at hw; exact hw
          -- Apply `movingDiag_col_sound` to cols 2 and 4!
          have hcol2 := g.movingDiag_col_sound hst (i := 2) (Or.inl rfl) (jCol := jCol) (pivot9 := pivot9) (ri := r2)
            (by dsimp [r2]; split <;> omega)
            ⟨fun hj => by have hj' : jCol = 2 := (by change 2 = jCol at hj; omega); dsimp [r2]; rw [if_pos hj']; omega,
             fun hj hp => by have hj' : jCol ≠ 2 := (by change 2 ≠ jCol at hj; omega); dsimp [r2]; rw [if_neg hj']; have := hr3_p9 hp; omega,
             fun hj hp => by have hj' : jCol ≠ 2 := (by change 2 ≠ jCol at hj; omega); dsimp [r2]; rw [if_neg hj']; have := hr3_p7 hp; omega⟩
          have hcol4 := g.movingDiag_col_sound hst (i := 4) (Or.inr rfl) (jCol := jCol) (pivot9 := pivot9) (ri := r4)
            (by dsimp [r4]; split <;> omega)
            ⟨fun hj => by
              have hne2 : jCol ≠ 2 := by omega
              dsimp [r4]; rw [if_neg hne2]; omega,
             fun hj hp => by
              have heq2 : jCol = 2 := by rcases hjCol_cases with h | h; exact h; exact absurd h.symm hj
              dsimp [r4]; rw [if_pos heq2]; have := hr3_p9 hp; omega,
             fun hj hp => by
              have heq2 : jCol = 2 := by rcases hjCol_cases with h | h; exact h; exact absurd h.symm hj
              dsimp [r4]; rw [if_pos heq2]; have := hr3_p7 hp; omega⟩
          -- Match `chkCol 2` / `chkCol 4` in `hok` with `s2` / `s4` from `hcol2` / `hcol4`
          dsimp only at hcol2 hcol4 hok
          have hchk_eq : ∀ (i : Nat),
              (if !(Nat.beq (Nat.land (if Nat.beq i jCol then Nat.shiftLeft 1 (Nat.add (Nat.mul 17 i) 8)
                else if pivot9 then 0 else Nat.shiftLeft 1 (Nat.add (Nat.mul 17 i) 6))
                (Nat.xor (Rec.occMask cfg r) (Rec.bMask cfg r))) 0) ||
                ((Nat.beq i jCol || pivot9) && Nat.beq (Nat.land (Nat.shiftRight r.d i) 1) 1) then 0
              else if !(Nat.beq (Nat.land (if Nat.beq i jCol then Nat.shiftLeft 1 (Nat.add (Nat.mul 17 i) 8)
                else if pivot9 then 0 else Nat.shiftLeft 1 (Nat.add (Nat.mul 17 i) 6))
                (Nat.xor cfg.allMask (Rec.bMask cfg r))) 0) ||
                ((Nat.beq i jCol || pivot9) && Nat.ble (r.ht i) 7) then 2
              else 1) =
              (if !(Nat.beq (Nat.land (if i = jCol then Nat.shiftLeft 1 (17 * i + 8)
                else if pivot9 then 0 else Nat.shiftLeft 1 (17 * i + 6))
                (Nat.xor (Rec.occMask cfg r) (Rec.bMask cfg r))) 0) ||
                ((decide (i = jCol) || pivot9) && Nat.beq (Nat.land (Nat.shiftRight r.d i) 1) 1) then 0
              else if !(Nat.beq (Nat.land (if i = jCol then Nat.shiftLeft 1 (17 * i + 8)
                else if pivot9 then 0 else Nat.shiftLeft 1 (17 * i + 6))
                (Nat.xor cfg.allMask (Rec.bMask cfg r))) 0) ||
                ((decide (i = jCol) || pivot9) && Nat.ble (r.ht i) 7) then 2
              else 1) := by
            intro i
            by_cases hij : i = jCol
            · subst hij; simp [nat_beq_true_of_eq rfl]
            · have hbf : Nat.beq i jCol = false := by
                cases h' : Nat.beq i jCol; rfl; exact absurd (Nat.eq_of_beq_eq_true h') hij
              simp [hij, hbf]
          rw [hchk_eq 2, hchk_eq 4] at hok
          set s2 := if !(Nat.beq (Nat.land (if 2 = jCol then Nat.shiftLeft 1 (17 * 2 + 8)
              else if pivot9 then 0 else Nat.shiftLeft 1 (17 * 2 + 6))
              (Nat.xor (Rec.occMask cfg r) (Rec.bMask cfg r))) 0) ||
              ((decide (2 = jCol) || pivot9) && Nat.beq (Nat.land (Nat.shiftRight r.d 2) 1) 1) then 0
            else if !(Nat.beq (Nat.land (if 2 = jCol then Nat.shiftLeft 1 (17 * 2 + 8)
              else if pivot9 then 0 else Nat.shiftLeft 1 (17 * 2 + 6))
              (Nat.xor cfg.allMask (Rec.bMask cfg r))) 0) ||
              ((decide (2 = jCol) || pivot9) && Nat.ble (r.ht 2) 7) then 2
            else 1
          set s4 := if !(Nat.beq (Nat.land (if 4 = jCol then Nat.shiftLeft 1 (17 * 4 + 8)
              else if pivot9 then 0 else Nat.shiftLeft 1 (17 * 4 + 6))
              (Nat.xor (Rec.occMask cfg r) (Rec.bMask cfg r))) 0) ||
              ((decide (4 = jCol) || pivot9) && Nat.beq (Nat.land (Nat.shiftRight r.d 4) 1) 1) then 0
            else if !(Nat.beq (Nat.land (if 4 = jCol then Nat.shiftLeft 1 (17 * 4 + 8)
              else if pivot9 then 0 else Nat.shiftLeft 1 (17 * 4 + 6))
              (Nat.xor cfg.allMask (Rec.bMask cfg r))) 0) ||
              ((decide (4 = jCol) || pivot9) && Nat.ble (r.ht 4) 7) then 2
            else 1
          -- Helper: if all 4 cells are Black, contradiction with `hnb`!
          have h4blk : stone (R 2) r2 = some .black → stone (R 4) r4 = some .black → False := by
            intro hb2 hb4
            apply hnb
            have hdir : HasFourDir (cfg.N + D) R .black 1 (r1 : Int) 1 tdy := by
              intro k
              fin_cases k
              · dsimp only
                have hx' : (1 : Int) + (0 : Nat) * 1 = ((1 : Fin 5).val : Int) := by decide
                have hy' : (r1 : Int) + (0 : Nat) * tdy = (r1 : Int) := by simp
                rw [hx', hy', cellAtInt_fin _ 1 _ (by omega) (by dsimp [r1]; split <;> omega), Int.toNat_natCast]; exact hb1
              · dsimp only
                have hx' : (1 : Int) + (1 : Nat) * 1 = ((2 : Fin 5).val : Int) := by decide
                have hy' : (r1 : Int) + (1 : Nat) * tdy = (r2 : Int) := by dsimp [r1, r2, tdy]; split <;> omega
                rw [hx', hy', cellAtInt_fin _ 2 _ (by omega) (by dsimp [r2]; split <;> omega), Int.toNat_natCast]; exact hb2
              · dsimp only
                have hx' : (1 : Int) + (2 : Nat) * 1 = ((3 : Fin 5).val : Int) := by decide
                have hy' : (r1 : Int) + (2 : Nat) * tdy = (r3 : Int) := by dsimp [r1, tdy]; split <;> omega
                rw [hx', hy', cellAtInt_fin _ 3 _ (by omega) (by omega), Int.toNat_natCast]; exact hb3
              · dsimp only
                have hx' : (1 : Int) + (3 : Nat) * 1 = ((4 : Fin 5).val : Int) := by decide
                have hy' : (r1 : Int) + (3 : Nat) * tdy = (r4 : Int) := by dsimp [r1, r4, tdy]; split <;> omega
                rw [hx', hy', cellAtInt_fin _ 4 _ (by omega) (by dsimp [r4]; split <;> omega), Int.toNat_natCast]; exact hb4
            dsimp [tdy] at hdir; split at hdir
            · exact Or.inr (Or.inr (Or.inr ⟨1, (r1 : Int), hdir⟩))
            · exact Or.inr (Or.inr (Or.inl ⟨1, (r1 : Int), hdir⟩))
          -- Case split on `(s2, s4)`!
          by_cases h0 : (Nat.beq s2 0 || Nat.beq s4 0) = true
          · rw [if_pos h0] at hok; cases hok
          rw [if_neg h0] at hok
          by_cases h11 : (Nat.beq s2 1 && Nat.beq s4 1) = true
          · simp only [Bool.and_eq_true] at h11
            exact absurd (h4blk (hcol2.1 (Nat.eq_of_beq_eq_true h11.1)) (hcol4.1 (Nat.eq_of_beq_eq_true h11.2))) id
          rw [if_neg h11] at hok
          by_cases h21 : (Nat.beq s2 2 && Nat.beq s4 1) = true
          · rw [if_pos h21] at hok
            simp only [Bool.and_eq_true] at h21
            have hb4 := hcol4.1 (Nat.eq_of_beq_eq_true h21.2)
            rcases hcol2.2 (Nat.eq_of_beq_eq_true h21.1) with hb2 | hle2
            · exact False.elim (h4blk hb2 hb4)
            · split at hok
              · next hodd2 =>
                simp only [force_eq, Bool.and_eq_true] at hok
                have htOdd : (R 2).length % 2 = 1 := of_decide_eq_true ((g.colIsOdd_iff 2 (fun _ h => (h0e h).1)).symm.trans hodd2)
                have hr2_ev : r2 % 2 = 0 := by dsimp [r2]; split <;> omega
                have hr2_lt : r2 < cfg.N + D := by dsimp [r2]; split <;> omega
                apply longThreat_safe hH 2 r2 1 (r1 : Int) tdy 1 htm hnw hnb g.valid htOdd (by omega) hr2_lt hr2_ev
                  htdy_mem (by decide) (by dsimp [r1, r2, tdy]; split <;> omega)
                · intro k hk
                  fin_cases k
                  · dsimp only
                    have hx' : (1 : Int) + (0 : Nat) * 1 = ((1 : Fin 5).val : Int) := by decide
                    have hy' : (r1 : Int) + (0 : Nat) * tdy = (r1 : Int) := by simp
                    rw [hx', hy', cellAtInt_fin _ 1 _ (by omega) (by dsimp [r1]; split <;> omega), Int.toNat_natCast]; exact hb1
                  · exact absurd rfl hk
                  · dsimp only
                    have hx' : (1 : Int) + (2 : Nat) * 1 = ((3 : Fin 5).val : Int) := by decide
                    have hy' : (r1 : Int) + (2 : Nat) * tdy = (r3 : Int) := by dsimp [r1, tdy]; split <;> omega
                    rw [hx', hy', cellAtInt_fin _ 3 _ (by omega) (by omega), Int.toNat_natCast]; exact hb3
                  · dsimp only
                    have hx' : (1 : Int) + (3 : Nat) * 1 = ((4 : Fin 5).val : Int) := by decide
                    have hy' : (r1 : Int) + (3 : Nat) * tdy = (r4 : Int) := by dsimp [r1, r4, tdy]; split <;> omega
                    rw [hx', hy', cellAtInt_fin _ 4 _ (by omega) (by dsimp [r4]; split <;> omega), Int.toNat_natCast]; exact hb4
                · exact g.ntrOK_implies_noTopThree h0e hgapTop hntr
                · intro c row hcell dy' hdy' ia
                  rcases g.line_danger_covered h0e hgapTop hok.1 hok.2 hcell hdy' ia with
                    ⟨j, hb⟩ | ⟨j, hoob⟩ | ⟨j, cj, yv, hxj, hyj, hy0, hy1, hze⟩
                  · exact ⟨j, Or.inl hb⟩
                  · exact ⟨j, Or.inr (Or.inr hoob)⟩
                  · refine ⟨j, Or.inr (Or.inl ?_)⟩
                    change (((guardMask cfg r ||| cfg.evenM 2) &&& (cfg.allMask ^^^ Rec.occMask cfg r))).testBit (17 * cj.val + yv) = true at hze
                    rw [Nat.testBit_and, Nat.testBit_or, Bool.and_eq_true, Bool.or_eq_true] at hze
                    obtain ⟨hgd | hev, hemp⟩ := hze
                    · change (Nat.xor cfg.allMask (Rec.occMask cfg r)).testBit (17 * cj.val + yv) = true at hemp
                      rw [g.testBit_empMask_vis cj yv hy0 hy1, decide_eq_true_eq] at hemp
                      rw [testBit_guardMask cfg r hf cj yv hy0 hy1, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at hgd
                      have hcEven : (R cj).length % 2 = 0 := by
                        have h := of_decide_eq_false ((g.colIsOdd_iff cj (fun _ h => (h0e h).1)).symm.trans hgd.1); omega
                      have hrm : realRow cfg D cj.val yv % 2 = 1 := by rw [realRow_mod2 cfg g.hDe]; exact hgd.2
                      unfold LClaimed; dsimp only; exact Or.inr (Or.inr ⟨cj, hxj, decide_eq_true hcEven, by omega, by omega⟩)
                    · change (Nat.xor cfg.allMask (Rec.occMask cfg r)).testBit (17 * cj.val + yv) = true at hemp
                      rw [g.testBit_empMask_vis cj yv hy0 hy1, decide_eq_true_eq] at hemp
                      change (cfg.evenM (2 : Fin 5).val).testBit (17 * cj.val + yv) = true at hev
                      rw [testBit_evenM cfg hf 2 cj yv hy0 hy1, Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq] at hev
                      obtain ⟨rfl, hyv_ev⟩ := hev
                      have hrm : realRow cfg D (2 : Fin 5).val yv % 2 = 0 := by rw [realRow_mod2 cfg g.hDe]; exact hyv_ev
                      unfold LClaimed; dsimp only; exact Or.inl ⟨hxj, by omega, by omega⟩
              · cases hok
          rw [if_neg h21] at hok
          by_cases h12 : (Nat.beq s2 1 && Nat.beq s4 2) = true
          · rw [if_pos h12] at hok
            simp only [Bool.and_eq_true] at h12
            have hb2 := hcol2.1 (Nat.eq_of_beq_eq_true h12.1)
            rcases hcol4.2 (Nat.eq_of_beq_eq_true h12.2) with hb4 | hle4
            · exact False.elim (h4blk hb2 hb4)
            · split at hok
              · next hodd4 =>
                simp only [force_eq, Bool.and_eq_true] at hok
                have htOdd : (R 4).length % 2 = 1 := of_decide_eq_true ((g.colIsOdd_iff 4 (fun _ h => (h0e h).1)).symm.trans hodd4)
                have hr4_ev : r4 % 2 = 0 := by dsimp [r4]; split <;> omega
                have hr4_lt : r4 < cfg.N + D := by dsimp [r4]; split <;> omega
                apply longThreat_safe hH 4 r4 1 (r1 : Int) tdy 3 htm hnw hnb g.valid htOdd (by omega) hr4_lt hr4_ev
                  htdy_mem (by decide) (by have : ((3 : Fin 4).val : Int) = 3 := rfl; rw [this]; dsimp [r1, r4, tdy]; split <;> omega)
                · intro k hk
                  fin_cases k
                  · dsimp only
                    have hx' : (1 : Int) + (0 : Nat) * 1 = ((1 : Fin 5).val : Int) := by decide
                    have hy' : (r1 : Int) + (0 : Nat) * tdy = (r1 : Int) := by simp
                    rw [hx', hy', cellAtInt_fin _ 1 _ (by omega) (by dsimp [r1]; split <;> omega), Int.toNat_natCast]; exact hb1
                  · dsimp only
                    have hx' : (1 : Int) + (1 : Nat) * 1 = ((2 : Fin 5).val : Int) := by decide
                    have hy' : (r1 : Int) + (1 : Nat) * tdy = (r2 : Int) := by dsimp [r1, r2, tdy]; split <;> omega
                    rw [hx', hy', cellAtInt_fin _ 2 _ (by omega) (by dsimp [r2]; split <;> omega), Int.toNat_natCast]; exact hb2
                  · dsimp only
                    have hx' : (1 : Int) + (2 : Nat) * 1 = ((3 : Fin 5).val : Int) := by decide
                    have hy' : (r1 : Int) + (2 : Nat) * tdy = (r3 : Int) := by dsimp [r1, tdy]; split <;> omega
                    rw [hx', hy', cellAtInt_fin _ 3 _ (by omega) (by omega), Int.toNat_natCast]; exact hb3
                  · exact absurd rfl hk
                · exact g.ntrOK_implies_noTopThree h0e hgapTop hntr
                · intro c row hcell dy' hdy' ia
                  rcases g.line_danger_covered h0e hgapTop hok.1 hok.2 hcell hdy' ia with
                    ⟨j, hb⟩ | ⟨j, hoob⟩ | ⟨j, cj, yv, hxj, hyj, hy0, hy1, hze⟩
                  · exact ⟨j, Or.inl hb⟩
                  · exact ⟨j, Or.inr (Or.inr hoob)⟩
                  · refine ⟨j, Or.inr (Or.inl ?_)⟩
                    change (((guardMask cfg r ||| cfg.evenM 4) &&& (cfg.allMask ^^^ Rec.occMask cfg r))).testBit (17 * cj.val + yv) = true at hze
                    rw [Nat.testBit_and, Nat.testBit_or, Bool.and_eq_true, Bool.or_eq_true] at hze
                    obtain ⟨hgd | hev, hemp⟩ := hze
                    · change (Nat.xor cfg.allMask (Rec.occMask cfg r)).testBit (17 * cj.val + yv) = true at hemp
                      rw [g.testBit_empMask_vis cj yv hy0 hy1, decide_eq_true_eq] at hemp
                      rw [testBit_guardMask cfg r hf cj yv hy0 hy1, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at hgd
                      have hcEven : (R cj).length % 2 = 0 := by
                        have h := of_decide_eq_false ((g.colIsOdd_iff cj (fun _ h => (h0e h).1)).symm.trans hgd.1); omega
                      have hrm : realRow cfg D cj.val yv % 2 = 1 := by rw [realRow_mod2 cfg g.hDe]; exact hgd.2
                      unfold LClaimed; dsimp only; exact Or.inr (Or.inr ⟨cj, hxj, decide_eq_true hcEven, by omega, by omega⟩)
                    · change (Nat.xor cfg.allMask (Rec.occMask cfg r)).testBit (17 * cj.val + yv) = true at hemp
                      rw [g.testBit_empMask_vis cj yv hy0 hy1, decide_eq_true_eq] at hemp
                      change (cfg.evenM (4 : Fin 5).val).testBit (17 * cj.val + yv) = true at hev
                      rw [testBit_evenM cfg hf 4 cj yv hy0 hy1, Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq] at hev
                      obtain ⟨rfl, hyv_ev⟩ := hev
                      have hrm : realRow cfg D (4 : Fin 5).val yv % 2 = 0 := by rw [realRow_mod2 cfg g.hDe]; exact hyv_ev
                      unfold LClaimed; dsimp only; exact Or.inl ⟨hxj, by omega, by omega⟩
              · cases hok
          · rw [if_neg h12] at hok; cases hok
        · rw [if_neg hD] at hok; cases hok

end BoardGeom
end C4W5.Compact.SG5Zero
