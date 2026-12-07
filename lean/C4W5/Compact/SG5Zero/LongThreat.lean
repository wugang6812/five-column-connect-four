import C4W5.Theory.Claim

/-!
# Block L: Single-Odd-Column Black Threat + Even-Column Guard (`longThreat_safe`)

Proves the `L` (and moving-diagonal `D` pending-1) analytic exit criterion directly on `Board 5`:
- Column `t` has odd height `< ρ < H` with `ρ` even.
- A non-vertical 4-in-a-row line has 3 Black stones already placed and its single missing cell at `(t, ρ)`.
- Every non-vertical line through an exceptional or potentially exceptional cell is blocked by:
  1. an existing Black stone,
  2. an even empty cell in `t` (`U_t(0)`),
  3. a cell in `t` at or above `ρ` (`{(t, y) | ρ ≤ y < H}`),
  4. an odd empty cell in an initially even-height column `c ≠ t` (`U_c(1)`), or
  5. out-of-bounds.
- No non-full column ends in `WWW` (`TopThree`).

Then `Safe H R` holds via `C4W5.safe_of_inv2`, with zero `sorry` and strictly standard axioms.
-/

namespace C4W5.Compact.SG5Zero
open Connect4 (Player opponent)
open Connect4.NarrowBoards
open C4W5

set_option linter.deprecated false

/-- Static protected cells for Block L:
    - even rows in `t` strictly above `h0 t`,
    - rows `≥ ρ` in `t`,
    - odd rows in any initially-even column `d` (`E0 d = true`) at or above `h0 d`. -/
def LClaimed (t : Fin 5) (ρ : Nat) (E0 : Fin 5 → Bool) (h0 : Fin 5 → Nat) (x y : Int) : Prop :=
  (x = (t.val : Int) ∧ (h0 t : Int) < y ∧ y % 2 = 0) ∨
  (x = (t.val : Int) ∧ (ρ : Int) ≤ y) ∨
  (∃ d : Fin 5, x = (d.val : Int) ∧ E0 d = true ∧ (h0 d : Int) ≤ y ∧ y % 2 = 1)

/-- A non-vertical line `(x, y) + j*(1, dy)` is dead under `LClaimed`. -/
def LLineOK (H : Nat) (R : Board 5) (t : Fin 5) (ρ : Nat) (E0 : Fin 5 → Bool) (h0 : Fin 5 → Nat)
    (x y dy : Int) : Prop :=
  ∃ j : Fin 4,
    cellAtInt H R (x + (j : Int) * 1) (y + (j : Int) * dy) = some .black ∨
    LClaimed t ρ E0 h0 (x + (j : Int) * 1) (y + (j : Int) * dy) ∨
    ¬ (0 ≤ x + (j : Int) * 1 ∧ x + (j : Int) * 1 < 5 ∧
       0 ≤ y + (j : Int) * dy ∧ y + (j : Int) * dy < (H : Int))

/-- All non-vertical lines through `(c, r)` are dead under `LClaimed`. -/
def LLinesDead (H : Nat) (R : Board 5) (t : Fin 5) (ρ : Nat) (E0 : Fin 5 → Bool) (h0 : Fin 5 → Nat)
    (c : Fin 5) (r : Nat) : Prop :=
  ∀ dy ∈ ([0, 1, -1] : List Int), ∀ i : Fin 4,
    LLineOK H R t ρ E0 h0 ((c.val : Int) - (i : Int) * 1) ((r : Int) - (i : Int) * dy) dy

theorem llineOK_play {H : Nat} {R : Board 5} {t : Fin 5} {ρ : Nat}
    {E0 : Fin 5 → Bool} {h0 : Fin 5 → Nat} {x y dy : Int}
    (h : LLineOK H R t ρ E0 h0 x y dy) (c : Fin 5) (p : Player) :
    LLineOK H (play R c p) t ρ E0 h0 x y dy := by
  obtain ⟨j, hj | hj | hj⟩ := h
  · exact ⟨j, Or.inl (cell_play_mono hj c p)⟩
  · exact ⟨j, Or.inr (Or.inl hj)⟩
  · exact ⟨j, Or.inr (Or.inr hj)⟩

theorem llinesDead_play {H : Nat} {R : Board 5} {t : Fin 5} {ρ : Nat}
    {E0 : Fin 5 → Bool} {h0 : Fin 5 → Nat} {c : Fin 5} {r : Nat}
    (h : LLinesDead H R t ρ E0 h0 c r) (e : Fin 5) (p : Player) :
    LLinesDead H (play R e p) t ρ E0 h0 c r :=
  fun dy hdy i => llineOK_play (h dy hdy i) e p

theorem no_white_lline {H : Nat} {R R' : Board 5} {t : Fin 5} {ρ : Nat}
    {E0 : Fin 5 → Bool} {h0 : Fin 5 → Nat} {x y dy : Int}
    (hok : LLineOK H R t ρ E0 h0 x y dy)
    (hblack : ∀ x y, cellAtInt H R x y = some .black → cellAtInt H R' x y = some .black)
    (hcl : ∀ x y, LClaimed t ρ E0 h0 x y → cellAtInt H R' x y ≠ some .white) :
    ¬ HasFourDir H R' .white x y 1 dy := by
  intro hf
  obtain ⟨j, hj | hj | hj⟩ := hok
  · have := hf j
    rw [hblack _ _ hj] at this
    cases this
  · exact hcl _ _ hj (hf j)
  · obtain ⟨c, hx, hy0, hyh, -⟩ := cellAtInt_some (hf j)
    have := c.isLt
    exact hj ⟨by omega, by omega, hy0, hyh⟩

/-- Two-ply invariant for Block L. -/
structure LInv (H : Nat) (t : Fin 5) (ρ : Nat) (tx ty tdy : Int) (tk : Fin 4)
    (E0 : Fin 5 → Bool) (h0 : Fin 5 → Nat) (R : Board 5) : Prop where
  tm : toMove R = .white
  nw : ¬ HasFour H R .white
  nb : ¬ HasFour H R .black
  valid : Valid H R
  tGe : h0 t ≤ (R t).length
  tLt : (R t).length < ρ
  tOdd : (R t).length % 2 = 1
  tAlt : ∀ r, h0 t < r → r < (R t).length → r % 2 = 0 → stone (R t) r = some .black
  eGe : ∀ d, E0 d = true → h0 d ≤ (R d).length
  eEven : ∀ d, E0 d = true → (R d).length % 2 = 0
  eAlt : ∀ d, E0 d = true → ∀ r, h0 d ≤ r → r < (R d).length → r % 2 = 1 → stone (R d) r = some .black
  threat : ∀ j : Fin 4, j ≠ tk → cellAtInt H R (tx + (j : Int) * 1) (ty + (j : Int) * tdy) = some .black
  ntr : ∀ c, (R c).length < H → ¬ TopThree R c
  dead : ∀ c r, Exceptional R c r ∨ PotExc H R c r → LLinesDead H R t ρ E0 h0 c r

theorem lclaimed_not_white {H : Nat} {t : Fin 5} {ρ : Nat} {tx ty tdy : Int} {tk : Fin 4}
    {E0 : Fin 5 → Bool} {h0 : Fin 5 → Nat} {R : Board 5}
    (inv : LInv H t ρ tx ty tdy tk E0 h0 R)
    (c : Fin 5) (hl : Legal H R c) (x y : Int) (hc : LClaimed t ρ E0 h0 x y) :
    cellAtInt H (play R c .white) x y ≠ some .white := by
  intro hw
  obtain ⟨c2, hx2, hy0, hyh, hst⟩ := cellAtInt_some hw
  rcases hc with ⟨hx, hgt, heven⟩ | ⟨hx, hge⟩ | ⟨d, hx, hdE, hge, hodd⟩
  · have hc2 : c2 = t := Fin.ext (by omega)
    subst hc2
    have h1 : h0 c2 < y.toNat := by omega
    have h2 : y.toNat % 2 = 0 := by omega
    by_cases hcq : c2 = c
    · subst hcq
      rw [play_eq, stone_append] at hst
      by_cases h3 : y.toNat < (R c2).length
      · rw [if_pos h3, inv.tAlt _ h1 h3 h2] at hst; cases hst
      · rw [if_neg h3] at hst
        by_cases h4 : y.toNat = (R c2).length
        · have := inv.tOdd; omega
        · rw [if_neg h4] at hst; cases hst
    · rw [play_ne _ _ _ _ hcq] at hst
      rw [inv.tAlt _ h1 (stone_bound _ _ _ hst) h2] at hst; cases hst
  · have hc2 : c2 = t := Fin.ext (by omega)
    subst hc2
    have hlt := stone_bound _ _ _ hst
    rw [play_len] at hlt
    have := inv.tLt
    by_cases hcq : c2 = c
    · subst hcq; simp at hlt; omega
    · simp [hcq] at hlt; omega
  · have hc2 : c2 = d := Fin.ext (by omega)
    subst hc2
    have h1 : h0 c2 ≤ y.toNat := by omega
    have h2 : y.toNat % 2 = 1 := by omega
    by_cases hcq : c2 = c
    · subst hcq
      rw [play_eq, stone_append] at hst
      by_cases h3 : y.toNat < (R c2).length
      · rw [if_pos h3, inv.eAlt c2 hdE _ h1 h3 h2] at hst; cases hst
      · rw [if_neg h3] at hst
        by_cases h4 : y.toNat = (R c2).length
        · have := inv.eEven c2 hdE; omega
        · rw [if_neg h4] at hst; cases hst
    · rw [play_ne _ _ _ _ hcq] at hst
      rw [inv.eAlt c2 hdE _ h1 (stone_bound _ _ _ hst) h2] at hst; cases hst

theorem linv_white {H : Nat} {t : Fin 5} {ρ : Nat} {tx ty tdy : Int} {tk : Fin 4}
    {E0 : Fin 5 → Bool} {h0 : Fin 5 → Nat} {R : Board 5}
    (inv : LInv H t ρ tx ty tdy tk E0 h0 R)
    (c : Fin 5) (hl : Legal H R c) : ¬ HasFour H (play R c .white) .white := by
  intro hf
  obtain ⟨d, hd, x, y, hdir⟩ := exists_dir hf
  have hnb1 : ¬ HasFour H (play R c .white) .black :=
    fun h => inv.nb (hasFour_play_other (by decide) h)
  by_cases hd0 : d = 0
  · subst hd0
    have hdir' : ∀ i : Fin 4, cellAtInt H (play R c .white) x (y + (i.val : Int)) = some .white := by
      intro i; have := hdir i; simpa [dxI, dyI] using this
    have hy00 : 0 ≤ y := by
      obtain ⟨_, -, h, -, -⟩ := cellAtInt_some (hdir' 0); simpa using h
    by_cases hnew : x = (c.val : Int) ∧ y + 3 = ((R c).length : Int)
    · obtain ⟨hx, hy⟩ := hnew
      apply inv.ntr c hl
      have get : ∀ i : Fin 4, i.val < 3 → stone (R c) (y.toNat + i.val) = some .white := by
        intro i hi
        have h1 := hdir' i
        obtain ⟨c2, hx2, hy0, hyh, hst⟩ := cellAtInt_some h1
        have : c2 = c := Fin.ext (by omega)
        subst this
        rw [play_eq, stone_append] at hst
        have e : (y + (i.val : Int)).toNat = y.toNat + i.val := by omega
        rw [if_pos (by omega)] at hst
        rw [← e]; exact hst
      have g0 := get 0 (by decide)
      have g1 := get 1 (by decide)
      have g2 := get 2 (by decide)
      simp only [Fin.val_zero, add_zero, Fin.val_one, Fin.val_two] at g0 g1 g2
      refine ⟨by omega, ?_, ?_, ?_⟩
      · rw [show (R c).length - 1 = y.toNat + 2 by omega]; exact g2
      · rw [show (R c).length - 2 = y.toNat + 1 by omega]; exact g1
      · rw [show (R c).length - 3 = y.toNat by omega]; exact g0
    · apply inv.nw
      apply hasFour_of_dir 0 (by omega) (x := x) (y := y)
      intro i
      have hi := hdir' i
      have hne : ¬ (x = (c.val : Int) ∧ y + (i.val : Int) = ((R c).length : Int)) := by
        intro ⟨hx, hy⟩
        have hi3 : i.val < 3 := by
          have := i.isLt
          by_contra hge
          exact hnew ⟨hx, by omega⟩
        obtain ⟨c2, hx2, hy0, hyh, hst⟩ := cellAtInt_some (hdir' 3)
        have : c2 = c := Fin.ext (by omega)
        subst this
        have hbd := stone_bound _ _ _ hst
        rw [play_len_self] at hbd
        have : ((3 : Fin 4).val : Int) = 3 := rfl
        omega
      have := cell_play_old hi hne
      simpa [dxI, dyI] using this
  · have hdx : dxI d = 1 := by simp [dxI, hd0]
    have hdy : dyI d = 0 ∨ dyI d = 1 ∨ dyI d = -1 := by
      have hd' : d = 1 ∨ d = 2 ∨ d = 3 := by omega
      rcases hd' with rfl | rfl | rfl <;> simp [dyI]
    have hdirs : (dxI d = 0 ∧ dyI d = 1) ∨ (dxI d = 1 ∧ dyI d = 0) ∨ (dxI d = 1 ∧ dyI d = 1) ∨
        (dxI d = 1 ∧ dyI d = -1) := by
      rcases hdy with h | h | h
      · exact Or.inr (Or.inl ⟨hdx, h⟩)
      · exact Or.inr (Or.inr (Or.inl ⟨hdx, h⟩))
      · exact Or.inr (Or.inr (Or.inr ⟨hdx, h⟩))
    obtain ⟨i, c', hx, hexc⟩ := exists_exceptional_in_line hdirs hnb1 hdir
    obtain ⟨c2, -, hy0, -, -⟩ := cellAtInt_some (hdir i)
    have hcell : Exceptional R c' (y + (i : Int) * dyI d).toNat ∨
        PotExc H R c' (y + (i : Int) * dyI d).toNat := by
      rcases exceptional_play hexc with h | ⟨rfl, hr, -, htop⟩
      · exact Or.inl h
      · exact Or.inr ⟨hr, hl, htop⟩
    have hdead := inv.dead c' _ hcell (dyI d) (by
      rcases hdy with h | h | h <;> rw [h] <;> simp) i
    have ex : (c'.val : Int) - (i : Int) * 1 = x := by rw [hdx] at hx; omega
    have ey : (((y + (i : Int) * dyI d).toNat : Nat) : Int) - (i : Int) * dyI d = y := by
      rw [Int.toNat_of_nonneg hy0]; exact Int.add_sub_cancel _ _
    rw [ex, ey] at hdead
    rw [hdx] at hdir
    exact no_white_lline hdead (fun x' y' h => cell_play_mono h c .white)
      (lclaimed_not_white inv c hl) hdir

/-- Helper: when White plays `c` and Black plays `e`, `LInv` is preserved (when not an instant Black win). -/
theorem linv_step {H : Nat} {t : Fin 5} {ρ : Nat} {tx ty tdy : Int} {tk : Fin 4}
    {E0 : Fin 5 → Bool} {h0 : Fin 5 → Nat} {R : Board 5}
    (inv : LInv H t ρ tx ty tdy tk E0 h0 R)
    (hH : H % 2 = 0) (hρlt : ρ < H) (hρe : ρ % 2 = 0)
    (c : Fin 5) (hl : Legal H R c) (e : Fin 5) (he : Legal H (play R c .white) e)
    (hcase : (e = c ∧ (c = t → (R t).length + 1 < ρ)) ∨ ((R c).length + 1 = H ∧ e ≠ t ∧ E0 e = false))
    (hnb2 : ¬ HasFour H (play (play R c .white) e .black) .black) :
    LInv H t ρ tx ty tdy tk E0 h0 (play (play R c .white) e .black) := by
  have hnw1 := linv_white inv c hl
  have hvalid1 : Valid H (play R c .white) := play_valid inv.valid hl
  have hvalid2 : Valid H (play (play R c .white) e .black) := play_valid hvalid1 he
  have hlen : ∀ d, (play (play R c .white) e .black d).length =
      (R d).length + (if d = c then 1 else 0) + (if d = e then 1 else 0) := by
    intro d
    rw [play_len, play_len]
  refine
    { tm := toMove_play_black (toMove_play_white inv.tm c) e
      nw := fun hf => hnw1 (hasFour_play_other (by decide) hf)
      nb := hnb2
      valid := hvalid2
      tGe := by rw [hlen t]; have := inv.tGe; omega
      tLt := ?_
      tOdd := ?_
      tAlt := ?_
      eGe := fun d hd => by rw [hlen d]; have := inv.eGe d hd; omega
      eEven := ?_
      eAlt := ?_
      threat := fun j hj => cell_play_mono (cell_play_mono (inv.threat j hj) c .white) e .black
      ntr := ?_
      dead := ?_ }
  · -- tLt
    rw [hlen t]
    rcases hcase with ⟨hec, hlt⟩ | ⟨hcap, hne, -⟩
    · rw [hec]
      by_cases htc : t = c
      · subst htc; simp; have := hlt rfl; have := inv.tOdd; omega
      · simp [htc]; exact inv.tLt
    · have htc : t ≠ c := by intro h; subst h; have := inv.tLt; omega
      simp [htc, hne.symm]; exact inv.tLt
  · -- tOdd
    rw [hlen t]
    rcases hcase with ⟨hec, -⟩ | ⟨hcap, hne, -⟩
    · rw [hec]
      by_cases htc : t = c
      · subst htc; simp; have := inv.tOdd; omega
      · simp [htc]; exact inv.tOdd
    · have htc : t ≠ c := by intro h; subst h; have := inv.tLt; omega
      simp [htc, hne.symm]; exact inv.tOdd
  · -- tAlt
    intro r hr1 hr2 hre
    rcases hcase with ⟨hec, -⟩ | ⟨hcap, hne, -⟩
    · subst hec
      by_cases htc : t = e
      · subst htc
        rw [play_eq, play_eq, stone_append, stone_append]
        have hl2 : (R t ++ [Player.white]).length = (R t).length + 1 := by simp
        rw [hlen t] at hr2; simp at hr2
        have := inv.tOdd
        by_cases hlt : r < (R t).length
        · rw [if_pos (by rw [hl2]; omega), if_pos hlt]; exact inv.tAlt r hr1 hlt hre
        · rw [if_neg (by rw [hl2]; omega), if_pos (by rw [hl2]; omega)]
      · rw [play_ne _ _ _ _ htc, play_ne _ _ _ _ htc] at hr2 ⊢
        exact inv.tAlt r hr1 hr2 hre
    · have htc : t ≠ c := by intro h; subst h; have := inv.tLt; omega
      rw [play_ne _ _ _ _ hne.symm, play_ne _ _ _ _ htc] at hr2 ⊢
      exact inv.tAlt r hr1 hr2 hre
  · -- eEven
    intro d hd
    rw [hlen d]
    rcases hcase with ⟨hec, -⟩ | ⟨hcap, -, heE⟩
    · rw [hec]
      by_cases hdc : d = c
      · subst hdc; simp; have := inv.eEven d hd; omega
      · simp [hdc]; exact inv.eEven d hd
    · have hde : d ≠ e := by intro h; subst h; rw [heE] at hd; cases hd
      have hdc : d ≠ c := by intro h; subst h; have := inv.eEven d hd; omega
      simp [hdc, hde]; exact inv.eEven d hd
  · -- eAlt
    intro d hd r hr1 hr2 hro
    rcases hcase with ⟨hec, -⟩ | ⟨hcap, -, heE⟩
    · subst hec
      by_cases hdc : d = e
      · subst hdc
        rw [play_eq, play_eq, stone_append, stone_append]
        have hl2 : (R d ++ [Player.white]).length = (R d).length + 1 := by simp
        rw [hlen d] at hr2; simp at hr2
        have := inv.eEven d hd
        by_cases hlt : r < (R d).length
        · rw [if_pos (by rw [hl2]; omega), if_pos hlt]; exact inv.eAlt d hd r hr1 hlt hro
        · rw [if_neg (by rw [hl2]; omega), if_pos (by rw [hl2]; omega)]
      · rw [play_ne _ _ _ _ hdc, play_ne _ _ _ _ hdc] at hr2 ⊢
        exact inv.eAlt d hd r hr1 hr2 hro
    · have hde : d ≠ e := by intro h; subst h; rw [heE] at hd; cases hd
      have hdc : d ≠ c := by intro h; subst h; have := inv.eEven d hd; omega
      rw [play_ne _ _ _ _ hde, play_ne _ _ _ _ hdc] at hr2 ⊢
      exact inv.eAlt d hd r hr1 hr2 hro
  · -- ntr
    intro d hlt ht
    by_cases hde : d = e
    · subst hde
      obtain ⟨h3, htop, -, -⟩ := ht
      rw [play_eq] at htop
      rw [List.length_append, List.length_singleton] at htop
      rw [stone_append, if_neg (by omega), if_pos (by omega)] at htop
      cases htop
    · by_cases hdc : d = c
      · subst hdc
        rcases hcase with ⟨hec, -⟩ | ⟨hcap, -, -⟩
        · exact hde hec.symm
        · rw [hlen d] at hlt; simp [hde] at hlt; omega
      · unfold TopThree at ht
        rw [play_ne _ _ _ _ hde, play_ne _ _ _ _ hdc] at hlt ht
        exact inv.ntr d hlt ht
  · -- dead
    intro d r hcell
    apply llinesDead_play (llinesDead_play _ c .white) e .black
    apply inv.dead d r
    rcases hcell with hE | hP
    · rcases exceptional_play hE with h | ⟨-, -, hp, -⟩
      · rcases exceptional_play h with h' | ⟨rfl, hr, -, htop⟩
        · exact Or.inl h'
        · exact Or.inr ⟨hr, hl, htop⟩
      · cases hp
    · by_cases hde : d = e
      · subst hde
        exact absurd hP not_exc_top_black
      · by_cases hdc : d = c
        · subst hdc
          rcases hcase with ⟨hec, -⟩ | ⟨hcap, -, -⟩
          · exact absurd hec.symm hde
          · obtain ⟨-, hlt, -⟩ := hP
            rw [hlen d] at hlt; simp [hde] at hlt; omega
        · unfold PotExc at hP
          rw [play_ne _ _ _ _ hde, play_ne _ _ _ _ hdc] at hP
          exact Or.inr hP

/-- **Block L theorem (`longThreat_safe`)**:
    Single odd-height column `t` with a Black 3-in-a-row threat missing `(t, ρ)` (`ρ > |R t|` even)
    plus guard on all initially even-height columns guarantees `Safe H R`. -/
theorem longThreat_safe {H : Nat} (hH : H % 2 = 0) {R : Board 5}
    (t : Fin 5) (ρ : Nat) (tx ty tdy : Int) (tk : Fin 4)
    (htm : toMove R = .white) (hnw : ¬ HasFour H R .white) (hnb : ¬ HasFour H R .black)
    (hv : Valid H R)
    (htOdd : (R t).length % 2 = 1)
    (hρ_gt : (R t).length < ρ) (hρ_lt : ρ < H) (hρ_even : ρ % 2 = 0)
    (htdy : tdy ∈ ([0, 1, -1] : List Int))
    (htk_x : tx + (tk : Int) * 1 = (t.val : Int))
    (htk_y : ty + (tk : Int) * tdy = (ρ : Int))
    (hthreat : ∀ j : Fin 4, j ≠ tk → cellAtInt H R (tx + (j : Int) * 1) (ty + (j : Int) * tdy) = some .black)
    (hntr : ∀ c, (R c).length < H → ¬ TopThree R c)
    (hdead : ∀ c r, Exceptional R c r ∨ PotExc H R c r →
      LLinesDead H R t ρ (fun d => decide ((R d).length % 2 = 0)) (fun d => (R d).length) c r) :
    Safe H R := by
  let E0 : Fin 5 → Bool := fun d => decide ((R d).length % 2 = 0)
  let h0 : Fin 5 → Nat := fun d => (R d).length
  have root : LInv H t ρ tx ty tdy tk E0 h0 R :=
    { tm := htm, nw := hnw, nb := hnb, valid := hv
      tGe := le_refl _, tLt := hρ_gt, tOdd := htOdd
      tAlt := fun _ h1 h2 _ => by dsimp [h0] at h1; omega
      eGe := fun _ _ => le_refl _
      eEven := fun d hd => of_decide_eq_true hd
      eAlt := fun _ _ _ h1 h2 _ => by dsimp [h0] at h1; omega
      threat := hthreat, ntr := hntr, dead := hdead }
  refine safe_of_inv2 (LInv H t ρ tx ty tdy tk E0 h0) (fun R inv => ⟨inv.tm, inv.nw⟩) ?_ R root
  intro R inv c hl
  have hl' : (R c).length < H := hl
  refine ⟨linv_white inv c hl, ?_⟩
  by_cases hfull : BoardFull H (play R c .white)
  · exact Or.inl hfull
  right
  by_cases hcap : (R c).length + 1 < H
  · have he : Legal H (play R c .white) c := by
      show (play R c .white c).length < H
      rw [play_len_self]; omega
    refine ⟨c, he, ?_⟩
    by_cases hwin_t : c = t ∧ (R t).length + 1 = ρ
    · obtain ⟨rfl, hlenρ⟩ := hwin_t
      left
      have hdir : HasFourDir H (play (play R c .white) c .black) .black tx ty 1 tdy := by
        intro j
        by_cases hjk : j = tk
        · subst hjk
          rw [htk_x, htk_y, cellAtInt_fin _ c (ρ : Int) (by omega) (by omega)]
          simp only [Int.toNat_natCast]
          rw [play_eq, stone_append, play_len_self, if_neg (by omega), if_pos (by omega)]
        · exact cell_play_mono (cell_play_mono (inv.threat j hjk) c .white) c .black
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at htdy
      rcases htdy with rfl | rfl | rfl
      · exact Or.inr (Or.inl ⟨tx, ty, hdir⟩)
      · exact Or.inr (Or.inr (Or.inl ⟨tx, ty, hdir⟩))
      · exact Or.inr (Or.inr (Or.inr ⟨tx, ty, hdir⟩))
    · by_cases hb : HasFour H (play (play R c .white) c .black) .black
      · exact Or.inl hb
      · right
        refine linv_step inv hH hρ_lt hρ_even c hl c he (Or.inl ⟨rfl, ?_⟩) hb
        intro hct; subst hct
        have := inv.tLt
        have : (R c).length + 1 ≠ ρ := fun h => hwin_t ⟨rfl, h⟩
        omega
  · -- White capped column `c` (`|R c| + 1 = H`). Find another odd-height column `e ≠ t`.
    have hcapeq : (R c).length + 1 = H := by omega
    have hodd_tot := totalStones_odd_of_white inv.tm
    have htot_even : totalStones (play R c .white) % 2 = 0 := by
      rw [totalStones_play]; omega
    have hct : c ≠ t := by
      intro h; subst h; have := inv.tLt; omega
    have ht_odd1 : (play R c .white t).length % 2 = 1 := by
      rw [play_ne _ _ _ _ hct.symm]; exact inv.tOdd
    have hex : ∃ e : Fin 5, e ≠ t ∧ (play R c .white e).length % 2 = 1 := by
      by_contra hno
      have hall : ∀ e : Fin 5, e ≠ t → (play R c .white e).length % 2 = 0 := by
        intro e het
        have : ¬ (play R c .white e).length % 2 = 1 := fun h => hno ⟨e, het, h⟩
        omega
      have hsum : totalStones (play R c .white) =
          (play R c .white 0).length + (play R c .white 1).length +
          (play R c .white 2).length + (play R c .white 3).length +
          (play R c .white 4).length := by
        unfold totalStones; simp [Fin.sum_univ_five]
      have h0e := fun h => hall 0 h; have h1e := fun h => hall 1 h
      have h2e := fun h => hall 2 h; have h3e := fun h => hall 3 h
      have h4e := fun h => hall 4 h
      have ht_cases : t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 := by
        rcases t with ⟨v, hv⟩
        match v with
        | 0 => exact Or.inl rfl
        | 1 => exact Or.inr (Or.inl rfl)
        | 2 => exact Or.inr (Or.inr (Or.inl rfl))
        | 3 => exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
        | 4 => exact Or.inr (Or.inr (Or.inr (Or.inr rfl)))
        | _ + 5 => omega
      rcases ht_cases with rfl | rfl | rfl | rfl | rfl
      · have := h1e (by decide); have := h2e (by decide); have := h3e (by decide); have := h4e (by decide); omega
      · have := h0e (by decide); have := h2e (by decide); have := h3e (by decide); have := h4e (by decide); omega
      · have := h0e (by decide); have := h1e (by decide); have := h3e (by decide); have := h4e (by decide); omega
      · have := h0e (by decide); have := h1e (by decide); have := h2e (by decide); have := h4e (by decide); omega
      · have := h0e (by decide); have := h1e (by decide); have := h2e (by decide); have := h3e (by decide); omega
    obtain ⟨e, het, he_odd⟩ := hex
    have hv1 : (play R c .white e).length ≤ H := play_valid (p := .white) inv.valid hl e
    have he_lt : (play R c .white e).length < H := by omega
    have heE : E0 e = false := by
      by_contra h
      have hE : E0 e = true := by cases h' : E0 e <;> simp_all
      have hce : c ≠ e := by
        intro hEq; subst hEq; rw [play_len_self] at he_odd; omega
      rw [play_ne _ _ _ _ hce.symm] at he_odd
      have := inv.eEven e hE
      omega
    refine ⟨e, he_lt, ?_⟩
    by_cases hb : HasFour H (play (play R c .white) e .black) .black
    · exact Or.inl hb
    · exact Or.inr (linv_step inv hH hρ_lt hρ_even c hl e he_lt (Or.inr ⟨hcapeq, het, heE⟩) hb)

#print axioms longThreat_safe

end C4W5.Compact.SG5Zero
