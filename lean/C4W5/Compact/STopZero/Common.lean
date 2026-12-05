import C4W5.Theory.ClaimSide
import C4W5.Tree.Chain

/-!
# Zero-Shard `STop` — Common Board, Wall, and Geometry Helpers

0-based columns `0, 1, 2, 3, 4` and 0-based rows `0 .. 2*m - 1`.
Matches `C4W5.Top m = ofCols [] (wb (m - 1) ++ [.white]) centre [.black] []`.
-/

namespace C4W5.STopZero
open Connect4 (Player opponent)
open Connect4.NarrowBoards
open C4W5

set_option linter.deprecated false

/-- `D m j`: board after White plays `j` pairs on column 3 and caps `(1, 2*m - 1)`,
    and Black replies on column 3. White to move. -/
def D (m j : Nat) : B5 :=
  ofCols [] (wb (m - 1) ++ [.white, .white]) centre ([.black] ++ wb j ++ [.black]) []

/-! ## Basic column & stone helpers -/

theorem stone_append_list (l₁ l₂ : List Player) (r : Nat) :
    stone (l₁ ++ l₂) r = if r < l₁.length then stone l₁ r else stone l₂ (r - l₁.length) := by
  induction l₁ generalizing r with
  | nil => simp
  | cons a t ih =>
    cases r with
    | zero => simp [stone]
    | succ r =>
      simp only [List.cons_append, stone, List.length_cons]
      rw [ih r]
      by_cases h : r < t.length
      · rw [if_pos h, if_pos (by omega)]
      · rw [if_neg h, if_neg (by omega)]
        congr 1; omega

theorem stone_wb_white {n r : Nat} (h : stone (wb n) r = some .white) :
    r < 2 * n ∧ r % 2 = 0 := by
  exact ⟨by have := stone_bound _ _ _ h; rwa [wb_length] at this, wb_white h⟩

theorem stone_wb_black {n r : Nat} (h : stone (wb n) r = some .black) :
    r < 2 * n ∧ r % 2 = 1 := by
  exact ⟨by have := stone_bound _ _ _ h; rwa [wb_length] at this, wb_black h⟩

theorem stone_wall_full (m r : Nat) (hm : 1 ≤ m) (hr : r < 2 * m) :
    stone (wb (m - 1) ++ [.white, .white]) r =
      some (if r < 2 * (m - 1) then (if r % 2 = 0 then .white else .black) else .white) := by
  rw [stone_append_list, wb_length]
  by_cases h1 : r < 2 * (m - 1)
  · rw [if_pos h1, if_pos h1, stone_wb, if_pos h1]
  · rw [if_neg h1, if_neg h1]
    have h2 : r - 2 * (m - 1) = 0 ∨ r - 2 * (m - 1) = 1 := by omega
    rcases h2 with h2 | h2 <;> rw [h2] <;> rfl


theorem stone_wall_full_1 (m : Nat) (hm : 3 ≤ m) :
    stone (wb (m - 1) ++ [.white, .white]) 1 = some .black := by
  rw [stone_wall_full m 1 (by omega) (by omega), if_pos (by omega)]; rfl

theorem stone_wall_full_3 (m : Nat) (hm : 3 ≤ m) :
    stone (wb (m - 1) ++ [.white, .white]) 3 = some .black := by
  rw [stone_wall_full m 3 (by omega) (by omega), if_pos (by omega)]; rfl

theorem stone_wall_grab (m r : Nat) (hm : 1 ≤ m) (hr : r < 2 * m) :
    stone (wb (m - 1) ++ [.white, .black]) r =
      some (if r % 2 = 0 then .white else .black) := by
  have heq : wb (m - 1) ++ [.white, .black] = wb m := by
    have : m = (m - 1) + 1 := by omega
    conv_rhs => rw [this, wb_succ]
  rw [heq, stone_wb, if_pos hr]

theorem stone_d_col3 (j r : Nat) :
    stone ([.black] ++ wb j ++ [.black]) r =
      if r = 0 then some .black
      else if r < 2 * j + 1 then some (if r % 2 = 1 then .white else .black)
      else if r = 2 * j + 1 then some .black
      else none := by
  rw [stone_append_list, List.length_append, List.length_singleton, wb_length]
  by_cases h0 : r = 0
  · subst h0; simp [stone]
  · by_cases h1 : r < 1 + 2 * j
    · rw [if_pos h1, if_neg h0, if_pos (by omega)]
      rw [stone_append_list, List.length_singleton, if_neg (by omega), stone_wb, if_pos (by omega)]
      by_cases hp : r % 2 = 1
      · rw [if_pos hp, if_pos (by omega)]
      · rw [if_neg hp, if_neg (by omega)]
    · rw [if_neg h1, if_neg h0, if_neg (by omega)]
      by_cases h2 : r = 2 * j + 1
      · rw [if_pos h2]
        have : r - (1 + 2 * j) = 0 := by omega
        rw [this]; rfl
      · rw [if_neg h2]
        have : 1 ≤ r - (1 + 2 * j) := by omega
        exact stone_none [.black] _ (by simpa using this)

theorem col3_init_len (j : Nat) : ([Player.black] ++ wb j ++ [Player.black]).length = 2 * j + 2 := by
  simp [wb_length]; try omega

theorem wall_full_len (m : Nat) (hm : 1 ≤ m) :
    (wb (m - 1) ++ [Player.white, Player.white]).length = 2 * m := by
  simp [wb_length]; try omega

/-! ## 2-3-4 Lemma for five columns -/

/-- Every non-vertical 4-in-a-row on 5 columns hits columns 1, 2, 3 at rows `r`, `r + dy`, `r + 2*dy`. -/
theorem lemma_234 {H : Nat} {R : Board 5} {p : Player} {x y dy : Int}
    (hd : HasFourDir H R p x y 1 dy) :
    ∃ r : Nat, (r : Int) < (H : Int) ∧
      0 ≤ (r : Int) + dy ∧ (r : Int) + dy < (H : Int) ∧
      0 ≤ (r : Int) + 2 * dy ∧ (r : Int) + 2 * dy < (H : Int) ∧
      stone (R 1) r = some p ∧
      stone (R 2) ((r : Int) + dy).toNat = some p ∧
      stone (R 3) ((r : Int) + 2 * dy).toNat = some p := by
  have hx01 : x = 0 ∨ x = 1 := by
    obtain ⟨c0, hx0, -, -, -⟩ := cellAtInt_some (hd 0)
    obtain ⟨c3, hx3, -, -, -⟩ := cellAtInt_some (hd 3)
    have h0 := c0.isLt; have h3 := c3.isLt
    simp only [Fin.val_zero, Nat.cast_zero, zero_mul, add_zero] at hx0
    have h3v : ((3 : Fin 4) : Int) = 3 := rfl
    rw [h3v] at hx3
    omega
  rcases hx01 with rfl | rfl
  · -- x = 0: indices 1, 2, 3 hit cols 1, 2, 3
    obtain ⟨c1, hx1, hy10, hy1h, s1⟩ := cellAtInt_some (hd 1)
    obtain ⟨c2, hx2, hy20, hy2h, s2⟩ := cellAtInt_some (hd 2)
    obtain ⟨c3, hx3, hy30, hy3h, s3⟩ := cellAtInt_some (hd 3)
    have hc1 : c1 = 1 := Fin.ext (by simp at hx1; omega)
    have hc2 : c2 = 2 := Fin.ext (by simp at hx2; omega)
    have hc3 : c3 = 3 := Fin.ext (by simp at hx3; omega)
    subst hc1; subst hc2; subst hc3
    refine ⟨(y + (1 : Fin 4) * dy).toNat, by omega, by omega, by omega, by omega, by omega, s1, ?_, ?_⟩
    · have e : (((y + (1 : Fin 4) * dy).toNat : Nat) : Int) + dy = y + (2 : Fin 4) * dy := by
        have : ((1 : Fin 4) : Int) = 1 := rfl
        have : ((2 : Fin 4) : Int) = 2 := rfl
        omega
      rw [e]; exact s2
    · have e : (((y + (1 : Fin 4) * dy).toNat : Nat) : Int) + 2 * dy = y + (3 : Fin 4) * dy := by
        have : ((1 : Fin 4) : Int) = 1 := rfl
        have : ((3 : Fin 4) : Int) = 3 := rfl
        omega
      rw [e]; exact s3
  · -- x = 1: indices 0, 1, 2 hit cols 1, 2, 3
    obtain ⟨c1, hx1, hy10, hy1h, s1⟩ := cellAtInt_some (hd 0)
    obtain ⟨c2, hx2, hy20, hy2h, s2⟩ := cellAtInt_some (hd 1)
    obtain ⟨c3, hx3, hy30, hy3h, s3⟩ := cellAtInt_some (hd 2)
    have hc1 : c1 = 1 := Fin.ext (by simp at hx1; omega)
    have hc2 : c2 = 2 := Fin.ext (by simp at hx2; omega)
    have hc3 : c3 = 3 := Fin.ext (by simp at hx3; omega)
    subst hc1; subst hc2; subst hc3
    refine ⟨(y + (0 : Fin 4) * dy).toNat, by omega, by omega, by omega, by omega, by omega, s1, ?_, ?_⟩
    · have e : (((y + (0 : Fin 4) * dy).toNat : Nat) : Int) + dy = y + (1 : Fin 4) * dy := by
        have : ((0 : Fin 4) : Int) = 0 := rfl
        have : ((1 : Fin 4) : Int) = 1 := rfl
        omega
      rw [e]; exact s2
    · have e : (((y + (0 : Fin 4) * dy).toNat : Nat) : Int) + 2 * dy = y + (2 : Fin 4) * dy := by
        have : ((0 : Fin 4) : Int) = 0 := rfl
        have : ((2 : Fin 4) : Int) = 2 := rfl
        omega
      rw [e]; exact s3

/-! ## Vertical 4-in-a-row elimination -/

/-- No three consecutive White stones in a column. -/
def NoThreeW (l : List Player) : Prop :=
  ∀ r, ¬ (stone l r = some .white ∧ stone l (r + 1) = some .white ∧ stone l (r + 2) = some .white)

theorem noThreeW_append_black {l : List Player} (h : NoThreeW l) : NoThreeW (l ++ [.black]) := by
  intro r ⟨h0, h1, h2⟩
  rw [stone_append] at h0 h1 h2
  have hb : ∀ k, (if k < l.length then stone l k else if k = l.length then some .black else none) = some .white →
      k < l.length ∧ stone l k = some .white := by
    intro k hk
    by_cases hlt : k < l.length
    · rw [if_pos hlt] at hk; exact ⟨hlt, hk⟩
    · rw [if_neg hlt] at hk
      by_cases heq : k = l.length
      · rw [if_pos heq] at hk; cases hk
      · rw [if_neg heq] at hk; cases hk
  exact h r ⟨(hb _ h0).2, (hb _ h1).2, (hb _ h2).2⟩

theorem noThreeW_append_white {l : List Player} (h : NoThreeW l)
    (htop : ¬ (2 ≤ l.length ∧ stone l (l.length - 1) = some .white ∧ stone l (l.length - 2) = some .white)) :
    NoThreeW (l ++ [.white]) := by
  intro r ⟨h0, h1, h2⟩
  by_cases hlt : r + 2 < l.length
  · rw [stone_append, if_pos (by omega)] at h0
    rw [stone_append, if_pos (by omega)] at h1
    rw [stone_append, if_pos hlt] at h2
    exact h r ⟨h0, h1, h2⟩
  · have hb := stone_bound _ _ _ h2
    simp only [List.length_append, List.length_singleton] at hb
    have hr : r + 2 = l.length := by omega
    rw [stone_append, if_pos (by omega)] at h0
    rw [stone_append, if_pos (by omega)] at h1
    apply htop
    refine ⟨by omega, ?_, ?_⟩
    · have : l.length - 1 = r + 1 := by omega
      rw [this]; exact h1
    · have : l.length - 2 = r := by omega
      rw [this]; exact h0

theorem no_vert_four_of_noThreeW {H : Nat} {R : Board 5} (h : ∀ c, NoThreeW (R c))
    {x y : Int} (hd : HasFourDir H R .white x y 0 1) : False := by
  obtain ⟨c0, hx0, hy0, -, s0⟩ := cellAtInt_some (hd 0)
  obtain ⟨c1, hx1, -, -, s1⟩ := cellAtInt_some (hd 1)
  obtain ⟨c2, hx2, -, -, s2⟩ := cellAtInt_some (hd 2)
  have e1 : c1 = c0 := Fin.ext (by simp at hx0 hx1; omega)
  have e2 : c2 = c0 := Fin.ext (by simp at hx0 hx2; omega)
  rw [e1] at s1; rw [e2] at s2
  have r0 : (y + (0 : Fin 4) * 1).toNat = y.toNat := by simp
  have r1 : (y + (1 : Fin 4) * 1).toNat = y.toNat + 1 := by simp; omega
  have r2 : (y + (2 : Fin 4) * 1).toNat = y.toNat + 2 := by simp; omega
  rw [r0] at s0; rw [r1] at s1; rw [r2] at s2
  exact h c0 y.toNat ⟨s0, s1, s2⟩

theorem noThreeW_wb (n : Nat) : NoThreeW (wb n) := by
  rintro r ⟨h0, h1, -⟩
  have := wb_white h0; have := wb_white h1; omega

theorem noThreeW_wall_full (m : Nat) (hm : 1 ≤ m) : NoThreeW (wb (m - 1) ++ [.white, .white]) := by
  intro r ⟨h0, h1, h2⟩
  have b2 := stone_bound _ _ _ h2
  rw [wall_full_len m hm] at b2
  rw [stone_wall_full m r hm (by omega)] at h0
  rw [stone_wall_full m (r + 1) hm (by omega)] at h1
  rw [stone_wall_full m (r + 2) hm (by omega)] at h2
  by_cases hlt : r + 1 < 2 * (m - 1)
  · rw [if_pos (by omega)] at h0; rw [if_pos hlt] at h1
    by_cases hp : r % 2 = 0
    · rw [if_neg (by omega)] at h1; cases h1
    · rw [if_neg hp] at h0; cases h0
  · have hr : r = 2 * m - 3 := by omega
    rw [if_pos (by omega), if_neg (by omega)] at h0; cases h0

/-! ## Explicit Black 4-in-a-row constructors -/

theorem hasFour_of_four_cells {H : Nat} {R : Board 5} {p : Player}
    (x y dx dy : Int)
    (hdir : (dx = 0 ∧ dy = 1) ∨ (dx = 1 ∧ dy = 0) ∨ (dx = 1 ∧ dy = 1) ∨ (dx = 1 ∧ dy = -1))
    (h0 : cellAtInt H R x y = some p)
    (h1 : cellAtInt H R (x + dx) (y + dy) = some p)
    (h2 : cellAtInt H R (x + 2 * dx) (y + 2 * dy) = some p)
    (h3 : cellAtInt H R (x + 3 * dx) (y + 3 * dy) = some p) :
    HasFour H R p := by
  have hd : HasFourDir H R p x y dx dy := by
    intro i
    fin_cases i
    · simpa using h0
    · simpa using h1
    · simpa using h2
    · simpa using h3
  rcases hdir with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact Or.inl ⟨x, y, hd⟩
  · exact Or.inr (Or.inl ⟨x, y, hd⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨x, y, hd⟩))
  · exact Or.inr (Or.inr (Or.inr ⟨x, y, hd⟩))

theorem blackFour_horiz {H : Nat} {R : Board 5} (c0 : Fin 5) (h01 : c0.val + 3 < 5) (r : Nat) (hr : r < H)
    (s0 : stone (R c0) r = some .black)
    (s1 : stone (R ⟨c0.val + 1, by omega⟩) r = some .black)
    (s2 : stone (R ⟨c0.val + 2, by omega⟩) r = some .black)
    (s3 : stone (R ⟨c0.val + 3, by omega⟩) r = some .black) :
    HasFour H R .black := by
  apply hasFour_of_four_cells (c0.val : Int) (r : Int) 1 0 (Or.inr (Or.inl ⟨rfl, rfl⟩))
  · rw [cellAtInt_fin R c0 (r : Int) (by omega) (by omega)]; simpa using s0
  · have e : (c0.val : Int) + 1 = ((⟨c0.val + 1, by omega⟩ : Fin 5).val : Int) := by simp
    rw [e, add_zero, cellAtInt_fin R _ (r : Int) (by omega) (by omega)]; simpa using s1
  · have e : (c0.val : Int) + 2 * 1 = ((⟨c0.val + 2, by omega⟩ : Fin 5).val : Int) := by simp
    rw [e, mul_zero, add_zero, cellAtInt_fin R _ (r : Int) (by omega) (by omega)]; simpa using s2
  · have e : (c0.val : Int) + 3 * 1 = ((⟨c0.val + 3, by omega⟩ : Fin 5).val : Int) := by simp
    rw [e, mul_zero, add_zero, cellAtInt_fin R _ (r : Int) (by omega) (by omega)]; simpa using s3

theorem blackFour_diag_up {H : Nat} {R : Board 5} (c0 : Fin 5) (h01 : c0.val + 3 < 5) (r : Nat) (hr : r + 3 < H)
    (s0 : stone (R c0) r = some .black)
    (s1 : stone (R ⟨c0.val + 1, by omega⟩) (r + 1) = some .black)
    (s2 : stone (R ⟨c0.val + 2, by omega⟩) (r + 2) = some .black)
    (s3 : stone (R ⟨c0.val + 3, by omega⟩) (r + 3) = some .black) :
    HasFour H R .black := by
  apply hasFour_of_four_cells (c0.val : Int) (r : Int) 1 1 (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))
  · rw [cellAtInt_fin R c0 (r : Int) (by omega) (by omega)]; simpa using s0
  · have ex : (c0.val : Int) + 1 = ((⟨c0.val + 1, by omega⟩ : Fin 5).val : Int) := by simp
    have ey : ((r : Int) + 1).toNat = r + 1 := by omega
    rw [ex, cellAtInt_fin R _ _ (by omega) (by omega), ey]; exact s1
  · have ex : (c0.val : Int) + 2 * 1 = ((⟨c0.val + 2, by omega⟩ : Fin 5).val : Int) := by simp
    have ey : ((r : Int) + 2 * 1).toNat = r + 2 := by omega
    rw [ex, cellAtInt_fin R _ _ (by omega) (by omega), ey]; exact s2
  · have ex : (c0.val : Int) + 3 * 1 = ((⟨c0.val + 3, by omega⟩ : Fin 5).val : Int) := by simp
    have ey : ((r : Int) + 3 * 1).toNat = r + 3 := by omega
    rw [ex, cellAtInt_fin R _ _ (by omega) (by omega), ey]; exact s3

theorem blackFour_diag_down {H : Nat} {R : Board 5} (c0 : Fin 5) (h01 : c0.val + 3 < 5) (r : Nat)
    (hr1 : 3 ≤ r) (hr2 : r < H)
    (s0 : stone (R c0) r = some .black)
    (s1 : stone (R ⟨c0.val + 1, by omega⟩) (r - 1) = some .black)
    (s2 : stone (R ⟨c0.val + 2, by omega⟩) (r - 2) = some .black)
    (s3 : stone (R ⟨c0.val + 3, by omega⟩) (r - 3) = some .black) :
    HasFour H R .black := by
  apply hasFour_of_four_cells (c0.val : Int) (r : Int) 1 (-1) (Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩)))
  · rw [cellAtInt_fin R c0 (r : Int) (by omega) (by omega)]; simpa using s0
  · have ex : (c0.val : Int) + 1 = ((⟨c0.val + 1, by omega⟩ : Fin 5).val : Int) := by simp
    have ey : ((r : Int) + -1).toNat = r - 1 := by omega
    rw [ex, cellAtInt_fin R _ _ (by omega) (by omega), ey]; exact s1
  · have ex : (c0.val : Int) + 2 * 1 = ((⟨c0.val + 2, by omega⟩ : Fin 5).val : Int) := by simp
    have ey : ((r : Int) + 2 * -1).toNat = r - 2 := by omega
    rw [ex, cellAtInt_fin R _ _ (by omega) (by omega), ey]; exact s2
  · have ex : (c0.val : Int) + 3 * 1 = ((⟨c0.val + 3, by omega⟩ : Fin 5).val : Int) := by simp
    have ey : ((r : Int) + 3 * -1).toNat = r - 3 := by omega
    rw [ex, cellAtInt_fin R _ _ (by omega) (by omega), ey]; exact s3

/-! ## Pure-cover alternating parity helper -/

/-- Column `l` has Black on all rows `r` with `h0 ≤ r < l.length` and `r % 2 = p`. -/
def BlackOnPar (l : List Player) (h0 p : Nat) : Prop :=
  ∀ r, h0 ≤ r → r < l.length → r % 2 = p → stone l r = some .black

theorem blackOnPar_play_pair {l : List Player} {h0 p : Nat}
    (hb : BlackOnPar l h0 p) (hpar : l.length % 2 = 1 - p) (hp : p < 2) :
    BlackOnPar (l ++ [.white] ++ [.black]) h0 p := by
  intro r hr1 hr2 hr3
  simp only [List.length_append, List.length_singleton] at hr2
  rw [stone_append, stone_append]
  by_cases hlt : r < l.length
  · rw [if_pos (by simp; omega), if_pos hlt]
    exact hb r hr1 hlt hr3
  · have hr_eq : r = l.length + 1 := by omega
    rw [if_neg (by simp; omega), if_pos (by simp; omega)]

theorem blackOnPar_play_black {l : List Player} {h0 p : Nat}
    (hb : BlackOnPar l h0 p) : BlackOnPar (l ++ [.black]) h0 p := by
  intro r hr1 hr2 hr3
  simp only [List.length_append, List.length_singleton] at hr2
  rw [stone_append]
  by_cases hlt : r < l.length
  · rw [if_pos hlt]; exact hb r hr1 hlt hr3
  · rw [if_neg hlt, if_pos (by omega)]

end C4W5.STopZero
