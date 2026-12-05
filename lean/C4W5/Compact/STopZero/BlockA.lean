import C4W5.Compact.STopZero.Common

/-!
# Zero-Shard `STop` — Block A (Grab-Top) and Reduction to `D m j`

1. `grab_top_safe`: Once Black owns `(1, 2*m - 1)`, col 1 has White only on even 0-based rows and
   col 3 has White only on odd 0-based rows; by the 2-3-4 lemma White has no non-vertical four.
   With at most one non-cover, White has no vertical four.
2. `top_of_Dj`: Reduces `Safe (2 * m) (Top m)` to `∀ j ≤ m - 1, Safe (2 * m) (D m j)`.
-/

namespace C4W5.STopZero
open Connect4 (Player opponent)
open Connect4.NarrowBoards
open C4W5

set_option linter.deprecated false

/-! ## Phase A2: Black owns `(1, 2*m - 1)` -/

/-- No White stone sits on top of a White stone on an unfilled column:
    equivalently, the top two stones of any unfilled column are not both White. -/
def NoTopWW (l : List Player) : Prop :=
  ¬ (2 ≤ l.length ∧ stone l (l.length - 1) = some .white ∧ stone l (l.length - 2) = some .white)

/-- After Black grabs `(1, 2*m - 1)`, at most one column in `{0, 2, 4}` has an uncovered White top
    (actually, `NoTopWW` holds for ALL unfilled columns because a single uncovered White top has
    at most 1 White on top, and if White stacks on it Black immediately covers!). -/
structure GrabInv (m : Nat) (R : Board 5) : Prop where
  hm : 3 ≤ m
  tm : toMove R = .white
  valid : Valid (2 * m) R
  col1 : R 1 = wb (m - 1) ++ [.white, .black]
  col3_par : (R 3).length < 2 * m → (R 3).length % 2 = 1
  col3_white : ∀ r, stone (R 3) r = some .white → r % 2 = 1
  no3 : ∀ c, NoThreeW (R c)
  noTopWW : ∀ c, (R c).length < 2 * m → NoTopWW (R c)

theorem noTopWW_append_black (l : List Player) : NoTopWW (l ++ [.black]) := by
  rintro ⟨-, h1, -⟩
  rw [stone_append] at h1
  simp only [List.length_append, List.length_singleton, Nat.add_sub_cancel,
    lt_irrefl, if_false, if_true] at h1
  cases h1

theorem grabInv_noWhiteFour {m : Nat} {R : Board 5} (inv : GrabInv m R) :
    ¬ HasFour (2 * m) R .white := by
  intro hf
  rcases hf with ⟨x, y, hd⟩ | ⟨x, y, hd⟩ | ⟨x, y, hd⟩ | ⟨x, y, hd⟩
  · exact no_vert_four_of_noThreeW inv.no3 hd
  · obtain ⟨r, hr, -, -, -, -, s1, -, s3⟩ := lemma_234 hd
    rw [inv.col1, stone_wall_grab m r (by omega) (by omega)] at s1
    have hp1 : r % 2 = 0 := by
      by_contra h; rw [if_neg h] at s1; cases s1
    have hp3 := inv.col3_white _ s3
    omega
  · obtain ⟨r, hr, -, -, -, -, s1, -, s3⟩ := lemma_234 hd
    rw [inv.col1, stone_wall_grab m r (by omega) (by omega)] at s1
    have hp1 : r % 2 = 0 := by
      by_contra h; rw [if_neg h] at s1; cases s1
    have hp3 := inv.col3_white _ s3
    omega
  · obtain ⟨r, hr, -, -, -, -, s1, -, s3⟩ := lemma_234 hd
    rw [inv.col1, stone_wall_grab m r (by omega) (by omega)] at s1
    have hp1 : r % 2 = 0 := by
      by_contra h; rw [if_neg h] at s1; cases s1
    have hp3 := inv.col3_white _ s3
    omega

theorem grabInv_white_noFour {m : Nat} {R : Board 5} (inv : GrabInv m R)
    (c : Fin 5) (hl : Legal (2 * m) R c) : ¬ HasFour (2 * m) (play R c .white) .white := by
  have hno3 : ∀ d, NoThreeW (play R c .white d) := by
    intro d
    by_cases hdc : d = c
    · subst hdc; rw [play_eq]; exact noThreeW_append_white (inv.no3 d) (inv.noTopWW d hl)
    · rw [play_ne _ _ _ _ hdc]; exact inv.no3 d
  have hcol1 : play R c .white 1 = wb (m - 1) ++ [.white, .black] := by
    have hc1 : c ≠ 1 := by
      rintro rfl
      have hlen : (R 1).length = 2 * m := by
        rw [inv.col1]; have := inv.hm; simp [wb_length]; omega
      exact absurd hl (by show ¬ (R 1).length < 2 * m; omega)
    rw [play_ne _ _ _ _ hc1.symm]; exact inv.col1
  have hcol3 : ∀ r, stone (play R c .white 3) r = some .white → r % 2 = 1 := by
    intro r hr
    by_cases hc3 : (3 : Fin 5) = c
    · subst hc3
      rw [play_eq, stone_append] at hr
      by_cases hlt : r < (R 3).length
      · rw [if_pos hlt] at hr; exact inv.col3_white r hr
      · rw [if_neg hlt] at hr
        by_cases heq : r = (R 3).length
        · have := inv.col3_par hl; omega
        · rw [if_neg heq] at hr; cases hr
    · rw [play_ne _ _ _ _ hc3] at hr; exact inv.col3_white r hr
  intro hf
  rcases hf with ⟨x, y, hd⟩ | ⟨x, y, hd⟩ | ⟨x, y, hd⟩ | ⟨x, y, hd⟩
  · exact no_vert_four_of_noThreeW hno3 hd
  · obtain ⟨r, hr, -, -, -, -, s1, -, s3⟩ := lemma_234 hd
    rw [hcol1, stone_wall_grab m r (by omega) (by omega)] at s1
    have hp1 : r % 2 = 0 := by by_contra h; rw [if_neg h] at s1; cases s1
    have hp3 := hcol3 _ s3; omega
  · obtain ⟨r, hr, -, -, -, -, s1, -, s3⟩ := lemma_234 hd
    rw [hcol1, stone_wall_grab m r (by omega) (by omega)] at s1
    have hp1 : r % 2 = 0 := by by_contra h; rw [if_neg h] at s1; cases s1
    have hp3 := hcol3 _ s3; omega
  · obtain ⟨r, hr, -, -, -, -, s1, -, s3⟩ := lemma_234 hd
    rw [hcol1, stone_wall_grab m r (by omega) (by omega)] at s1
    have hp1 : r % 2 = 0 := by by_contra h; rw [if_neg h] at s1; cases s1
    have hp3 := hcol3 _ s3; omega

theorem grabInv_safe {m : Nat} {R : Board 5} (inv : GrabInv m R) : Safe (2 * m) R := by
  refine safe_of_inv2 (GrabInv m) (fun R i => ⟨i.tm, grabInv_noWhiteFour i⟩) ?_ R inv
  intro R i c hl
  refine ⟨grabInv_white_noFour i c hl, ?_⟩
  by_cases hfull : BoardFull (2 * m) (play R c .white)
  · exact Or.inl hfull
  right
  have hc1 : c ≠ 1 := by
    rintro rfl
    have hlen : (R 1).length = 2 * m := by rw [i.col1]; have := i.hm; simp [wb_length]; omega
    exact absurd hl (by show ¬ (R 1).length < 2 * m; omega)
  have hstep_to : ∀ e, Legal (2 * m) (play R c .white) e →
      (e = c ∨ ((R c).length + 1 = 2 * m ∧ e ≠ 3)) →
      GrabInv m (play (play R c .white) e .black) := by
    intro e he hcase
    have he1 : e ≠ 1 := by
      rintro rfl
      have hlen : (play R c .white 1).length = 2 * m := by
        rw [play_ne _ _ _ _ hc1.symm, i.col1]; have := i.hm; simp [wb_length]; omega
      exact absurd he (by show ¬ (play R c .white 1).length < 2 * m; omega)
    refine ⟨i.hm, toMove_play_black (toMove_play_white i.tm c) e, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · exact play_valid (play_valid i.valid hl) he
    · rw [play_ne _ _ _ _ he1.symm, play_ne _ _ _ _ hc1.symm]; exact i.col1
    · intro hlt
      rw [play_len, play_len] at hlt ⊢
      by_cases hc3 : (3 : Fin 5) = c <;> by_cases he3 : (3 : Fin 5) = e
      · subst hc3; subst he3; simp at hlt ⊢; have := i.col3_par hl; omega
      · rcases hcase with rfl | ⟨hcap, -⟩
        · exact absurd hc3 he3
        · subst hc3; simp [he3] at hlt; omega
      · rcases hcase with rfl | ⟨-, hne⟩
        · exact absurd he3 hc3
        · exact absurd he3.symm hne
      · simp [hc3, he3] at hlt ⊢; exact i.col3_par hlt
    · intro r hr
      by_cases he3 : (3 : Fin 5) = e
      · subst he3
        rw [play_eq, stone_append] at hr
        by_cases hlt : r < (play R c .white 3).length
        · rw [if_pos hlt] at hr
          by_cases hc3 : (3 : Fin 5) = c
          · subst hc3
            rw [play_eq, stone_append] at hr
            by_cases hlt0 : r < (R 3).length
            · rw [if_pos hlt0] at hr; exact i.col3_white r hr
            · rw [if_neg hlt0] at hr
              by_cases heq0 : r = (R 3).length
              · have := i.col3_par hl; omega
              · rw [if_neg heq0] at hr; cases hr
          · rw [play_ne _ _ _ _ hc3] at hr; exact i.col3_white r hr
        · rw [if_neg hlt] at hr
          by_cases heq : r = (play R c .white 3).length
          · rw [if_pos heq] at hr; cases hr
          · rw [if_neg heq] at hr; cases hr
      · rw [play_ne _ _ _ _ he3] at hr
        by_cases hc3 : (3 : Fin 5) = c
        · subst hc3
          rw [play_eq, stone_append] at hr
          by_cases hlt0 : r < (R 3).length
          · rw [if_pos hlt0] at hr; exact i.col3_white r hr
          · rw [if_neg hlt0] at hr
            by_cases heq0 : r = (R 3).length
            · have := i.col3_par hl; omega
            · rw [if_neg heq0] at hr; cases hr
        · rw [play_ne _ _ _ _ hc3] at hr; exact i.col3_white r hr
    · intro d
      by_cases hde : d = e
      · subst hde; rw [play_eq]; apply noThreeW_append_black
        by_cases hdc : d = c
        · subst hdc; rw [play_eq]; exact noThreeW_append_white (i.no3 d) (i.noTopWW d hl)
        · rw [play_ne _ _ _ _ hdc]; exact i.no3 d
      · rw [play_ne _ _ _ _ hde]
        by_cases hdc : d = c
        · subst hdc; rw [play_eq]; exact noThreeW_append_white (i.no3 d) (i.noTopWW d hl)
        · rw [play_ne _ _ _ _ hdc]; exact i.no3 d
    · intro d hd
      by_cases hde : d = e
      · subst hde; rw [play_eq]; exact noTopWW_append_black _
      · rw [play_ne _ _ _ _ hde] at hd ⊢
        by_cases hdc : d = c
        · rcases hcase with rfl | ⟨hcap, -⟩
          · exact absurd hdc hde
          · subst hdc; rw [play_len] at hd; simp at hd; omega
        · rw [play_ne _ _ _ _ hdc] at hd ⊢; exact i.noTopWW d hd
  by_cases hcap : (R c).length + 1 < 2 * m
  · refine ⟨c, by show (play R c .white c).length < 2 * m; rw [play_len]; simp; omega,
      Or.inr (hstep_to c (by show (play R c .white c).length < 2 * m; rw [play_len]; simp; omega) (Or.inl rfl))⟩
  · have hl' : (R c).length < 2 * m := hl
    have hcapeq : (R c).length + 1 = 2 * m := by omega
    have hex : ∃ e, e ≠ 3 ∧ (play R c .white e).length ≠ 2 * m := by
      by_contra hcon
      have hall : ∀ e, e ≠ 3 → (play R c .white e).length = 2 * m := by
        intro e heq; by_contra hne; exact hcon ⟨e, heq, hne⟩
      by_cases h3full : (play R c .white 3).length = 2 * m
      · apply hfull; intro e
        by_cases heq : e = 3
        · rw [heq]; exact h3full
        · exact hall e heq
      · have ht := total_of_others_full hall
        rw [totalStones_play] at ht
        have hodd := totalStones_odd_of_white i.tm
        have h3c : (3 : Fin 5) ≠ c := by
          rintro rfl; apply h3full; rw [play_len]; simp; omega
        rw [play_ne _ _ _ _ h3c] at ht h3full
        have hv3 := i.valid 3
        have hp3 := i.col3_par (by omega)
        omega
    obtain ⟨e, heq, hne⟩ := hex
    have hle : (play R c .white e).length < 2 * m := by
      have hv := i.valid e
      rw [play_len] at hne ⊢
      by_cases hec : e = c
      · subst hec; simp at hne ⊢; omega
      · simp [hec] at hne ⊢; omega
    exact ⟨e, hle, Or.inr (hstep_to e hle (Or.inr ⟨hcapeq, heq⟩))⟩

/-! ## Phase A1: Reduction of `Top m` to `∀ j ≤ m - 1, Safe (2 * m) (D m j)` -/

/-- Board after `j` pairs on column 3 from `Top m`:
    `[ [], wb (m-1) ++ [W], centre, [B] ++ wb j, [] ]`. -/
def TopJ (m j : Nat) : B5 :=
  ofCols [] (wb (m - 1) ++ [.white]) centre ([.black] ++ wb j) []

theorem topJ_zero (m : Nat) : TopJ m 0 = Top m := by
  simp [TopJ, Top, wb]

theorem play_topJ_grab_side {m j : Nat} (hm : 3 ≤ m) (hj : j ≤ m - 1) (c : Fin 5)
    (hc : c = 0 ∨ c = 2 ∨ c = 4) :
    GrabInv m (play (play (TopJ m j) c .white) 1 .black) := by
  have htm : toMove (TopJ m j) = .white := by
    apply toMove_of_odd
    rw [TopJ, totalStones_ofCols]
    simp [wb_length, centre]; omega
  refine ⟨hm, toMove_play_black (toMove_play_white htm c) 1, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro d
    rw [play_len, play_len]
    obtain rfl | rfl | rfl | rfl | rfl := fin5_cases d <;>
      rcases hc with rfl | rfl | rfl <;>
      simp [TopJ, wb_length, centre] <;> omega
  · rcases hc with rfl | rfl | rfl <;>
      simp [play_eq, play_ne, TopJ, List.append_assoc]
  · intro _
    rcases hc with rfl | rfl | rfl <;> simp [play_ne, TopJ, wb_length]
  · intro r hr
    rcases hc with rfl | rfl | rfl <;>
      (rw [play_ne _ _ _ _ (by decide), play_ne _ _ _ _ (by decide)] at hr; simp only [TopJ, ofCols_3] at hr)
    all_goals
      rw [stone_append_list, List.length_singleton] at hr
      by_cases h0 : r = 0
      · subst h0; simp [stone] at hr
      · rw [if_neg (by omega)] at hr
        have := wb_white hr; omega
  · intro d
    obtain rfl | rfl | rfl | rfl | rfl := fin5_cases d
    · rcases hc with rfl | rfl | rfl
      · simp [play_ne, play_eq, TopJ]; rintro r ⟨h0, h1, -⟩
        have := stone_bound _ _ _ h1; simp at this
      · simp [play_ne, TopJ]; rintro r ⟨h0, -, -⟩; simp [stone] at h0
      · simp [play_ne, TopJ]; rintro r ⟨h0, -, -⟩; simp [stone] at h0
    · have h1 : play (play (TopJ m j) c .white) 1 .black 1 = wb m := by
        have hm1 : wb (m - 1) ++ [.white, .black] = wb m := by
          have : m = (m - 1) + 1 := by omega
          conv_rhs => rw [this, wb_succ]
        rcases hc with rfl | rfl | rfl <;>
          simp [play_eq, play_ne, TopJ, List.append_assoc, hm1]
      rw [h1]; exact noThreeW_wb m
    · rcases hc with rfl | rfl | rfl
      · simp [play_ne, TopJ, centre]; rintro r ⟨h0, h1, -⟩
        rcases r with _ | _ | _ | r <;> simp [stone] at h0 h1
      · simp [play_ne, play_eq, TopJ, centre]; rintro r ⟨h0, h1, -⟩
        rcases r with _ | _ | _ | _ | r <;> simp [stone] at h0 h1
      · simp [play_ne, TopJ, centre]; rintro r ⟨h0, h1, -⟩
        rcases r with _ | _ | _ | r <;> simp [stone] at h0 h1
    · rcases hc with rfl | rfl | rfl <;>
        (rw [play_ne _ _ _ _ (by decide), play_ne _ _ _ _ (by decide)]; simp only [TopJ, ofCols_3])
      all_goals
        rintro r ⟨h0, h1, -⟩
        rw [stone_append_list, List.length_singleton] at h0 h1
        by_cases hr0 : r = 0
        · subst hr0; simp [stone] at h0
        · rw [if_neg (by omega)] at h0; rw [if_neg (by omega)] at h1
          have := wb_white h0; have := wb_white h1; omega
    · rcases hc with rfl | rfl | rfl
      · simp [play_ne, TopJ]; rintro r ⟨h0, -, -⟩; simp [stone] at h0
      · simp [play_ne, TopJ]; rintro r ⟨h0, -, -⟩; simp [stone] at h0
      · simp [play_ne, play_eq, TopJ]; rintro r ⟨h0, h1, -⟩
        have := stone_bound _ _ _ h1; simp at this
  · intro d hd
    obtain rfl | rfl | rfl | rfl | rfl := fin5_cases d
    · rcases hc with rfl | rfl | rfl <;> simp [play_ne, play_eq, TopJ, NoTopWW]
    · rcases hc with rfl | rfl | rfl <;> simp [play_eq, play_ne, TopJ, wb_length] at hd <;> omega
    · rcases hc with rfl | rfl | rfl <;> simp [play_ne, play_eq, TopJ, centre, NoTopWW, stone]
    · rcases hc with rfl | rfl | rfl <;>
        (rw [play_ne _ _ _ _ (by decide), play_ne _ _ _ _ (by decide)]; simp only [TopJ, ofCols_3])
      all_goals
        rintro ⟨hge, h1, h2⟩
        simp only [List.length_append, List.length_singleton, wb_length] at hge h1 h2
        rw [stone_append_list, List.length_singleton, if_neg (by omega)] at h1
        have := wb_white h1; omega
    · rcases hc with rfl | rfl | rfl <;> simp [play_ne, play_eq, TopJ, NoTopWW]

theorem topJ_safe (m : Nat) (hm : 3 ≤ m)
    (hD : ∀ j, j ≤ m - 1 → Safe (2 * m) (D m j)) :
    ∀ k, k ≤ m - 1 → Safe (2 * m) (TopJ m (m - 1 - k)) := by
  intro k
  induction k with
  | zero =>
    intro _
    have hj : m - 1 - 0 = m - 1 := by omega
    rw [hj]
    have htm : toMove (TopJ m (m - 1)) = .white := by
      apply toMove_of_odd; rw [TopJ, totalStones_ofCols]; simp [wb_length, centre]; omega
    apply safe_white_reply htm ⟨1, by show (TopJ m (m - 1) 1).length < 2 * m; simp [TopJ, wb_length]; omega⟩
    intro c hc
    obtain rfl | rfl | rfl | rfl | rfl := fin5_cases c
    · refine ⟨1, by show (play (TopJ m (m - 1)) 0 .white 1).length < 2 * m; simp [play_ne, TopJ, wb_length]; omega,
        grabInv_safe (play_topJ_grab_side hm (le_refl _) 0 (Or.inl rfl))⟩
    · refine ⟨3, by show (play (TopJ m (m - 1)) 1 .white 3).length < 2 * m; simp [play_ne, TopJ, wb_length]; omega, ?_⟩
      have heq : play (play (TopJ m (m - 1)) 1 .white) 3 .black = D m (m - 1) := by
        simp [TopJ, D, play_ofCols_1, play_ofCols_3, List.append_assoc]
      rw [heq]; exact hD (m - 1) (le_refl _)
    · refine ⟨1, by show (play (TopJ m (m - 1)) 2 .white 1).length < 2 * m; simp [play_ne, TopJ, wb_length]; omega,
        grabInv_safe (play_topJ_grab_side hm (le_refl _) 2 (Or.inr (Or.inl rfl)))⟩
    · -- White caps col 3 at 2*m - 1 -> Black grabs (1, 2*m - 1)
      refine ⟨1, by show (play (TopJ m (m - 1)) 3 .white 1).length < 2 * m; simp [play_ne, TopJ, wb_length]; omega, ?_⟩
      apply grabInv_safe
      refine ⟨hm, toMove_play_black (toMove_play_white htm 3) 1, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · intro d; rw [play_len, play_len]
        obtain rfl | rfl | rfl | rfl | rfl := fin5_cases d <;> simp [TopJ, wb_length, centre] <;> omega
      · simp [play_eq, play_ne, TopJ, List.append_assoc]
      · intro hlt; simp [play_ne, play_eq, TopJ, wb_length] at hlt; omega
      · intro r hr
        simp only [play_ne _ _ _ _ (by decide : (3 : Fin 5) ≠ 1), play_eq, TopJ, ofCols_3] at hr
        rw [stone_append] at hr
        by_cases hlt : r < ([Player.black] ++ wb (m - 1)).length
        · rw [if_pos hlt, stone_append_list, List.length_singleton] at hr
          by_cases h0 : r = 0
          · subst h0; simp [stone] at hr
          · rw [if_neg (by omega)] at hr; have := wb_white hr; omega
        · rw [if_neg hlt] at hr
          by_cases heq : r = ([Player.black] ++ wb (m - 1)).length
          · simp [wb_length] at heq; omega
          · rw [if_neg heq] at hr; cases hr
      · intro d
        obtain rfl | rfl | rfl | rfl | rfl := fin5_cases d
        · simp [play_ne, TopJ]; rintro r ⟨h0, -, -⟩; simp [stone] at h0
        · have h1 : play (play (TopJ m (m - 1)) 3 .white) 1 .black 1 = wb m := by
            have hm1 : wb (m - 1) ++ [.white, .black] = wb m := by
              have : m = (m - 1) + 1 := by omega
              conv_rhs => rw [this, wb_succ]
            simp [play_eq, play_ne, TopJ, List.append_assoc, hm1]
          rw [h1]; exact noThreeW_wb m
        · simp [play_ne, TopJ, centre]; rintro r ⟨h0, h1, -⟩
          rcases r with _ | _ | _ | r <;> simp [stone] at h0 h1
        · simp only [play_ne _ _ _ _ (by decide : (3 : Fin 5) ≠ 1), play_eq, TopJ, ofCols_3]
          apply noThreeW_append_white
          · rintro r ⟨h0, h1, -⟩
            rw [stone_append_list, List.length_singleton] at h0 h1
            by_cases hr0 : r = 0
            · subst hr0; simp [stone] at h0
            · rw [if_neg (by omega)] at h0; rw [if_neg (by omega)] at h1
              have := wb_white h0; have := wb_white h1; omega
          · rintro ⟨hge, h1, -⟩
            simp only [List.length_append, List.length_singleton, wb_length] at hge h1
            rw [stone_append_list, List.length_singleton, if_neg (by omega)] at h1
            have := wb_white h1; omega
        · simp [play_ne, TopJ]; rintro r ⟨h0, -, -⟩; simp [stone] at h0
      · intro d hd
        obtain rfl | rfl | rfl | rfl | rfl := fin5_cases d
        · simp [play_ne, TopJ, NoTopWW]
        · simp [play_eq, play_ne, TopJ, wb_length] at hd; omega
        · simp [play_ne, TopJ, centre, NoTopWW, stone]
        · simp [play_ne, play_eq, TopJ, wb_length] at hd; omega
        · simp [play_ne, TopJ, NoTopWW]
    · refine ⟨1, by show (play (TopJ m (m - 1)) 4 .white 1).length < 2 * m; simp [play_ne, TopJ, wb_length]; omega,
        grabInv_safe (play_topJ_grab_side hm (le_refl _) 4 (Or.inr (Or.inr rfl)))⟩
  | succ k ih =>
    intro hk
    set j := m - 1 - (k + 1)
    have hj_lt : j < m - 1 := by omega
    have htm : toMove (TopJ m j) = .white := by
      apply toMove_of_odd; rw [TopJ, totalStones_ofCols]; simp [wb_length, centre]; omega
    apply safe_white_reply htm ⟨1, by show (TopJ m j 1).length < 2 * m; simp [TopJ, wb_length]; omega⟩
    intro c hc
    obtain rfl | rfl | rfl | rfl | rfl := fin5_cases c
    · refine ⟨1, by show (play (TopJ m j) 0 .white 1).length < 2 * m; simp [play_ne, TopJ, wb_length]; omega,
        grabInv_safe (play_topJ_grab_side hm (by omega) 0 (Or.inl rfl))⟩
    · refine ⟨3, by show (play (TopJ m j) 1 .white 3).length < 2 * m; simp [play_ne, TopJ, wb_length]; omega, ?_⟩
      have heq : play (play (TopJ m j) 1 .white) 3 .black = D m j := by
        simp [TopJ, D, play_ofCols_1, play_ofCols_3, List.append_assoc]
      rw [heq]; exact hD j (by omega)
    · refine ⟨1, by show (play (TopJ m j) 2 .white 1).length < 2 * m; simp [play_ne, TopJ, wb_length]; omega,
        grabInv_safe (play_topJ_grab_side hm (by omega) 2 (Or.inr (Or.inl rfl)))⟩
    · refine ⟨3, by show (play (TopJ m j) 3 .white 3).length < 2 * m; simp [play_eq, TopJ, wb_length]; omega, ?_⟩
      have heq : play (play (TopJ m j) 3 .white) 3 .black = TopJ m (m - 1 - k) := by
        have hsucc : m - 1 - k = j + 1 := by omega
        rw [hsucc]
        simp [TopJ, play_ofCols_3, wb_succ, List.append_assoc]
      rw [heq]; exact ih (by omega)
    · refine ⟨1, by show (play (TopJ m j) 4 .white 1).length < 2 * m; simp [play_ne, TopJ, wb_length]; omega,
        grabInv_safe (play_topJ_grab_side hm (by omega) 4 (Or.inr (Or.inr rfl)))⟩

/-- **Block A Master Reduction**: `Top m` is safe once every `D m j` (`0 ≤ j ≤ m - 1`) is safe. -/
theorem top_of_Dj (m : Nat) (hm : 3 ≤ m)
    (hD : ∀ j, j ≤ m - 1 → Safe (2 * m) (D m j)) : Safe (2 * m) (Top m) := by
  have h := topJ_safe m hm hD (m - 1) (le_refl _)
  have e : m - 1 - (m - 1) = 0 := by omega
  rw [e, topJ_zero] at h
  exact h

end C4W5.STopZero
