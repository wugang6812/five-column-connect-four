import C4W5.Compact.STopZero.BlockA

/-!
# Zero-Shard `STop` — Block B: `D m (m - 1)` (Pure Analytic, 0 States)

In `D m (m - 1)`, both col 1 and col 3 are full.
- Col 1 has White at even rows `0, 2, ..., 2*m - 2` and at the top cell `2*m - 1`.
- Col 3 has White ONLY at odd rows `1, 3, ..., 2*m - 3` (and Black at `0`, `2*m - 2`, `2*m - 1`).
By the 2-3-4 lemma, any non-vertical White four must hit col 1 at `2*m - 1` and col 3 at `2*m - 3`,
which is the falling diagonal `(1, 2*m-1), (2, 2*m-2), (3, 2*m-3), (4, 2*m-4)`.
Black purely covers on `{0, 2, 4}` (falling back to `{0, 4}` on cap), keeping col 2 at odd length
until col 2 is capped, so `(2, 2*m - 2)` is Black!
-/

namespace C4W5.STopZero
open Connect4 (Player opponent)
open Connect4.NarrowBoards
open C4W5

set_option linter.deprecated false

structure BlockBInv (m : Nat) (R : Board 5) : Prop where
  hm : 3 ≤ m
  tm : toMove R = .white
  valid : Valid (2 * m) R
  col1 : R 1 = wb (m - 1) ++ [.white, .white]
  col3 : R 3 = [.black] ++ wb (m - 1) ++ [.black]
  col2_ge : 3 ≤ (R 2).length
  col2_blk : ∀ r, 2 ≤ r → r < (R 2).length → r % 2 = 0 → stone (R 2) r = some .black
  col2_par : (R 2).length < 2 * m → (R 2).length % 2 = 1
  side_even : (R 2).length < 2 * m → (R 0).length % 2 = 0 ∧ (R 4).length % 2 = 0
  no3 : ∀ c, NoThreeW (R c)
  noTopW : ∀ c, (R c).length < 2 * m → (R c).length = 0 ∨ stone (R c) ((R c).length - 1) = some .black

theorem blockB_noWhiteFour {m : Nat} {R : Board 5}
    (hm : 3 ≤ m)
    (h1 : R 1 = wb (m - 1) ++ [.white, .white])
    (h3 : R 3 = [.black] ++ wb (m - 1) ++ [.black])
    (h2 : stone (R 2) (2 * m - 2) ≠ some .white)
    (hno3 : ∀ c, NoThreeW (R c)) :
    ¬ HasFour (2 * m) R .white := by
  intro hf
  rcases hf with ⟨x, y, hd⟩ | ⟨x, y, hd⟩ | ⟨x, y, hd⟩ | ⟨x, y, hd⟩
  · exact no_vert_four_of_noThreeW hno3 hd
  · -- horizontal (dy = 0): col 1 and col 3 at same row r
    obtain ⟨r, hr, -, -, -, -, s1, -, s3⟩ := lemma_234 hd
    have er0 : ((r : Int) + 2 * 0).toNat = r := by omega
    rw [er0] at s3
    rw [h1, stone_wall_full m r (by omega) (by omega)] at s1
    rw [h3, stone_d_col3] at s3
    by_cases hlt : r < 2 * (m - 1)
    · rw [if_pos hlt] at s1
      have hp1 : r % 2 = 0 := by by_contra h; rw [if_neg h] at s1; cases s1
      by_cases h0 : r = 0
      · subst h0; simp at s3
      · rw [if_neg h0, if_pos (by omega), if_neg (by omega)] at s3; cases s3
    · have hr2 : r = 2 * m - 2 ∨ r = 2 * m - 1 := by omega
      rcases hr2 with rfl | rfl
      · rw [if_neg (by omega), if_pos (by omega), if_neg (by omega)] at s3; cases s3
      · rw [if_neg (by omega), if_neg (by omega), if_pos (by omega)] at s3; cases s3
  · -- rising diagonal (dy = 1): col 1 at r, col 3 at r + 2
    obtain ⟨r, hr, -, -, -, h2lt, s1, -, s3⟩ := lemma_234 hd
    rw [h1, stone_wall_full m r (by omega) (by omega)] at s1
    rw [h3, stone_d_col3] at s3
    have hrlt : r < 2 * (m - 1) := by omega
    rw [if_pos hrlt] at s1
    have hp1 : r % 2 = 0 := by by_contra h; rw [if_neg h] at s1; cases s1
    have er : ((r : Int) + 2 * 1).toNat = r + 2 := by omega
    rw [er] at s3
    by_cases hlt3 : r + 2 < 2 * (m - 1) + 1
    · rw [if_neg (by omega), if_pos hlt3, if_neg (by omega)] at s3; cases s3
    · have : r + 2 = 2 * (m - 1) + 1 := by omega
      omega
  · -- falling diagonal (dy = -1): col 1 at r, col 2 at r - 1, col 3 at r - 2
    obtain ⟨r, hr, -, -, h2ge, -, s1, s2, s3⟩ := lemma_234 hd
    rw [h1, stone_wall_full m r (by omega) (by omega)] at s1
    rw [h3, stone_d_col3] at s3
    have er2 : ((r : Int) + -1).toNat = r - 1 := by omega
    have er3 : ((r : Int) + 2 * -1).toNat = r - 2 := by omega
    rw [er2] at s2; rw [er3] at s3
    by_cases hlt : r < 2 * (m - 1)
    · rw [if_pos hlt] at s1
      have hp1 : r % 2 = 0 := by by_contra h; rw [if_neg h] at s1; cases s1
      by_cases h0 : r - 2 = 0
      · rw [if_pos h0] at s3; cases s3
      · rw [if_neg h0, if_pos (by omega), if_neg (by omega)] at s3; cases s3
    · have hr2 : r = 2 * m - 2 ∨ r = 2 * m - 1 := by omega
      rcases hr2 with rfl | rfl
      · rw [if_neg (by omega), if_pos (by omega), if_neg (by omega)] at s3; cases s3
      · rw [show 2 * m - 1 - 1 = 2 * m - 2 by omega] at s2; exact h2 s2

theorem blockBInv_col2_not_white {m : Nat} {R : Board 5} (inv : BlockBInv m R) :
    stone (R 2) (2 * m - 2) ≠ some .white := by
  intro hw
  have hlt := stone_bound _ _ _ hw
  have hb := inv.col2_blk (2 * m - 2) (by have := inv.hm; omega) hlt (by have := inv.hm; omega)
  rw [hb] at hw; cases hw

theorem blockBInv_noTopWW {m : Nat} {R : Board 5} (inv : BlockBInv m R)
    (c : Fin 5) (hl : (R c).length < 2 * m) : NoTopWW (R c) := by
  rintro ⟨hge, h1, -⟩
  rcases inv.noTopW c hl with h0 | hb
  · omega
  · rw [hb] at h1; cases h1

theorem d_last_safe (m : Nat) (hm : 3 ≤ m) : Safe (2 * m) (D m (m - 1)) := by
  have root : BlockBInv m (D m (m - 1)) := by
    refine ⟨hm, ?_, ?_, rfl, rfl, by simp [D, centre], ?_, ?_, ?_, ?_, ?_⟩
    · apply toMove_of_odd; rw [D, totalStones_ofCols]
      simp [wb_length, centre]; omega
    · intro c
      obtain rfl | rfl | rfl | rfl | rfl := fin5_cases c <;>
        simp [D, wb_length, centre] <;> omega
    · intro r hr1 hr2 hr3
      simp [D, centre] at hr2 ⊢
      have : r = 2 := by omega
      subst this; rfl
    · intro _; simp [D, centre]
    · intro _; simp [D]
    · intro c
      obtain rfl | rfl | rfl | rfl | rfl := fin5_cases c
      · simp [D]; rintro r ⟨h0, -, -⟩; simp [stone] at h0
      · simp only [D, ofCols_1]; exact noThreeW_wall_full m (by omega)
      · simp [D, centre]; rintro r ⟨h0, h1, -⟩
        rcases r with _ | _ | _ | r <;> simp [stone] at h0 h1
      · simp only [D, ofCols_3]
        rintro r ⟨h0, h1, -⟩
        rw [stone_d_col3] at h0 h1
        by_cases h00 : r = 0
        · subst h00; simp at h0
        · by_cases hlt1 : r < 2 * (m - 1) + 1
          · rw [if_neg h00, if_pos hlt1] at h0
            by_cases hlt2 : r + 1 < 2 * (m - 1) + 1
            · rw [if_neg (by omega), if_pos hlt2] at h1
              by_cases hp : r % 2 = 1
              · rw [if_neg (by omega)] at h1; cases h1
              · rw [if_neg hp] at h0; cases h0
            · rw [if_neg (by omega), if_neg hlt2] at h1
              by_cases heq : r + 1 = 2 * (m - 1) + 1
              · rw [if_pos heq] at h1; cases h1
              · rw [if_neg heq] at h1; cases h1
          · rw [if_neg h00, if_neg hlt1] at h0
            by_cases heq : r = 2 * (m - 1) + 1
            · rw [if_pos heq] at h0; cases h0
            · rw [if_neg heq] at h0; cases h0
      · simp [D]; rintro r ⟨h0, -, -⟩; simp [stone] at h0
    · intro c hc
      obtain rfl | rfl | rfl | rfl | rfl := fin5_cases c
      · left; simp [D]
      · simp [D, wb_length] at hc; omega
      · right; simp [D, centre, stone]
      · simp [D, wb_length] at hc; omega
      · left; simp [D]
  refine safe_of_inv2 (BlockBInv m)
    (fun R i => ⟨i.tm, blockB_noWhiteFour i.hm i.col1 i.col3 (blockBInv_col2_not_white i) i.no3⟩)
    ?_ (D m (m - 1)) root
  intro R i c hl
  have hc1 : c ≠ 1 := by
    rintro rfl; have hlen : (R 1).length = 2 * m := by rw [i.col1]; exact wall_full_len m (by have := i.hm; omega)
    exact absurd hl (by show ¬ (R 1).length < 2 * m; omega)
  have hc3 : c ≠ 3 := by
    rintro rfl; have hlen : (R 3).length = 2 * m := by rw [i.col3]; rw [col3_init_len]; omega
    exact absurd hl (by show ¬ (R 3).length < 2 * m; omega)
  have h2_nw : stone (play R c .white 2) (2 * m - 2) ≠ some .white := by
    intro hw
    by_cases hc2 : (2 : Fin 5) = c
    · subst hc2
      rw [play_eq, stone_append] at hw
      by_cases hlt : 2 * m - 2 < (R 2).length
      · rw [if_pos hlt] at hw; exact blockBInv_col2_not_white i hw
      · rw [if_neg hlt] at hw
        by_cases heq : 2 * m - 2 = (R 2).length
        · have := i.col2_par hl; omega
        · rw [if_neg heq] at hw; cases hw
    · rw [play_ne _ _ _ _ hc2] at hw; exact blockBInv_col2_not_white i hw
  have hno3_w : ∀ d, NoThreeW (play R c .white d) := by
    intro d
    by_cases hdc : d = c
    · subst hdc; rw [play_eq]; exact noThreeW_append_white (i.no3 d) (blockBInv_noTopWW i d hl)
    · rw [play_ne _ _ _ _ hdc]; exact i.no3 d
  refine ⟨blockB_noWhiteFour i.hm (by rw [play_ne _ _ _ _ hc1.symm]; exact i.col1)
    (by rw [play_ne _ _ _ _ hc3.symm]; exact i.col3) h2_nw hno3_w, ?_⟩
  by_cases hfull : BoardFull (2 * m) (play R c .white)
  · exact Or.inl hfull
  right
  have mk_next : ∀ e, Legal (2 * m) (play R c .white) e →
      (e = c ∨ ((R c).length + 1 = 2 * m ∧ (R 2).length = 2 * m)) ∨
      (c = 2 ∧ (R 2).length + 1 = 2 * m ∧ e ≠ 2) →
      BlockBInv m (play (play R c .white) e .black) := by
    intro e he hcase
    have he1 : e ≠ 1 := by
      rintro rfl; have hlen : (play R c .white 1).length = 2 * m := by
        rw [play_ne _ _ _ _ hc1.symm, i.col1]; exact wall_full_len m (by have := i.hm; omega)
      exact absurd he (by show ¬ (play R c .white 1).length < 2 * m; omega)
    have he3 : e ≠ 3 := by
      rintro rfl; have hlen : (play R c .white 3).length = 2 * m := by
        rw [play_ne _ _ _ _ hc3.symm, i.col3]; rw [col3_init_len]; omega
      exact absurd he (by show ¬ (play R c .white 3).length < 2 * m; omega)
    refine ⟨i.hm, toMove_play_black (toMove_play_white i.tm c) e, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · exact play_valid (play_valid i.valid hl) he
    · rw [play_ne _ _ _ _ he1.symm, play_ne _ _ _ _ hc1.symm]; exact i.col1
    · rw [play_ne _ _ _ _ he3.symm, play_ne _ _ _ _ hc3.symm]; exact i.col3
    · rw [play_len, play_len]; have := i.col2_ge; omega
    · intro r hr1 hr2 hr3
      by_cases hc2 : (2 : Fin 5) = c
      · subst hc2
        by_cases he2 : (2 : Fin 5) = e
        · subst he2
          have hp2 := i.col2_par hl
          exact blackOnPar_play_pair i.col2_blk (by omega) (by omega) r hr1 hr2 hr3
        · rw [play_ne _ _ _ _ he2] at hr2 ⊢
          rw [play_eq, stone_append]
          rw [play_len] at hr2; simp at hr2
          by_cases hlt : r < (R 2).length
          · rw [if_pos hlt]; exact i.col2_blk r hr1 hlt hr3
          · have hp2 := i.col2_par hl; omega
      · by_cases he2 : (2 : Fin 5) = e
        · subst he2; rw [play_eq, play_ne _ _ _ _ hc2] at hr2 ⊢
          exact blackOnPar_play_black i.col2_blk r hr1 hr2 hr3
        · rw [play_ne _ _ _ _ he2, play_ne _ _ _ _ hc2] at hr2 ⊢
          exact i.col2_blk r hr1 hr2 hr3
    · intro hlt
      rw [play_len, play_len] at hlt ⊢
      rcases hcase with (hec | ⟨-, h2f⟩) | ⟨hc2eq, h2c, he2⟩
      · rw [hec] at hlt ⊢
        by_cases hc2 : (2 : Fin 5) = c
        · subst hc2; simp at hlt ⊢; have := i.col2_par hl; omega
        · simp [hc2] at hlt ⊢; exact i.col2_par hlt
      · omega
      · rw [hc2eq] at hlt; simp [he2.symm] at hlt; omega
    · intro hlt
      rw [play_len, play_len] at hlt
      rcases hcase with (hec | ⟨-, h2f⟩) | ⟨hc2eq, h2c, he2⟩
      · rw [hec] at hlt
        have hlt0 : (R 2).length < 2 * m := by
          by_cases hc2 : (2 : Fin 5) = c
          · subst hc2; simp at hlt; omega
          · simp [hc2] at hlt; omega
        have ⟨h0e, h4e⟩ := i.side_even hlt0
        constructor
        · rw [play_len, play_len, hec]; by_cases hc0 : (0 : Fin 5) = c
          · subst hc0; simp; omega
          · simp [hc0]; omega
        · rw [play_len, play_len, hec]; by_cases hc4 : (4 : Fin 5) = c
          · subst hc4; simp; omega
          · simp [hc4]; omega
      · omega
      · rw [hc2eq] at hlt; simp [he2.symm] at hlt; omega
    · intro d
      by_cases hde : d = e
      · subst hde; rw [play_eq]; exact noThreeW_append_black (hno3_w d)
      · rw [play_ne _ _ _ _ hde]; exact hno3_w d
    · intro d hd
      by_cases hde : d = e
      · subst hde; right; rw [play_eq, stone_append]; simp
      · rw [play_ne _ _ _ _ hde] at hd ⊢
        by_cases hdc : d = c
        · subst hdc
          rcases hcase with (h | ⟨hcap, -⟩) | ⟨rfl, hcap, -⟩
          · exact absurd h.symm hde
          · rw [play_len] at hd; simp at hd; omega
          · rw [play_len] at hd; simp at hd; omega
        · rw [play_ne _ _ _ _ hdc] at hd ⊢; exact i.noTopW d hd
  by_cases hcap : (R c).length + 1 < 2 * m
  · have hle : Legal (2 * m) (play R c .white) c := by
      show (play R c .white c).length < 2 * m; rw [play_len]; simp; omega
    exact ⟨c, hle, Or.inr (mk_next c hle (Or.inl (Or.inl rfl)))⟩
  · have hl' : (R c).length < 2 * m := hl
    have hcapeq : (R c).length + 1 = 2 * m := by omega
    obtain ⟨e, he⟩ := exists_legal (play_valid i.valid hl) hfull
    by_cases hc2 : c = 2
    · subst hc2
      have he2 : e ≠ 2 := by
        rintro rfl; have hlen : (play R 2 .white 2).length = 2 * m := by rw [play_len]; simp; omega
        exact absurd he (by show ¬ (play R 2 .white 2).length < 2 * m; omega)
      exact ⟨e, he, Or.inr (mk_next e he (Or.inr ⟨rfl, hcapeq, he2⟩))⟩
    · have h2f : (R 2).length = 2 * m := by
        by_contra hlt2
        have hv2 := i.valid 2
        have ⟨h0e, h4e⟩ := i.side_even (by omega)
        obtain rfl | rfl | rfl | rfl | rfl := fin5_cases c
        · omega
        · exact hc1 rfl
        · exact hc2 rfl
        · exact hc3 rfl
        · omega
      exact ⟨e, he, Or.inr (mk_next e he (Or.inl (Or.inr ⟨hcapeq, h2f⟩)))⟩

end C4W5.STopZero
