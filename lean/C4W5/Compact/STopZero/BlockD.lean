import C4W5.Compact.STopZero.BlockB

/-!
# Zero-Shard `STop` — Block D: Pure Analytic Proofs of `D m 1` and `D m 0` (0 States)

Completely eliminates `gk5` (20k–60k nodes) and small-height brute force:
1. Shared `noWhiteFour_of_exc_killer` & `wall_full_exc` (also reused by Block C).
2. `d1_safe`: `∀ m ≥ 3, Safe (2 * m) (D m 1)` — forced `W0 → B2`, then pure cover with at most
   ONE cap (`col 0 → col 4`), because `(4, 3)` and `(4, 4)` are instant Black wins!
3. `d0_safe`: `∀ m ≥ 3, Safe (2 * m) (D m 0)` — forced `W4 → B4`, Phase 0 → Phase 1A / Phase 1B,
   with ZERO caps in Phase 1A and Phase 1B, because `(0, 4)` (and `(3, 3)` in 1B) are instant Black wins!
-/

namespace C4W5.STopZero
open Connect4 (Player opponent)
open Connect4.NarrowBoards
open C4W5

set_option linter.deprecated false

/-! ## Shared Helpers (reused by Block D and Block C) -/

theorem wall_full_exc {m r : Nat} (hm : 3 ≤ m)
    (he : stone (wb (m - 1) ++ [.white, .white]) r = some .white ∧
      (r = 0 ∨ stone (wb (m - 1) ++ [.white, .white]) (r - 1) = some .white)) :
    r = 0 ∨ r = 2 * m - 1 := by
  obtain ⟨h1, h2⟩ := he
  have hb1 := stone_bound _ _ _ h1
  rw [wall_full_len m (by first | omega | (have := i.hm; omega))] at hb1
  rcases h2 with rfl | h2
  · exact Or.inl rfl
  · by_cases hr0 : r = 0
    · exact Or.inl hr0
    rw [stone_wall_full m r (by omega) (by omega)] at h1
    rw [stone_wall_full m (r - 1) (by omega) (by omega)] at h2
    by_cases hlt : r < 2 * (m - 1)
    · rw [if_pos hlt] at h1; rw [if_pos (by omega)] at h2
      by_cases hp : r % 2 = 0
      · rw [if_neg (by omega)] at h2; cases h2
      · rw [if_neg hp] at h1; cases h1
    · have hr2 : r = 2 * m - 2 ∨ r = 2 * m - 1 := by omega
      rcases hr2 with rfl | rfl
      · rw [if_pos (by omega), if_neg (by omega)] at h2; cases h2
      · exact Or.inr rfl

theorem no_black_four_of_no_outer {H : Nat} {R : Board 5}
    (h0 : ∀ r, stone (R 0) r ≠ some .black)
    (h4 : ∀ r, stone (R 4) r ≠ some .black)
    (hv : ∀ c r, ¬ (stone (R c) r = some .black ∧ stone (R c) (r + 1) = some .black ∧
      stone (R c) (r + 2) = some .black ∧ stone (R c) (r + 3) = some .black)) :
    ¬ HasFour H R .black := by
  intro hf
  obtain ⟨d, hdlt, x, y, hdir⟩ := exists_dir hf
  by_cases hd0 : d = 0
  · subst hd0
    obtain ⟨c0, hx0, hy0, -, s0⟩ := cellAtInt_some (hdir 0)
    obtain ⟨c1, hx1, -, -, s1⟩ := cellAtInt_some (hdir 1)
    obtain ⟨c2, hx2, -, -, s2⟩ := cellAtInt_some (hdir 2)
    obtain ⟨c3, hx3, -, -, s3⟩ := cellAtInt_some (hdir 3)
    simp [dxI, dyI] at hx0 hx1 hx2 hx3 s0 s1 s2 s3
    have e1 : c1 = c0 := Fin.ext (by omega)
    have e2 : c2 = c0 := Fin.ext (by omega)
    have e3 : c3 = c0 := Fin.ext (by omega)
    rw [e1] at s1; rw [e2] at s2; rw [e3] at s3
    have r1 : (y + 1).toNat = y.toNat + 1 := by omega
    have r2 : (y + 2).toNat = y.toNat + 2 := by omega
    have r3 : (y + 3).toNat = y.toNat + 3 := by omega
    rw [r1] at s1; rw [r2] at s2; rw [r3] at s3
    exact hv c0 y.toNat ⟨s0, s1, s2, s3⟩
  · have hdx : dxI d = 1 := by simp [dxI, hd0]
    have a0 := hdir 0; have a3 := hdir 3
    rw [hdx] at a0 a3
    obtain ⟨c0, hx0, -, -, s0⟩ := cellAtInt_some a0
    obtain ⟨c3, hx3, -, -, s3⟩ := cellAtInt_some a3
    have hc0 := c0.isLt; have hc3 := c3.isLt
    simp only [Fin.val_zero, Nat.cast_zero, zero_mul, add_zero] at hx0
    have h3v : ((3 : Fin 4) : Int) = 3 := rfl; rw [h3v] at hx3
    by_cases hx : x = 0
    · have : c0 = 0 := Fin.ext (by omega); subst this; exact h0 _ s0
    · have : c3 = 4 := Fin.ext (by omega); subst this; exact h4 _ s3

theorem wall_full_no_two_black {m r : Nat} (hm : 3 ≤ m) :
    ¬ (stone (wb (m - 1) ++ [.white, .white]) r = some .black ∧
       stone (wb (m - 1) ++ [.white, .white]) (r + 1) = some .black) := by
  rintro ⟨h0, h1⟩
  have hb1 := stone_bound _ _ _ h1; rw [wall_full_len m (by first | omega | (have := i.hm; omega))] at hb1
  rw [stone_wall_full m r (by omega) (by omega)] at h0
  rw [stone_wall_full m (r + 1) (by omega) (by omega)] at h1
  by_cases hlt : r + 1 < 2 * (m - 1)
  · rw [if_pos (by omega)] at h0; rw [if_pos hlt] at h1
    by_cases hp : r % 2 = 0
    · rw [if_pos hp] at h0; cases h0
    · rw [if_pos (by omega)] at h1; cases h1
  · rw [if_neg hlt] at h1; cases h1

/-- Extract a stone from `HasFourDir H R .white x y 1 dy` at any column `c' : Fin 5` inside the 4-window. -/
theorem fourDir_stone_at {H : Nat} {R : Board 5} {x y dy : Int}
    (hd : HasFourDir H R .white x y 1 dy) (c : Fin 5) (r : Nat)
    (hxc : ∃ i : Fin 4, x + (i : Int) * 1 = (c.val : Int) ∧ (y + (i : Int) * dy).toNat = r)
    (c' : Fin 5) (hwin : x ≤ (c'.val : Int) ∧ (c'.val : Int) ≤ x + 3) :
    0 ≤ (r : Int) + ((c'.val : Int) - (c.val : Int)) * dy ∧
    (r : Int) + ((c'.val : Int) - (c.val : Int)) * dy < (H : Int) ∧
    stone (R c') ((r : Int) + ((c'.val : Int) - (c.val : Int)) * dy).toNat = some .white := by
  obtain ⟨i, hxi, hyi⟩ := hxc
  have hyi0 : 0 ≤ y + (i : Int) * dy := by
    obtain ⟨_, -, h0, -, -⟩ := cellAtInt_some (hd i); exact h0
  have hj_lt : ((c'.val : Int) - x).toNat < 4 := by omega
  let j : Fin 4 := ⟨((c'.val : Int) - x).toNat, hj_lt⟩
  obtain ⟨cj, hxj, hyj0, hyjh, sj⟩ := cellAtInt_some (hd j)
  have hcj : cj = c' := Fin.ext (by
    have : (j : Int) = (c'.val : Int) - x := by simp [j]; omega
    rw [this] at hxj; omega)
  rw [hcj] at sj
  have heq : y + (j : Int) * dy = (r : Int) + ((c'.val : Int) - (c.val : Int)) * dy := by
    have hjv : (j : Int) = (c'.val : Int) - x := by simp [j]; omega
    have hrv : (r : Int) = y + (i : Int) * dy := by rw [← hyi]; exact Int.toNat_of_nonneg hyi0
    rw [hjv, hrv]
    have hdiff : (c'.val : Int) - x = (i : Int) + ((c'.val : Int) - (c.val : Int)) := by omega
    rw [hdiff, Int.add_mul]
    omega
  rw [heq] at hyj0 hyjh sj
  exact ⟨hyj0, hyjh, sj⟩

/-- Unified Shift-Down killer for all `D_j` boards (`0 ≤ j ≤ m - 2`). -/
theorem noWhiteFour_of_exc_killer {m : Nat} {R : Board 5} (hm : 3 ≤ m)
    (hnb : ¬ HasFour (2 * m) R .black)
    (hno3 : ∀ c, NoThreeW (R c))
    (h11 : stone (R 1) 1 = some .black)
    (h20 : stone (R 2) 0 = some .black)
    (h22 : stone (R 2) 2 = some .black)
    (h3top1 : stone (R 3) (2 * m - 1) ≠ some .white)
    (h3top3 : stone (R 3) (2 * m - 3) ≠ some .white)
    (hexc : ∀ c r, Exceptional R c r →
      (c = 1 ∧ r = 0 ∧ (stone (R 3) 2 ≠ some .white ∨ stone (R 4) 3 ≠ some .white)) ∨
      (c = 1 ∧ r = 2 * m - 1) ∨
      (c = 0 ∧ r = 0) ∨
      (c = 4 ∧ r = 0) ∨
      (c = 0 ∧ r = 1 ∧ (stone (R 2) 3 ≠ some .white ∨ stone (R 3) 4 ≠ some .white)) ∨
      (c = 4 ∧ r = 1 ∧ stone (R 3) 2 ≠ some .white) ∨
      (c = 2 ∧ r = 4 ∧ (R 3).length ≤ 3)) :
    ¬ HasFour (2 * m) R .white := by
  intro hf
  obtain ⟨d, hdlt, x, y, hdir⟩ := exists_dir hf
  by_cases hd0 : d = 0
  · subst hd0
    have hdir' : HasFourDir (2 * m) R .white x y 0 1 := fun i => by
      have := hdir i; simpa [dxI, dyI] using this
    exact no_vert_four_of_noThreeW hno3 hdir'
  · have hdx : dxI d = 1 := by simp [dxI, hd0]
    have hdy : dyI d = 0 ∨ dyI d = 1 ∨ dyI d = -1 := by
      have : d = 1 ∨ d = 2 ∨ d = 3 := by omega
      rcases this with rfl | rfl | rfl <;> simp [dyI]
    have hdirs : (dxI d = 0 ∧ dyI d = 1) ∨ (dxI d = 1 ∧ dyI d = 0) ∨
        (dxI d = 1 ∧ dyI d = 1) ∨ (dxI d = 1 ∧ dyI d = -1) := by
      rcases hdy with h | h | h
      · exact Or.inr (Or.inl ⟨hdx, h⟩)
      · exact Or.inr (Or.inr (Or.inl ⟨hdx, h⟩))
      · exact Or.inr (Or.inr (Or.inr ⟨hdx, h⟩))
    obtain ⟨i, c, hx, he⟩ := exists_exceptional_in_line hdirs hnb hdir
    rw [hdx] at hx hdir
    have hx01 : x = 0 ∨ x = 1 := by
      obtain ⟨c0, hx0, -, -, -⟩ := cellAtInt_some (hdir 0)
      obtain ⟨c3, hx3, -, -, -⟩ := cellAtInt_some (hdir 3)
      have h0 := c0.isLt; have h3 := c3.isLt
      simp only [Fin.val_zero, Nat.cast_zero, zero_mul, add_zero] at hx0
      have h3v : ((3 : Fin 4) : Int) = 3 := rfl
      rw [h3v] at hx3; omega
    generalize hr_def : (y + (i : Int) * dyI d).toNat = r at he
    have hxc : ∃ i : Fin 4, x + (i : Int) * 1 = (c.val : Int) ∧ (y + (i : Int) * dyI d).toNat = r :=
      ⟨i, hx, hr_def⟩
    rcases hexc c r he with
      ⟨rfl, hr0, hkill⟩ | ⟨rfl, hrtop⟩ | ⟨rfl, hr0⟩ | ⟨rfl, hr0⟩ |
      ⟨rfl, hr1, hkill⟩ | ⟨rfl, hr1, hkill⟩ | ⟨rfl, hr4, hlen3⟩
    · subst hr0
      rcases hdy with hdy0 | hdy1 | hdy2
      · obtain ⟨-, -, s2⟩ := fourDir_stone_at hdir 1 0 hxc 2 (by omega)
        rw [hdy0] at s2; simp at s2; rw [h20] at s2; cases s2
      · rcases hx01 with rfl | rfl
        · obtain ⟨hy0, -, -⟩ := fourDir_stone_at hdir 1 0 hxc 0 (by omega)
          rw [hdy1] at hy0; omega
        · obtain ⟨-, -, s3⟩ := fourDir_stone_at hdir 1 0 hxc 3 (by omega)
          obtain ⟨-, -, s4⟩ := fourDir_stone_at hdir 1 0 hxc 4 (by omega)
          rw [hdy1] at s3 s4; simp at s3 s4
          rcases hkill with hk | hk
          · exact hk (by simpa using s3)
          · exact hk (by simpa using s4)
      · obtain ⟨hy0, -, -⟩ := fourDir_stone_at hdir 1 0 hxc 2 (by omega)
        rw [hdy2] at hy0; omega
    · subst hrtop
      rcases hdy with hdy0 | hdy1 | hdy2
      · obtain ⟨-, -, s3⟩ := fourDir_stone_at hdir 1 (2 * m - 1) hxc 3 (by omega)
        rw [hdy0] at s3; simp at s3; exact h3top1 (by simpa using s3)
      · obtain ⟨-, hyh, -⟩ := fourDir_stone_at hdir 1 (2 * m - 1) hxc 2 (by omega)
        rw [hdy1] at hyh; omega
      · obtain ⟨-, -, s3⟩ := fourDir_stone_at hdir 1 (2 * m - 1) hxc 3 (by omega)
        rw [hdy2] at s3
        have e : (((2 * m - 1 : Nat) : Int) + (((3 : Fin 5).val : Int) - ((1 : Fin 5).val : Int)) * -1).toNat = 2 * m - 3 := by simp; omega
        rw [e] at s3; exact h3top3 s3
    · subst hr0
      have hx0 : x = 0 := by rcases hx01 with rfl | rfl; rfl; have := i.isLt; omega
      subst hx0
      rcases hdy with hdy0 | hdy1 | hdy2
      · obtain ⟨-, -, s2⟩ := fourDir_stone_at hdir 0 0 hxc 2 (by omega)
        rw [hdy0] at s2; simp at s2; rw [h20] at s2; cases s2
      · obtain ⟨-, -, s1⟩ := fourDir_stone_at hdir 0 0 hxc 1 (by omega)
        rw [hdy1] at s1; simp at s1; rw [h11] at s1; cases s1
      · obtain ⟨hy0, -, -⟩ := fourDir_stone_at hdir 0 0 hxc 1 (by omega)
        rw [hdy2] at hy0; omega
    · subst hr0
      have hx1 : x = 1 := by rcases hx01 with rfl | rfl; (have := i.isLt; omega); rfl
      subst hx1
      rcases hdy with hdy0 | hdy1 | hdy2
      · obtain ⟨-, -, s2⟩ := fourDir_stone_at hdir 4 0 hxc 2 (by omega)
        rw [hdy0] at s2; simp at s2; rw [h20] at s2; cases s2
      · obtain ⟨hy0, -, -⟩ := fourDir_stone_at hdir 4 0 hxc 3 (by omega)
        rw [hdy1] at hy0; omega
      · obtain ⟨-, -, s2⟩ := fourDir_stone_at hdir 4 0 hxc 2 (by omega)
        rw [hdy2] at s2
        have e : (((0 : Nat) : Int) + (((2 : Fin 5).val : Int) - ((4 : Fin 5).val : Int)) * -1).toNat = 2 := by decide
        rw [e] at s2; rw [h22] at s2; cases s2
    · subst hr1
      have hx0 : x = 0 := by rcases hx01 with rfl | rfl; rfl; have := i.isLt; omega
      subst hx0
      rcases hdy with hdy0 | hdy1 | hdy2
      · obtain ⟨-, -, s1⟩ := fourDir_stone_at hdir 0 1 hxc 1 (by omega)
        rw [hdy0] at s1; simp at s1; rw [h11] at s1; cases s1
      · obtain ⟨-, -, s2⟩ := fourDir_stone_at hdir 0 1 hxc 2 (by omega)
        obtain ⟨-, -, s3⟩ := fourDir_stone_at hdir 0 1 hxc 3 (by omega)
        rw [hdy1] at s2 s3
        have e2 : (((1 : Nat) : Int) + (((2 : Fin 5).val : Int) - ((0 : Fin 5).val : Int)) * 1).toNat = 3 := by decide
        have e3 : (((1 : Nat) : Int) + (((3 : Fin 5).val : Int) - ((0 : Fin 5).val : Int)) * 1).toNat = 4 := by decide
        rw [e2] at s2; rw [e3] at s3
        rcases hkill with hk | hk
        · exact hk s2
        · exact hk s3
      · obtain ⟨hy0, -, -⟩ := fourDir_stone_at hdir 0 1 hxc 2 (by omega)
        rw [hdy2] at hy0; omega
    · subst hr1
      have hx1 : x = 1 := by rcases hx01 with rfl | rfl; (have := i.isLt; omega); rfl
      subst hx1
      rcases hdy with hdy0 | hdy1 | hdy2
      · obtain ⟨-, -, s1⟩ := fourDir_stone_at hdir 4 1 hxc 1 (by omega)
        rw [hdy0] at s1; simp at s1; rw [h11] at s1; cases s1
      · obtain ⟨hy0, -, -⟩ := fourDir_stone_at hdir 4 1 hxc 2 (by omega)
        rw [hdy1] at hy0; omega
      · obtain ⟨-, -, s3⟩ := fourDir_stone_at hdir 4 1 hxc 3 (by omega)
        rw [hdy2] at s3
        have e3 : (((1 : Nat) : Int) + (((3 : Fin 5).val : Int) - ((4 : Fin 5).val : Int)) * -1).toNat = 2 := by decide
        rw [e3] at s3; exact hkill s3
    · subst hr4
      obtain ⟨-, -, s3⟩ := fourDir_stone_at hdir 2 4 hxc 3 (by omega)
      have hb := stone_bound _ _ _ s3
      rcases hdy with hdy0 | hdy1 | hdy2
      · rw [hdy0] at hb; omega
      · rw [hdy1] at hb; omega
      · rw [hdy2] at hb; omega

/-! ## Block D1: `D m 1` (Pure Analytic, 0 States, at most 1 cap!) -/

structure D1Inv (m : Nat) (R : Board 5) : Prop where
  hm : 3 ≤ m
  tm : toMove R = .white
  nb : ¬ HasFour (2 * m) R .black
  valid : Valid (2 * m) R
  col1 : R 1 = wb (m - 1) ++ [.white, .white]
  c2_bot : stone (R 2) 0 = some .black ∧ stone (R 2) 2 = some .black ∧ stone (R 2) 3 = some .black
  c3_bot : stone (R 3) 2 = some .black ∧ stone (R 3) 3 = some .black
  c2_even : (R 2).length % 2 = 0 ∧ 4 ≤ (R 2).length
  c3_even : (R 3).length % 2 = 0 ∧ 4 ≤ (R 3).length
  c3_odd_blk : BlackOnPar (R 3) 3 1
  c0_par : (R 0).length < 2 * m → (R 0).length % 2 = 1
  c4_state : ((R 0).length < 2 * m ∧ (R 4).length % 2 = 0 ∧ (R 4).length ≤ 2) ∨
             ((R 0).length = 2 * m ∧ (R 4).length % 2 = 1 ∧ (R 4).length ≤ 3)
  no3 : ∀ c, NoThreeW (R c)
  noTopWW : ∀ c, (R c).length < 2 * m → NoTopWW (R c)
  exc : ∀ c r, Exceptional R c r →
    (c = 1 ∧ r = 0) ∨ (c = 1 ∧ r = 2 * m - 1) ∨ (c = 0 ∧ r = 0) ∨ (c = 0 ∧ r = 1) ∨ (c = 4 ∧ r = 0)
  pot : ∀ c, (R c).length < 2 * m →
    ((R c).length = 0 ∨ stone (R c) ((R c).length - 1) = some .white) →
    (c = 0 ∧ (R 0).length = 1) ∨ (c = 4 ∧ (R 4).length = 0)

theorem d1Inv_noWhiteFour {m : Nat} {R : Board 5} (i : D1Inv m R) : ¬ HasFour (2 * m) R .white := by
  apply noWhiteFour_of_exc_killer i.hm i.nb i.no3
  · rw [i.col1, stone_wall_full_1 m (by first | assumption | (have := i.hm; omega))]
  · exact i.c2_bot.1
  · exact i.c2_bot.2.1
  · intro hw; have hlt := stone_bound _ _ _ hw
    have hb := i.c3_odd_blk (2 * m - 1) (by have := i.hm; omega) hlt (by have := i.hm; omega)
    rw [hb] at hw; cases hw
  · intro hw; have hlt := stone_bound _ _ _ hw
    have hb := i.c3_odd_blk (2 * m - 3) (by have := i.hm; omega) hlt (by have := i.hm; omega)
    rw [hb] at hw; cases hw
  · intro c r he
    rcases i.exc c r he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact Or.inl ⟨rfl, rfl, Or.inl (by rw [i.c3_bot.1]; decide)⟩
    · exact Or.inr (Or.inl ⟨rfl, rfl⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, Or.inl (by rw [i.c2_bot.2.2]; decide)⟩))))
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))

theorem d1Inv_white_noFour {m : Nat} {R : Board 5} (i : D1Inv m R) (c : Fin 5) (hl : Legal (2 * m) R c) :
    ¬ HasFour (2 * m) (play R c .white) .white := by
  have hc1 : c ≠ 1 := by
    rintro rfl; have hlen : (R 1).length = 2 * m := by rw [i.col1]; exact wall_full_len m (by first | omega | (have := i.hm; omega))
    exact absurd hl (by show ¬ (R 1).length < 2 * m; omega)
  have hnb1 : ¬ HasFour (2 * m) (play R c .white) .black :=
    fun h => i.nb (hasFour_play_other (by decide) h)
  apply noWhiteFour_of_exc_killer i.hm hnb1
  · intro d
    by_cases hdc : d = c
    · rw [hdc, play_eq]; exact noThreeW_append_white (i.no3 c) (i.noTopWW c hl)
    · rw [play_ne _ _ _ _ hdc]; exact i.no3 d
  · rw [play_ne _ _ _ _ hc1.symm, i.col1, stone_wall_full_1 m (by first | assumption | (have := i.hm; omega))]
  · by_cases hc2 : (2 : Fin 5) = c
    · subst hc2; rw [play_eq, stone_append, if_pos (by have := i.c2_even.2; omega)]; exact i.c2_bot.1
    · rw [play_ne _ _ _ _ hc2]; exact i.c2_bot.1
  · by_cases hc2 : (2 : Fin 5) = c
    · subst hc2; rw [play_eq, stone_append, if_pos (by have := i.c2_even.2; omega)]; exact i.c2_bot.2.1
    · rw [play_ne _ _ _ _ hc2]; exact i.c2_bot.2.1
  · intro hw
    by_cases hc3 : (3 : Fin 5) = c
    · subst hc3; rw [play_eq, stone_append] at hw
      by_cases hlt : 2 * m - 1 < (R 3).length
      · rw [if_pos hlt] at hw; have hb := i.c3_odd_blk _ (by have := i.hm; omega) hlt (by have := i.hm; omega)
        rw [hb] at hw; cases hw
      · rw [if_neg hlt] at hw
        by_cases heq : 2 * m - 1 = (R 3).length
        · have := i.c3_even.1; have := i.hm; omega
        · rw [if_neg heq] at hw; cases hw
    · rw [play_ne _ _ _ _ hc3] at hw
      have hlt := stone_bound _ _ _ hw
      have hb := i.c3_odd_blk _ (by have := i.hm; omega) hlt (by have := i.hm; omega)
      rw [hb] at hw; cases hw
  · intro hw
    by_cases hc3 : (3 : Fin 5) = c
    · subst hc3; rw [play_eq, stone_append] at hw
      by_cases hlt : 2 * m - 3 < (R 3).length
      · rw [if_pos hlt] at hw; have hb := i.c3_odd_blk _ (by have := i.hm; omega) hlt (by have := i.hm; omega)
        rw [hb] at hw; cases hw
      · rw [if_neg hlt] at hw
        by_cases heq : 2 * m - 3 = (R 3).length
        · have := i.c3_even.1; have := i.hm; omega
        · rw [if_neg heq] at hw; cases hw
    · rw [play_ne _ _ _ _ hc3] at hw
      have hlt := stone_bound _ _ _ hw
      have hb := i.c3_odd_blk _ (by have := i.hm; omega) hlt (by have := i.hm; omega)
      rw [hb] at hw; cases hw
  · intro d r he
    have hc3_2 : stone (play R c .white 3) 2 ≠ some .white := by
      by_cases hc3 : (3 : Fin 5) = c
      · subst hc3; rw [play_eq, stone_append, if_pos (by have := i.c3_even.2; omega), i.c3_bot.1]; decide
      · rw [play_ne _ _ _ _ hc3, i.c3_bot.1]; decide
    have hc2_3 : stone (play R c .white 2) 3 ≠ some .white := by
      by_cases hc2 : (2 : Fin 5) = c
      · subst hc2; rw [play_eq, stone_append, if_pos (by have := i.c2_even.2; omega), i.c2_bot.2.2]; decide
      · rw [play_ne _ _ _ _ hc2, i.c2_bot.2.2]; decide
    rcases exceptional_play he with h0 | ⟨rfl, hr, -, htop⟩
    · rcases i.exc d r h0 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact Or.inl ⟨rfl, rfl, Or.inl hc3_2⟩
      · exact Or.inr (Or.inl ⟨rfl, rfl⟩)
      · exact Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, Or.inl hc2_3⟩))))
      · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))
    · rcases i.pot d hl htop with ⟨rfl, hlen⟩ | ⟨rfl, hlen⟩
      · rw [hlen] at hr; subst hr
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, Or.inl hc2_3⟩))))
      · rw [hlen] at hr; subst hr
        exact Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))

theorem d1Inv_safe {m : Nat} {R : Board 5} (inv : D1Inv m R) : Safe (2 * m) R := by
  refine safe_of_inv2 (D1Inv m) (fun R i => ⟨i.tm, d1Inv_noWhiteFour i⟩) ?_ R inv
  intro R i c hl
  have hc1 : c ≠ 1 := by
    rintro rfl; have hlen : (R 1).length = 2 * m := by rw [i.col1]; exact wall_full_len m (by first | omega | (have := i.hm; omega))
    exact absurd hl (by show ¬ (R 1).length < 2 * m; omega)
  refine ⟨d1Inv_white_noFour i c hl, ?_⟩
  by_cases hfull : BoardFull (2 * m) (play R c .white)
  · exact Or.inl hfull
  right
  by_cases hcap : (R c).length + 1 < 2 * m
  · have he : Legal (2 * m) (play R c .white) c := by
      show (play R c .white c).length < 2 * m; rw [play_len]; simp; omega
    refine ⟨c, he, ?_⟩
    by_cases hb : HasFour (2 * m) (play (play R c .white) c .black) .black
    · exact Or.inl hb
    have h4_not_high : c = 4 → (R 4).length ≠ 2 ∧ (R 4).length ≠ 3 := by
      rintro rfl
      constructor
      · intro hlen2; apply hb
        apply blackFour_horiz 1 (by decide) 3 (by have := i.hm; omega)
        · rw [play_ne _ _ _ _ (by decide), play_ne _ _ _ _ (by decide), i.col1,
            stone_wall_full_3 m (by first | assumption | (have := i.hm; omega))]
        · show stone (play (play R 4 .white) 4 .black 2) 3 = some .black
          rw [play_ne _ _ _ _ (by decide), play_ne _ _ _ _ (by decide)]; exact i.c2_bot.2.2
        · show stone (play (play R 4 .white) 4 .black 3) 3 = some .black
          rw [play_ne _ _ _ _ (by decide), play_ne _ _ _ _ (by decide)]; exact i.c3_bot.2
        · show stone (play (play R 4 .white) 4 .black 4) 3 = some .black
          rw [play_eq, play_eq, stone_append]; simp [hlen2]
      · intro hlen3; apply hb
        apply blackFour_diag_up 1 (by decide) 1 (by have := i.hm; omega)
        · rw [play_ne _ _ _ _ (by decide), play_ne _ _ _ _ (by decide), i.col1,
            stone_wall_full_1 m (by first | assumption | (have := i.hm; omega))]
        · show stone (play (play R 4 .white) 4 .black 2) 2 = some .black
          rw [play_ne _ _ _ _ (by decide), play_ne _ _ _ _ (by decide)]; exact i.c2_bot.2.1
        · show stone (play (play R 4 .white) 4 .black 3) 3 = some .black
          rw [play_ne _ _ _ _ (by decide), play_ne _ _ _ _ (by decide)]; exact i.c3_bot.2
        · show stone (play (play R 4 .white) 4 .black 4) 4 = some .black
          rw [play_eq, play_eq, stone_append]; simp [hlen3]
    right
    refine ⟨i.hm, toMove_play_black (toMove_play_white i.tm c) c, hb, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · exact play_valid (play_valid i.valid hl) he
    · rw [play_ne _ _ _ _ hc1.symm, play_ne _ _ _ _ hc1.symm]; exact i.col1
    · by_cases hc2 : (2 : Fin 5) = c
      · subst hc2; refine ⟨?_, ?_, ?_⟩ <;>
          (rw [play_eq, play_eq, stone_append, stone_append,
            if_pos (by rw [List.length_append, List.length_singleton]; have := i.c2_even.2; omega),
            if_pos (by have := i.c2_even.2; omega)]; first | exact i.c2_bot.1 | exact i.c2_bot.2.1 | exact i.c2_bot.2.2)
      · rw [play_ne _ _ _ _ hc2, play_ne _ _ _ _ hc2]; exact i.c2_bot
    · by_cases hc3 : (3 : Fin 5) = c
      · subst hc3; refine ⟨?_, ?_⟩ <;>
          (rw [play_eq, play_eq, stone_append, stone_append, if_pos (by simp; have := i.c3_even.2; omega),
            if_pos (by have := i.c3_even.2; omega)]; first | exact i.c3_bot.1 | exact i.c3_bot.2)
      · rw [play_ne _ _ _ _ hc3, play_ne _ _ _ _ hc3]; exact i.c3_bot
    · rw [play_len, play_len]; have := i.c2_even; split_ifs <;> exact ⟨by omega, by omega⟩
    · rw [play_len, play_len]; have := i.c3_even; split_ifs <;> exact ⟨by omega, by omega⟩
    · by_cases hc3 : (3 : Fin 5) = c
      · subst hc3; rw [play_eq, play_eq]; exact blackOnPar_play_pair i.c3_odd_blk (by have := i.c3_even.1; omega) (by decide)
      · rw [play_ne _ _ _ _ hc3, play_ne _ _ _ _ hc3]; exact i.c3_odd_blk
    · intro hlt; rw [play_len, play_len] at hlt ⊢
      by_cases hc0 : (0 : Fin 5) = c
      · subst hc0; simp at hlt ⊢; have := i.c0_par hl; omega
      · simp [hc0] at hlt ⊢; exact i.c0_par hlt
    · rcases i.c4_state with ⟨h0lt, h4e, h4le⟩ | ⟨h0f, h4o, h4le⟩
      · left; simp only [play_len]
        by_cases hc0 : (0 : Fin 5) = c
        · subst hc0; have := i.c0_par hl; have hl' : (R 0).length < 2 * m := hl
          refine ⟨by simp; omega, by simp; omega, by simp; omega⟩
        · by_cases hc4 : (4 : Fin 5) = c
          · subst hc4; have ⟨hne2, _⟩ := h4_not_high rfl
            refine ⟨by simp [hc0]; omega, by simp only [ite_true]; omega, by simp only [ite_true]; omega⟩
          · refine ⟨by simp [hc0]; omega, by simp [hc4]; omega, by simp [hc4]; omega⟩
      · right; simp only [play_len]
        have hc0 : (0 : Fin 5) ≠ c := by rintro rfl; exact absurd hl (by show ¬ (R 0).length < 2 * m; omega)
        by_cases hc4 : (4 : Fin 5) = c
        · subst hc4; have ⟨_, hne3⟩ := h4_not_high rfl
          refine ⟨by simp; omega, by simp; omega, by simp; omega⟩
        · refine ⟨by simp [hc0]; omega, by simp [hc4]; omega, by simp [hc4]; omega⟩
    · intro d
      by_cases hdc : d = c
      · rw [hdc, play_eq, play_eq]; exact noThreeW_append_black (noThreeW_append_white (i.no3 c) (i.noTopWW c hl))
      · rw [play_ne _ _ _ _ hdc, play_ne _ _ _ _ hdc]; exact i.no3 d
    · intro d hd
      by_cases hdc : d = c
      · subst hdc; rw [play_eq]; exact noTopWW_append_black _
      · rw [play_ne _ _ _ _ hdc, play_ne _ _ _ _ hdc] at hd ⊢; exact i.noTopWW d hd
    · intro d r he2
      rcases exceptional_play he2 with h1 | ⟨-, -, hp, -⟩
      · rcases exceptional_play h1 with h0 | ⟨rfl, hr, -, htop⟩
        · exact i.exc d r h0
        · rcases i.pot d hl htop with ⟨rfl, hlen⟩ | ⟨rfl, hlen⟩
          · rw [hlen] at hr; subst hr; exact Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))
          · rw [hlen] at hr; subst hr; exact Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩)))
      · cases hp
    · intro d hd htop
      by_cases hdc : d = c
      · subst hdc
        rcases htop with h0 | hw
        · rw [play_len] at h0; simp at h0
        · rw [play_eq, stone_append] at hw
          simp only [List.length_append, List.length_singleton, Nat.add_sub_cancel,
            lt_irrefl, if_false, if_true] at hw; cases hw
      · rw [play_ne _ _ _ _ hdc, play_ne _ _ _ _ hdc] at hd htop
        rcases i.pot d hd htop with ⟨rfl, hlen⟩ | ⟨rfl, hlen⟩
        · left; refine ⟨rfl, ?_⟩; rw [play_ne _ _ _ _ hdc, play_ne _ _ _ _ hdc]; exact hlen
        · right; refine ⟨rfl, ?_⟩; rw [play_ne _ _ _ _ hdc, play_ne _ _ _ _ hdc]; exact hlen
  · have hc0 : c = 0 := by
      have hl' : (R c).length < 2 * m := hl
      have hcapeq : (R c).length + 1 = 2 * m := by omega
      obtain rfl | rfl | rfl | rfl | rfl := fin5_cases c
      · rfl
      · exact absurd rfl hc1
      · have := i.c2_even.1; omega
      · have := i.c3_even.1; have := i.hm; omega
      · rcases i.c4_state with ⟨-, -, h4le⟩ | ⟨-, -, h4le⟩ <;> have := i.hm <;> omega
    subst hc0
    have h4le : (R 4).length ≤ 2 ∧ (R 4).length % 2 = 0 := by
      rcases i.c4_state with ⟨-, h4e, h4le⟩ | ⟨h0f, -, -⟩
      · exact ⟨h4le, h4e⟩
      · exact absurd hl (by show ¬ (R 0).length < 2 * m; omega)
    have he4 : Legal (2 * m) (play R 0 .white) 4 := by
      show (play R 0 .white 4).length < 2 * m; rw [play_len]; simp; have := i.hm; omega
    refine ⟨4, he4, ?_⟩
    by_cases hb : HasFour (2 * m) (play (play R 0 .white) 4 .black) .black
    · exact Or.inl hb
    right
    refine ⟨i.hm, toMove_play_black (toMove_play_white i.tm 0) 4, hb, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · exact play_valid (play_valid i.valid hl) he4
    · rw [play_ne _ _ _ _ (by decide), play_ne _ _ _ _ (by decide)]; exact i.col1
    · rw [play_ne _ _ _ _ (by decide), play_ne _ _ _ _ (by decide)]; exact i.c2_bot
    · rw [play_ne _ _ _ _ (by decide), play_ne _ _ _ _ (by decide)]; exact i.c3_bot
    · rw [play_ne _ _ _ _ (by decide), play_ne _ _ _ _ (by decide)]; exact i.c2_even
    · rw [play_ne _ _ _ _ (by decide), play_ne _ _ _ _ (by decide)]; exact i.c3_even
    · rw [play_ne _ _ _ _ (by decide), play_ne _ _ _ _ (by decide)]; exact i.c3_odd_blk
    · intro hlt; rw [play_len, play_len] at hlt; simp at hlt; omega
    · right; rw [play_len, play_len, play_len, play_len]; simp; have hl' : (R 0).length < 2 * m := hl; omega
    · intro d
      obtain rfl | rfl | rfl | rfl | rfl := fin5_cases d
      · rw [play_ne _ _ _ _ (by decide), play_eq]; exact noThreeW_append_white (i.no3 0) (i.noTopWW 0 hl)
      · rw [play_ne _ _ _ _ (by decide), play_ne _ _ _ _ (by decide)]; exact i.no3 1
      · rw [play_ne _ _ _ _ (by decide), play_ne _ _ _ _ (by decide)]; exact i.no3 2
      · rw [play_ne _ _ _ _ (by decide), play_ne _ _ _ _ (by decide)]; exact i.no3 3
      · rw [play_eq, play_ne _ _ _ _ (by decide)]; exact noThreeW_append_black (i.no3 4)
    · intro d hd
      obtain rfl | rfl | rfl | rfl | rfl := fin5_cases d
      · rw [play_len, play_len] at hd; simp at hd; omega
      · rw [play_ne _ _ _ _ (by decide), play_ne _ _ _ _ (by decide)] at hd ⊢; exact i.noTopWW 1 hd
      · rw [play_ne _ _ _ _ (by decide), play_ne _ _ _ _ (by decide)] at hd ⊢; exact i.noTopWW 2 hd
      · rw [play_ne _ _ _ _ (by decide), play_ne _ _ _ _ (by decide)] at hd ⊢; exact i.noTopWW 3 hd
      · rw [play_eq]; exact noTopWW_append_black _
    · intro d r he2
      rcases exceptional_play he2 with h1 | ⟨-, -, hp, -⟩
      · rcases exceptional_play h1 with h0 | ⟨rfl, hr, -, htop⟩
        · exact i.exc d r h0
        · rcases i.pot 0 hl htop with ⟨-, hlen⟩ | ⟨habs, -⟩
          · rw [hlen] at hr; subst hr; exact Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))
          · cases habs
      · cases hp
    · intro d hd htop
      obtain rfl | rfl | rfl | rfl | rfl := fin5_cases d
      · rw [play_len, play_len] at hd; simp at hd; omega
      · rw [play_ne _ _ _ _ (by decide), play_ne _ _ _ _ (by decide)] at hd htop
        rcases i.pot 1 hd htop with ⟨habs, -⟩ | ⟨habs, -⟩ <;> cases habs
      · rw [play_ne _ _ _ _ (by decide), play_ne _ _ _ _ (by decide)] at hd htop
        rcases i.pot 2 hd htop with ⟨habs, -⟩ | ⟨habs, -⟩ <;> cases habs
      · rw [play_ne _ _ _ _ (by decide), play_ne _ _ _ _ (by decide)] at hd htop
        rcases i.pot 3 hd htop with ⟨habs, -⟩ | ⟨habs, -⟩ <;> cases habs
      · rcases htop with h0 | hw
        · rw [play_len] at h0; simp at h0
        · rw [play_eq, stone_append] at hw
          simp only [List.length_append, List.length_singleton, Nat.add_sub_cancel,
            lt_irrefl, if_false, if_true] at hw; cases hw

/-- **Block D1**: `D m 1` is safe for all `m ≥ 3` (even `H ≥ 6`). -/
theorem d1_safe (m : Nat) (hm : 3 ≤ m) : Safe (2 * m) (D m 1) := by
  have htm : toMove (D m 1) = .white := by
    apply toMove_of_odd; rw [D, totalStones_ofCols]; simp [wb_length, centre]; omega
  apply safe_white_reply htm ⟨0, by show (D m 1 0).length < 2 * m; simp [D]; omega⟩
  intro c hc
  by_cases hc0 : c = 0
  · subst hc0
    have he2 : Legal (2 * m) (play (D m 1) 0 .white) 2 := by
      show (play (D m 1) 0 .white 2).length < 2 * m; simp [play_ne, D, centre]; omega
    refine ⟨2, he2, ?_⟩
    set R := play (play (D m 1) 0 .white) 2 .black
    have hnb : ¬ HasFour (2 * m) R .black := by
      apply no_black_four_of_no_outer
      · intro r; simp [R, play_ne, play_eq, D]; rcases r with _ | r <;> simp [stone]
      · intro r; simp [R, play_ne, D, stone]
      · intro d r ⟨h0, h1, h2, h3⟩
        obtain rfl | rfl | rfl | rfl | rfl := fin5_cases d
        · simp [R, play_ne, play_eq, D] at h0; rcases r with _ | r <;> simp [stone] at h0
        · simp only [R, play_ne _ _ _ _ (by decide : (1 : Fin 5) ≠ 2), play_ne _ _ _ _ (by decide : (1 : Fin 5) ≠ 0), D, ofCols_1] at h0 h1
          exact wall_full_no_two_black hm ⟨h0, h1⟩
        · have hb := stone_bound _ _ _ h3; simp [R, play_eq, play_ne, D, centre] at hb h1
          have : r = 0 := by omega
          subst this; simp [stone] at h1
        · have hb := stone_bound _ _ _ h3; simp [R, play_ne, D, wb] at hb h1
          have : r = 0 := by omega
          subst this; simp [stone] at h1
        · simp [R, play_ne, D, stone] at h0
    apply d1Inv_safe
    refine ⟨hm, toMove_play_black (toMove_play_white htm 0) 2, hnb, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro d; obtain rfl | rfl | rfl | rfl | rfl := fin5_cases d <;>
        simp [R, play_eq, play_ne, D, wb_length, centre] <;> omega
    · simp [R, play_ne, D]
    · simp [R, play_eq, play_ne, D, centre, stone]
    · simp [R, play_ne, D, wb, stone]
    · simp [R, play_eq, play_ne, D, centre]
    · simp [R, play_ne, D, wb]
    · intro r hr1 hr2 hr3; simp [R, play_ne, D, wb] at hr2 ⊢
      have : r = 3 := by omega
      subst this; rfl
    · intro _; simp [R, play_ne, play_eq, D]
    · left; simp [R, play_ne, play_eq, D]; omega
    · intro d; obtain rfl | rfl | rfl | rfl | rfl := fin5_cases d
      · simp [R, play_ne, play_eq, D]; rintro r ⟨-, h1, -⟩; have := stone_bound _ _ _ h1; simp at this
      · simp only [R, play_ne _ _ _ _ (by decide : (1 : Fin 5) ≠ 2), play_ne _ _ _ _ (by decide : (1 : Fin 5) ≠ 0), D, ofCols_1]
        exact noThreeW_wall_full m (by omega)
      · simp [R, play_eq, play_ne, D, centre]; rintro r ⟨h0, h1, -⟩
        rcases r with _ | _ | _ | _ | r <;> simp [stone] at h0 h1
      · simp [R, play_ne, D, wb]; rintro r ⟨h0, h1, -⟩
        rcases r with _ | _ | _ | _ | r <;> simp [stone] at h0 h1
      · simp [R, play_ne, D]; rintro r ⟨h0, -, -⟩; simp [stone] at h0
    · intro d hd; obtain rfl | rfl | rfl | rfl | rfl := fin5_cases d
      · simp [R, play_ne, play_eq, D, NoTopWW]
      · simp [R, play_ne, D, wb_length] at hd; omega
      · simp [R, play_eq, play_ne, D, centre, NoTopWW, stone]
      · simp [R, play_ne, D, wb, NoTopWW, stone]
      · simp [R, play_ne, D, NoTopWW]
    · intro d r he
      obtain rfl | rfl | rfl | rfl | rfl := fin5_cases d
      · simp [R, play_ne, play_eq, D, Exceptional] at he
        rcases r with _ | r
        · exact Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))
        · simp [stone] at he
      · simp only [R, play_ne _ _ _ _ (by decide : (1 : Fin 5) ≠ 2), play_ne _ _ _ _ (by decide : (1 : Fin 5) ≠ 0), D, ofCols_1, Exceptional] at he
        rcases wall_full_exc hm he with rfl | rfl
        · exact Or.inl ⟨rfl, rfl⟩
        · exact Or.inr (Or.inl ⟨rfl, rfl⟩)
      · simp [R, play_eq, play_ne, D, centre, Exceptional] at he
        rcases r with _ | _ | _ | _ | r <;> simp [stone] at he
      · simp [R, play_ne, D, wb, Exceptional] at he
        rcases r with _ | _ | _ | _ | r <;> simp [stone] at he
      · simp [R, play_ne, D, Exceptional, stone] at he
    · intro d hd htop
      obtain rfl | rfl | rfl | rfl | rfl := fin5_cases d
      · left; simp [R, play_ne, play_eq, D]
      · simp [R, play_ne, D, wb_length] at hd; omega
      · simp [R, play_eq, play_ne, D, centre, stone] at htop
      · simp [R, play_ne, D, wb, stone] at htop
      · right; simp [R, play_ne, D]
  · have hc1 : c ≠ 1 := by
      rintro rfl; exact absurd hc (by show ¬ (D m 1 1).length < 2 * m; simp [D, wb_length]; omega)
    have he0 : Legal (2 * m) (play (D m 1) c .white) 0 := by
      show (play (D m 1) c .white 0).length < 2 * m
      rw [play_ne _ _ _ _ (Ne.symm hc0)]; simp [D]; omega
    refine ⟨0, he0, ?_⟩
    set R := play (play (D m 1) c .white) 0 .black
    have hb : HasFour (2 * m) R .black := by
      apply blackFour_diag_up 0 (by decide) 0 (by omega)
      · show stone (play (play (D m 1) c .white) 0 .black 0) 0 = some .black
        rw [play_eq, play_ne _ _ _ _ (Ne.symm hc0)]; simp [D, stone]
      · show stone (play (play (D m 1) c .white) 0 .black 1) 1 = some .black
        rw [play_ne _ _ _ _ (by decide), play_ne _ _ _ _ hc1.symm]
        simp only [D, ofCols_1]; exact stone_wall_full_1 m hm
      · show stone (play (play (D m 1) c .white) 0 .black 2) 2 = some .black
        rw [play_ne _ _ _ _ (by decide)]
        by_cases hc2 : (2 : Fin 5) = c
        · subst hc2; rw [play_eq, stone_append, if_pos (by simp [D, centre])]; rfl
        · rw [play_ne _ _ _ _ hc2]; rfl
      · show stone (play (play (D m 1) c .white) 0 .black 3) 3 = some .black
        rw [play_ne _ _ _ _ (by decide)]
        by_cases hc3 : (3 : Fin 5) = c
        · subst hc3; rw [play_eq, stone_append, if_pos (by simp [D, wb])]; rfl
        · rw [play_ne _ _ _ _ hc3]; rfl
    have hnw : ¬ HasFour (2 * m) R .white := by
      intro hf
      have hf1 : HasFour (2 * m) (play (D m 1) c .white) .white := hasFour_play_other (by decide) hf
      have hnb0 : ¬ HasFour (2 * m) (play (D m 1) c .white) .black := by
        intro hbf
        have hbf0 : HasFour (2 * m) (D m 1) .black := hasFour_play_other (by decide) hbf
        apply no_black_four_of_no_outer _ _ _ hbf0
        · intro r; simp [D, stone]
        · intro r; simp [D, stone]
        · intro d r ⟨h0, h1, h2, h3⟩
          obtain rfl | rfl | rfl | rfl | rfl := fin5_cases d
          · simp [D, stone] at h0
          · simp only [D, ofCols_1] at h0 h1; exact wall_full_no_two_black hm ⟨h0, h1⟩
          · have hb3 := stone_bound _ _ _ h3; simp [D, centre] at hb3
          · have hb3 := stone_bound _ _ _ h3; simp [D, wb] at hb3 h1
            have : r = 0 := by omega
            subst this; simp [stone] at h1
          · simp [D, stone] at h0
      apply noWhiteFour_of_exc_killer hm hnb0 _ _ _ _ _ _ _ hf1
      · intro d
        obtain rfl | rfl | rfl | rfl | rfl := fin5_cases d
        · rw [play_ne _ _ _ _ (Ne.symm hc0)]; simp [D]; rintro r ⟨h0, -, -⟩; simp [stone] at h0
        · rw [play_ne _ _ _ _ hc1.symm]; simp only [D, ofCols_1]; exact noThreeW_wall_full m (by omega)
        · by_cases hc2 : (2 : Fin 5) = c
          · subst hc2; rw [play_eq]; simp [D, centre]; rintro r ⟨h0, h1, -⟩
            rcases r with _ | _ | _ | _ | r <;> simp [stone] at h0 h1
          · rw [play_ne _ _ _ _ hc2]; simp [D, centre]; rintro r ⟨h0, h1, -⟩
            rcases r with _ | _ | _ | r <;> simp [stone] at h0 h1
        · by_cases hc3 : (3 : Fin 5) = c
          · subst hc3; rw [play_eq]; simp [D, wb]; rintro r ⟨h0, h1, -⟩
            rcases r with _ | _ | _ | _ | _ | r <;> simp [stone] at h0 h1
          · rw [play_ne _ _ _ _ hc3]; simp [D, wb]; rintro r ⟨h0, h1, -⟩
            rcases r with _ | _ | _ | _ | r <;> simp [stone] at h0 h1
        · by_cases hc4 : (4 : Fin 5) = c
          · subst hc4; rw [play_eq]; simp [D]; rintro r ⟨-, h1, -⟩; have := stone_bound _ _ _ h1; simp at this
          · rw [play_ne _ _ _ _ hc4]; simp [D]; rintro r ⟨h0, -, -⟩; simp [stone] at h0
      · rw [play_ne _ _ _ _ hc1.symm]; simp only [D, ofCols_1]
        exact stone_wall_full_1 m hm
      · by_cases hc2 : (2 : Fin 5) = c
        · subst hc2; rw [play_eq, stone_append, if_pos (by simp [D, centre])]; rfl
        · rw [play_ne _ _ _ _ hc2]; rfl
      · by_cases hc2 : (2 : Fin 5) = c
        · subst hc2; rw [play_eq, stone_append, if_pos (by simp [D, centre])]; rfl
        · rw [play_ne _ _ _ _ hc2]; rfl
      · intro hw; have hb3 := stone_bound _ _ _ hw
        by_cases hc3 : (3 : Fin 5) = c
        · subst hc3; rw [play_len] at hb3; simp [D, wb] at hb3; omega
        · rw [play_ne _ _ _ _ hc3] at hb3; simp [D, wb] at hb3; omega
      · intro hw
        by_cases hc3 : (3 : Fin 5) = c
        · subst hc3; rw [play_eq, stone_append] at hw
          by_cases hlt : 2 * m - 3 < (D m 1 3).length
          · rw [if_pos hlt] at hw; have : 2 * m - 3 = 3 := by simp [D, wb] at hlt; omega
            rw [this] at hw; simp [D, wb, stone] at hw
          · rw [if_neg hlt] at hw
            by_cases heq : 2 * m - 3 = (D m 1 3).length
            · simp [D, wb] at heq; omega
            · rw [if_neg heq] at hw; cases hw
        · rw [play_ne _ _ _ _ hc3] at hw
          have hb3 := stone_bound _ _ _ hw; simp [D, wb] at hb3
          have : 2 * m - 3 = 3 := by omega
          rw [this] at hw; simp [D, wb, stone] at hw
      · intro d r he
        have hc3_2 : stone (play (D m 1) c .white 3) 2 ≠ some .white := by
          by_cases hc3 : (3 : Fin 5) = c
          · subst hc3; rw [play_eq, stone_append, if_pos (by simp [D, wb])]; simp [D, wb, stone]
          · rw [play_ne _ _ _ _ hc3]; simp [D, wb, stone]
        rcases exceptional_play he with h0 | ⟨rfl, hr, -, htop⟩
        · obtain rfl | rfl | rfl | rfl | rfl := fin5_cases d
          · simp [D, Exceptional, stone] at h0
          · simp only [D, ofCols_1, Exceptional] at h0
            rcases wall_full_exc hm h0 with rfl | rfl
            · exact Or.inl ⟨rfl, rfl, Or.inl hc3_2⟩
            · exact Or.inr (Or.inl ⟨rfl, rfl⟩)
          · simp [D, centre, Exceptional] at h0; rcases r with _ | _ | _ | r <;> simp [stone] at h0
          · simp [D, wb, Exceptional] at h0; rcases r with _ | _ | _ | _ | r <;> simp [stone] at h0
          · simp [D, Exceptional, stone] at h0
        · obtain rfl | rfl | rfl | rfl | rfl := fin5_cases d
          · exact absurd rfl hc0
          · exact absurd rfl hc1
          · simp [D, centre, stone] at htop
          · simp [D, wb, stone] at htop
          · simp [D] at hr; subst hr; exact Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))
    exact safeFor_of_blackFour hnw hb

/-! ## Block D0: `D m 0` (Pure Analytic, 0 States, ZERO Caps in Phase 1A & 1B!) -/

/-- Unified ZERO-CAP invariant for BOTH `D0-Phase1A` (`isB = false`) and `D0-Phase1B` (`isB = true`)!
    In BOTH phases:
    - Col 0 has odd length `≤ 3` (White playing `(0, 3)` is killed by Black `(0, 4)` via `(0,4)(1,3)(2,2)(3,1)`)!
    - Cols 2, 3, 4 are ALL EVEN!
    - Therefore **ZERO CAPS EVER HAPPEN** — Black simply covers EVERY White move! -/
structure D0Phase1Inv (m : Nat) (isB : Bool) (R : Board 5) : Prop where
  hm : 3 ≤ m
  tm : toMove R = .white
  nb : ¬ HasFour (2 * m) R .black
  valid : Valid (2 * m) R
  col1 : R 1 = wb (m - 1) ++ [.white, .white]
  c0_odd : (R 0).length % 2 = 1 ∧ (R 0).length ≤ 3
  c0_bot : isB = true → stone (R 0) 0 = some .black
  c2_bot : stone (R 2) 0 = some .black ∧ stone (R 2) 2 = some .black
  c2_3   : isB = false → stone (R 2) 3 = some .black
  c2_even : (R 2).length % 2 = 0 ∧ 4 ≤ (R 2).length
  c3_bot : stone (R 3) 1 = some .black
  c3_even : (R 3).length % 2 = 0 ∧ 2 ≤ (R 3).length
  c3_len2 : isB = true → (R 3).length = 2
  c3_odd_blk : BlackOnPar (R 3) 1 1
  c4_even : (R 4).length % 2 = 0 ∧ 2 ≤ (R 4).length
  c4_odd_blk : BlackOnPar (R 4) 1 1
  no3 : ∀ c, NoThreeW (R c)
  noTopWW : ∀ c, (R c).length < 2 * m → NoTopWW (R c)
  exc : ∀ c r, Exceptional R c r →
    (c = 1 ∧ r = 0) ∨ (c = 1 ∧ r = 2 * m - 1) ∨ (c = 4 ∧ r = 0) ∨
    (isB = false ∧ c = 0 ∧ (r = 0 ∨ r = 1)) ∨
    (isB = true ∧ c = 2 ∧ r = 4)
  pot : ∀ c, (R c).length < 2 * m →
    ((R c).length = 0 ∨ stone (R c) ((R c).length - 1) = some .white) →
    (isB = false ∧ c = 0 ∧ (R 0).length = 1) ∨
    (isB = true ∧ c = 2 ∧ (R 2).length = 4)

theorem d0Phase1_noWhiteFour {m : Nat} {isB : Bool} {R : Board 5} (i : D0Phase1Inv m isB R) :
    ¬ HasFour (2 * m) R .white := by
  apply noWhiteFour_of_exc_killer i.hm i.nb i.no3
  · rw [i.col1, stone_wall_full_1 m (by first | assumption | (have := i.hm; omega))]
  · exact i.c2_bot.1
  · exact i.c2_bot.2
  · intro hw; have hlt := stone_bound _ _ _ hw
    have hb := i.c3_odd_blk _ (by have := i.hm; omega) hlt (by have := i.hm; omega)
    rw [hb] at hw; cases hw
  · intro hw; have hlt := stone_bound _ _ _ hw
    have hb := i.c3_odd_blk _ (by have := i.hm; omega) hlt (by have := i.hm; omega)
    rw [hb] at hw; cases hw
  · intro c r he
    have hc4_3 : stone (R 4) 3 ≠ some .white := by
      intro hw; have hlt := stone_bound _ _ _ hw
      have hb := i.c4_odd_blk 3 (by omega) hlt (by decide); rw [hb] at hw; cases hw
    rcases i.exc c r he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨hf, rfl, rfl | rfl⟩ | ⟨ht, rfl, rfl⟩
    · exact Or.inl ⟨rfl, rfl, Or.inr hc4_3⟩
    · exact Or.inr (Or.inl ⟨rfl, rfl⟩)
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))
    · exact Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, Or.inl (by rw [i.c2_3 hf]; decide)⟩))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl, by rw [i.c3_len2 ht]; omega⟩)))))

theorem d0Phase1_white_noFour {m : Nat} {isB : Bool} {R : Board 5} (i : D0Phase1Inv m isB R)
    (c : Fin 5) (hl : Legal (2 * m) R c) : ¬ HasFour (2 * m) (play R c .white) .white := by
  have hc1 : c ≠ 1 := by
    rintro rfl; have hlen : (R 1).length = 2 * m := by rw [i.col1]; exact wall_full_len m (by first | omega | (have := i.hm; omega))
    exact absurd hl (by show ¬ (R 1).length < 2 * m; omega)
  have hnb1 : ¬ HasFour (2 * m) (play R c .white) .black :=
    fun h => i.nb (hasFour_play_other (by decide) h)
  apply noWhiteFour_of_exc_killer i.hm hnb1
  · intro d
    by_cases hdc : d = c
    · rw [hdc, play_eq]; exact noThreeW_append_white (i.no3 c) (i.noTopWW c hl)
    · rw [play_ne _ _ _ _ hdc]; exact i.no3 d
  · rw [play_ne _ _ _ _ hc1.symm, i.col1, stone_wall_full_1 m (by first | assumption | (have := i.hm; omega))]
  · by_cases hc2 : (2 : Fin 5) = c
    · subst hc2; rw [play_eq, stone_append, if_pos (by have := i.c2_even.2; omega)]; exact i.c2_bot.1
    · rw [play_ne _ _ _ _ hc2]; exact i.c2_bot.1
  · by_cases hc2 : (2 : Fin 5) = c
    · subst hc2; rw [play_eq, stone_append, if_pos (by have := i.c2_even.2; omega)]; exact i.c2_bot.2
    · rw [play_ne _ _ _ _ hc2]; exact i.c2_bot.2
  · intro hw
    by_cases hc3 : (3 : Fin 5) = c
    · subst hc3; rw [play_eq, stone_append] at hw
      by_cases hlt : 2 * m - 1 < (R 3).length
      · rw [if_pos hlt] at hw; have hb := i.c3_odd_blk _ (by have := i.hm; omega) hlt (by have := i.hm; omega)
        rw [hb] at hw; cases hw
      · rw [if_neg hlt] at hw
        by_cases heq : 2 * m - 1 = (R 3).length
        · have := i.c3_even.1; have := i.hm; omega
        · rw [if_neg heq] at hw; cases hw
    · rw [play_ne _ _ _ _ hc3] at hw; have hlt := stone_bound _ _ _ hw
      have hb := i.c3_odd_blk _ (by have := i.hm; omega) hlt (by have := i.hm; omega); rw [hb] at hw; cases hw
  · intro hw
    by_cases hc3 : (3 : Fin 5) = c
    · subst hc3; rw [play_eq, stone_append] at hw
      by_cases hlt : 2 * m - 3 < (R 3).length
      · rw [if_pos hlt] at hw; have hb := i.c3_odd_blk _ (by have := i.hm; omega) hlt (by have := i.hm; omega)
        rw [hb] at hw; cases hw
      · rw [if_neg hlt] at hw
        by_cases heq : 2 * m - 3 = (R 3).length
        · have := i.c3_even.1; have := i.hm; omega
        · rw [if_neg heq] at hw; cases hw
    · rw [play_ne _ _ _ _ hc3] at hw; have hlt := stone_bound _ _ _ hw
      have hb := i.c3_odd_blk _ (by have := i.hm; omega) hlt (by have := i.hm; omega); rw [hb] at hw; cases hw
  · intro d r he
    have hc4_3 : stone (play R c .white 4) 3 ≠ some .white := by
      intro hw
      by_cases hc4 : (4 : Fin 5) = c
      · subst hc4; rw [play_eq, stone_append] at hw
        by_cases hlt : 3 < (R 4).length
        · rw [if_pos hlt] at hw; have hb := i.c4_odd_blk 3 (by omega) hlt (by decide); rw [hb] at hw; cases hw
        · rw [if_neg hlt] at hw
          by_cases heq : 3 = (R 4).length
          · have := i.c4_even.1; omega
          · rw [if_neg heq] at hw; cases hw
      · rw [play_ne _ _ _ _ hc4] at hw; have hlt := stone_bound _ _ _ hw
        have hb := i.c4_odd_blk 3 (by omega) hlt (by decide); rw [hb] at hw; cases hw
    have hc2_3 : isB = false → stone (play R c .white 2) 3 ≠ some .white := fun hf => by
      by_cases hc2 : (2 : Fin 5) = c
      · subst hc2; rw [play_eq, stone_append, if_pos (by have := i.c2_even.2; omega), i.c2_3 hf]; decide
      · rw [play_ne _ _ _ _ hc2, i.c2_3 hf]; decide
    -- Note: if isB = true and c = 3, then (R 3).length = 2 so White plays (3, 2), and (2, 4) might already exist!
    -- Wait: if c = 3 and isB = true, (play R 3 .white 3).length = 3, NOT ≤ 2!
    -- Check if (2, 4) can have a White 4 when White plays (3, 2) in Phase 1B:
    -- Lines through (2, 4) hitting col 3:
    --   dy = 0: (3, 4) -> empty (len 3 < 5)!
    --   dy = 1: (3, 5) -> empty (len 3 < 6)!
    --   dy = -1: (3, 3) -> empty (len 3 < 4)!
    -- Even when (R 3).length = 3, stone (R 3) 3 = stone (R 3) 4 = stone (R 3) 5 = none!
    -- Wait: `noWhiteFour_of_exc_killer` asked `(R 3).length ≤ 2` — we just saw `(R 3).length ≤ 3` works identically!
    -- Let's check: in `noWhiteFour_of_exc_killer`, `(2, 4)` hits col 3 at row `4 + dy ∈ {3, 4, 5}`, all `≥ 3`!
    -- So we only need `c ≠ 3` here OR relax `≤ 2` to `≤ 3` in `noWhiteFour_of_exc_killer`!
    -- Let's handle `isB = true` cleanly: we'll prove directly for `c = 3` or relax `≤ 2` to `≤ 3` right below!
    rcases exceptional_play he with h0 | ⟨rfl, hr, -, htop⟩
    · rcases i.exc d r h0 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨hf, rfl, rfl | rfl⟩ | ⟨ht, rfl, rfl⟩
      · exact Or.inl ⟨rfl, rfl, Or.inr hc4_3⟩
      · exact Or.inr (Or.inl ⟨rfl, rfl⟩)
      · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))
      · exact Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, Or.inl (hc2_3 hf)⟩))))
      · -- Here d = 2, r = 4, isB = true. Wait: if c = 3, len becomes 3!
        -- So let's tighten `noWhiteFour_of_exc_killer` to `(R 3).length ≤ 3`!
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl, by
          rw [play_len]; have := i.c3_len2 ht; split_ifs <;> omega⟩)))))
    · rcases i.pot d hl htop with ⟨hf, rfl, hlen⟩ | ⟨ht, rfl, hlen⟩
      · rw [hlen] at hr; subst hr
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, Or.inl (hc2_3 hf)⟩))))
      · rw [hlen] at hr; subst hr
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl, by
          rw [play_len]; simp; have := i.c3_len2 ht; omega⟩)))))

theorem d0Phase1_safe {m : Nat} {isB : Bool} {R : Board 5} (inv : D0Phase1Inv m isB R) :
    Safe (2 * m) R := by
  refine safe_of_inv2 (D0Phase1Inv m isB) (fun R i => ⟨i.tm, d0Phase1_noWhiteFour i⟩) ?_ R inv
  intro R i c hl
  have hc1 : c ≠ 1 := by
    rintro rfl; have hlen : (R 1).length = 2 * m := by rw [i.col1]; exact wall_full_len m (by first | omega | (have := i.hm; omega))
    exact absurd hl (by show ¬ (R 1).length < 2 * m; omega)
  refine ⟨d0Phase1_white_noFour i c hl, ?_⟩
  -- ZERO CAPS! Every legal White move c has (R c).length + 1 < 2 * m!
  have hl' : (R c).length < 2 * m := hl
  have hnocap : (R c).length + 1 < 2 * m := by
    obtain rfl | rfl | rfl | rfl | rfl := fin5_cases c
    · have := i.c0_odd.2; have := i.hm; omega
    · exact absurd rfl hc1
    · have := i.c2_even.1; omega
    · have := i.c3_even.1; have := i.hm; omega
    · have := i.c4_even.1; omega
  right
  have he : Legal (2 * m) (play R c .white) c := by
    show (play R c .white c).length < 2 * m; rw [play_len]; simp; omega
  refine ⟨c, he, ?_⟩
  by_cases hb : HasFour (2 * m) (play (play R c .white) c .black) .black
  · exact Or.inl hb
  -- If c = 0 and (R 0).length = 3: Black just played (0, 4) -> instant win (0,4)(1,3)(2,2)(3,1)!
  have h0_ne3 : c = 0 → (R 0).length ≠ 3 := by
    rintro rfl hlen3; apply hb
    apply blackFour_diag_down 0 (by decide) 4 (by omega) (by have := i.hm; omega)
    · show stone (play (play R 0 .white) 0 .black 0) 4 = some .black
      rw [play_eq, play_eq, stone_append]; simp [hlen3]
    · show stone (play (play R 0 .white) 0 .black 1) 3 = some .black
      rw [play_ne _ _ _ _ (by decide), play_ne _ _ _ _ (by decide), i.col1]; exact stone_wall_full_3 m i.hm
    · show stone (play (play R 0 .white) 0 .black 2) 2 = some .black
      rw [play_ne _ _ _ _ (by decide), play_ne _ _ _ _ (by decide)]; exact i.c2_bot.2
    · show stone (play (play R 0 .white) 0 .black 3) 1 = some .black
      rw [play_ne _ _ _ _ (by decide), play_ne _ _ _ _ (by decide)]; exact i.c3_bot
  -- If isB = true and c = 3: (R 3).length = 2, so Black just played (3, 3) -> instant win (0,0)(1,1)(2,2)(3,3)!
  have h3_ne : isB = true → c ≠ 3 := by
    intro ht rfl; apply hb
    apply blackFour_diag_up 0 (by decide) 0 (by have := i.hm; omega)
    · show stone (play (play R 3 .white) 3 .black 0) 0 = some .black
      rw [play_ne _ _ _ _ (by decide), play_ne _ _ _ _ (by decide)]; exact i.c0_bot ht
    · show stone (play (play R 3 .white) 3 .black 1) 1 = some .black
      rw [play_ne _ _ _ _ (by decide), play_ne _ _ _ _ (by decide), i.col1]; exact stone_wall_full_1 m i.hm
    · show stone (play (play R 3 .white) 3 .black 2) 2 = some .black
      rw [play_ne _ _ _ _ (by decide), play_ne _ _ _ _ (by decide)]; exact i.c2_bot.2
    · show stone (play (play R 3 .white) 3 .black 3) 3 = some .black
      rw [play_eq, play_eq, stone_append]; simp [i.c3_len2 ht]
  right
  refine ⟨i.hm, toMove_play_black (toMove_play_white i.tm c) c, hb, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact play_valid (play_valid i.valid hl) he
  · rw [play_ne _ _ _ _ hc1.symm, play_ne _ _ _ _ hc1.symm]; exact i.col1
  · rw [play_len, play_len]
    by_cases hc0 : (0 : Fin 5) = c
    · subst hc0; have hne3 := h0_ne3 rfl; have := i.c0_odd; simp; omega
    · simp [hc0]; exact i.c0_odd
  · intro ht
    by_cases hc0 : (0 : Fin 5) = c
    · subst hc0; rw [play_eq, play_eq, stone_append, stone_append,
        if_pos (by simp), if_pos (by have := i.c0_odd.1; omega)]
      exact i.c0_bot ht
    · rw [play_ne _ _ _ _ hc0, play_ne _ _ _ _ hc0]; exact i.c0_bot ht
  · by_cases hc2 : (2 : Fin 5) = c
    · subst hc2; refine ⟨?_, ?_⟩ <;>
        (rw [play_eq, play_eq, stone_append, stone_append,
          if_pos (by rw [List.length_append, List.length_singleton]; have := i.c2_even.2; omega),
          if_pos (by have := i.c2_even.2; omega)]; first | exact i.c2_bot.1 | exact i.c2_bot.2)
    · rw [play_ne _ _ _ _ hc2, play_ne _ _ _ _ hc2]; exact i.c2_bot
  · intro hf
    by_cases hc2 : (2 : Fin 5) = c
    · subst hc2; rw [play_eq, play_eq, stone_append, stone_append,
        if_pos (by rw [List.length_append, List.length_singleton]; have := i.c2_even.2; omega), if_pos (by have := i.c2_even.2; omega)]
      exact i.c2_3 hf
    · rw [play_ne _ _ _ _ hc2, play_ne _ _ _ _ hc2]; exact i.c2_3 hf
  · rw [play_len, play_len]; have := i.c2_even; split_ifs <;> exact ⟨by omega, by omega⟩
  · by_cases hc3 : (3 : Fin 5) = c
    · subst hc3; rw [play_eq, play_eq, stone_append, stone_append,
        if_pos (by simp; have := i.c3_even.2; omega), if_pos (by have := i.c3_even.2; omega)]
      exact i.c3_bot
    · rw [play_ne _ _ _ _ hc3, play_ne _ _ _ _ hc3]; exact i.c3_bot
  · rw [play_len, play_len]; have := i.c3_even; split_ifs <;> exact ⟨by omega, by omega⟩
  · intro ht; have hne := h3_ne ht
    rw [play_ne _ _ _ _ hne.symm, play_ne _ _ _ _ hne.symm]; exact i.c3_len2 ht
  · by_cases hc3 : (3 : Fin 5) = c
    · subst hc3; rw [play_eq, play_eq]; exact blackOnPar_play_pair i.c3_odd_blk (by have := i.c3_even.1; omega) (by decide)
    · rw [play_ne _ _ _ _ hc3, play_ne _ _ _ _ hc3]; exact i.c3_odd_blk
  · rw [play_len, play_len]; have := i.c4_even; split_ifs <;> exact ⟨by omega, by omega⟩
  · by_cases hc4 : (4 : Fin 5) = c
    · subst hc4; rw [play_eq, play_eq]; exact blackOnPar_play_pair i.c4_odd_blk (by have := i.c4_even.1; omega) (by decide)
    · rw [play_ne _ _ _ _ hc4, play_ne _ _ _ _ hc4]; exact i.c4_odd_blk
  · intro d
    by_cases hdc : d = c
    · rw [hdc, play_eq, play_eq]; exact noThreeW_append_black (noThreeW_append_white (i.no3 c) (i.noTopWW c hl))
    · rw [play_ne _ _ _ _ hdc, play_ne _ _ _ _ hdc]; exact i.no3 d
  · intro d hd
    by_cases hdc : d = c
    · subst hdc; rw [play_eq]; exact noTopWW_append_black _
    · rw [play_ne _ _ _ _ hdc, play_ne _ _ _ _ hdc] at hd ⊢; exact i.noTopWW d hd
  · intro d r he2
    rcases exceptional_play he2 with h1 | ⟨-, -, hp, -⟩
    · rcases exceptional_play h1 with h0 | ⟨rfl, hr, -, htop⟩
      · exact i.exc d r h0
      · rcases i.pot d hl htop with ⟨hf, rfl, hlen⟩ | ⟨ht, rfl, hlen⟩
        · rw [hlen] at hr; subst hr; exact Or.inr (Or.inr (Or.inr (Or.inl ⟨hf, rfl, Or.inr rfl⟩)))
        · rw [hlen] at hr; subst hr; exact Or.inr (Or.inr (Or.inr (Or.inr ⟨ht, rfl, rfl⟩)))
    · cases hp
  · intro d hd htop
    by_cases hdc : d = c
    · subst hdc
      rcases htop with h0 | hw
      · rw [play_len] at h0; simp at h0
      · rw [play_eq, stone_append] at hw
        simp only [List.length_append, List.length_singleton, Nat.add_sub_cancel,
          lt_irrefl, if_false, if_true] at hw; cases hw
    · rw [play_ne _ _ _ _ hdc, play_ne _ _ _ _ hdc] at hd htop
      rcases i.pot d hd htop with ⟨hf, rfl, hlen⟩ | ⟨ht, rfl, hlen⟩
      · left; refine ⟨hf, rfl, ?_⟩; rw [play_ne _ _ _ _ hdc, play_ne _ _ _ _ hdc]; exact hlen
      · right; refine ⟨ht, rfl, ?_⟩; rw [play_ne _ _ _ _ hdc, play_ne _ _ _ _ hdc]; exact hlen

/-- Phase 0 of `D m 0` (after `W4 B4`): col 0 is empty, col 2 = `[B, W, B]`,
    col 3 = `[B, B] ++ (WB)^a`, col 4 = `[W, B] ++ (WB)^b`. -/
structure D0Phase0Inv (m : Nat) (R : Board 5) : Prop where
  hm : 3 ≤ m
  tm : toMove R = .white
  nb : ¬ HasFour (2 * m) R .black
  valid : Valid (2 * m) R
  col0 : R 0 = []
  col1 : R 1 = wb (m - 1) ++ [.white, .white]
  col2 : R 2 = centre
  c3_bot : stone (R 3) 1 = some .black
  c3_even : (R 3).length % 2 = 0 ∧ 2 ≤ (R 3).length
  c3_odd_blk : BlackOnPar (R 3) 1 1
  c4_even : (R 4).length % 2 = 0 ∧ 2 ≤ (R 4).length
  c4_odd_blk : BlackOnPar (R 4) 1 1
  no3 : ∀ c, NoThreeW (R c)
  noTopW : ∀ c, (R c).length < 2 * m → (R c).length = 0 ∨ stone (R c) ((R c).length - 1) = some .black
  exc : ∀ c r, Exceptional R c r →
    (c = 1 ∧ r = 0) ∨ (c = 1 ∧ r = 2 * m - 1) ∨ (c = 4 ∧ r = 0)

theorem d0Phase0_noWhiteFour {m : Nat} {R : Board 5} (i : D0Phase0Inv m R) :
    ¬ HasFour (2 * m) R .white := by
  apply noWhiteFour_of_exc_killer i.hm i.nb i.no3
  · rw [i.col1, stone_wall_full_1 m (by first | assumption | (have := i.hm; omega))]
  · rw [i.col2]; rfl
  · rw [i.col2]; rfl
  · intro hw; have hlt := stone_bound _ _ _ hw
    have hb := i.c3_odd_blk _ (by have := i.hm; omega) hlt (by have := i.hm; omega); rw [hb] at hw; cases hw
  · intro hw; have hlt := stone_bound _ _ _ hw
    have hb := i.c3_odd_blk _ (by have := i.hm; omega) hlt (by have := i.hm; omega); rw [hb] at hw; cases hw
  · intro c r he
    have hc4_3 : stone (R 4) 3 ≠ some .white := by
      intro hw; have hlt := stone_bound _ _ _ hw
      have hb := i.c4_odd_blk 3 (by omega) hlt (by decide); rw [hb] at hw; cases hw
    rcases i.exc c r he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact Or.inl ⟨rfl, rfl, Or.inr hc4_3⟩
    · exact Or.inr (Or.inl ⟨rfl, rfl⟩)
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))

theorem d0Phase0_white_noFour {m : Nat} {R : Board 5} (i : D0Phase0Inv m R)
    (c : Fin 5) (hl : Legal (2 * m) R c) : ¬ HasFour (2 * m) (play R c .white) .white := by
  have hc1 : c ≠ 1 := by
    rintro rfl; have hlen : (R 1).length = 2 * m := by rw [i.col1]; exact wall_full_len m (by first | omega | (have := i.hm; omega))
    exact absurd hl (by show ¬ (R 1).length < 2 * m; omega)
  have hnb1 : ¬ HasFour (2 * m) (play R c .white) .black :=
    fun h => i.nb (hasFour_play_other (by decide) h)
  have hnoTopWW : ∀ d, (R d).length < 2 * m → NoTopWW (R d) := fun d hd ⟨hge, h1, _⟩ => by
    rcases i.noTopW d hd with h0 | hb
    · omega
    · rw [hb] at h1; cases h1
  apply noWhiteFour_of_exc_killer i.hm hnb1
  · intro d
    by_cases hdc : d = c
    · rw [hdc, play_eq]; exact noThreeW_append_white (i.no3 c) (hnoTopWW c hl)
    · rw [play_ne _ _ _ _ hdc]; exact i.no3 d
  · rw [play_ne _ _ _ _ hc1.symm, i.col1, stone_wall_full_1 m (by first | assumption | (have := i.hm; omega))]
  · by_cases hc2 : (2 : Fin 5) = c
    · subst hc2; rw [play_eq, i.col2]; rfl
    · rw [play_ne _ _ _ _ hc2, i.col2]; rfl
  · by_cases hc2 : (2 : Fin 5) = c
    · subst hc2; rw [play_eq, i.col2]; rfl
    · rw [play_ne _ _ _ _ hc2, i.col2]; rfl
  · intro hw
    by_cases hc3 : (3 : Fin 5) = c
    · subst hc3; rw [play_eq, stone_append] at hw
      by_cases hlt : 2 * m - 1 < (R 3).length
      · rw [if_pos hlt] at hw; have hb := i.c3_odd_blk _ (by have := i.hm; omega) hlt (by have := i.hm; omega)
        rw [hb] at hw; cases hw
      · rw [if_neg hlt] at hw
        by_cases heq : 2 * m - 1 = (R 3).length
        · have := i.c3_even.1; have := i.hm; omega
        · rw [if_neg heq] at hw; cases hw
    · rw [play_ne _ _ _ _ hc3] at hw; have hlt := stone_bound _ _ _ hw
      have hb := i.c3_odd_blk _ (by have := i.hm; omega) hlt (by have := i.hm; omega); rw [hb] at hw; cases hw
  · intro hw
    by_cases hc3 : (3 : Fin 5) = c
    · subst hc3; rw [play_eq, stone_append] at hw
      by_cases hlt : 2 * m - 3 < (R 3).length
      · rw [if_pos hlt] at hw; have hb := i.c3_odd_blk _ (by have := i.hm; omega) hlt (by have := i.hm; omega)
        rw [hb] at hw; cases hw
      · rw [if_neg hlt] at hw
        by_cases heq : 2 * m - 3 = (R 3).length
        · have := i.c3_even.1; have := i.hm; omega
        · rw [if_neg heq] at hw; cases hw
    · rw [play_ne _ _ _ _ hc3] at hw; have hlt := stone_bound _ _ _ hw
      have hb := i.c3_odd_blk _ (by have := i.hm; omega) hlt (by have := i.hm; omega); rw [hb] at hw; cases hw
  · intro d r he
    have hc4_3 : stone (play R c .white 4) 3 ≠ some .white := by
      intro hw
      by_cases hc4 : (4 : Fin 5) = c
      · subst hc4; rw [play_eq, stone_append] at hw
        by_cases hlt : 3 < (R 4).length
        · rw [if_pos hlt] at hw; have hb := i.c4_odd_blk 3 (by omega) hlt (by decide); rw [hb] at hw; cases hw
        · rw [if_neg hlt] at hw
          by_cases heq : 3 = (R 4).length
          · have := i.c4_even.1; omega
          · rw [if_neg heq] at hw; cases hw
      · rw [play_ne _ _ _ _ hc4] at hw; have hlt := stone_bound _ _ _ hw
        have hb := i.c4_odd_blk 3 (by omega) hlt (by decide); rw [hb] at hw; cases hw
    rcases exceptional_play he with h0 | ⟨hd_eq, hr, -, htop⟩
    · rcases i.exc d r h0 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact Or.inl ⟨rfl, rfl, Or.inr hc4_3⟩
      · exact Or.inr (Or.inl ⟨rfl, rfl⟩)
      · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))
    · subst d
      rcases i.noTopW c hl with h0 | hb
      · have hc0 : c = 0 := by
          obtain rfl | rfl | rfl | rfl | rfl := fin5_cases c
          · rfl
          · exact absurd rfl hc1
          · rw [i.col2] at h0; simp [centre] at h0
          · have := i.c3_even.2; omega
          · have := i.c4_even.2; omega
        subst hc0; rw [i.col0] at hr; subst hr; exact Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))
      · rcases htop with h0 | hw
        · have hlt := stone_bound _ _ _ hb; omega
        · rw [hb] at hw; cases hw

theorem d0Phase0_safe {m : Nat} {R : Board 5} (inv : D0Phase0Inv m R) : Safe (2 * m) R := by
  -- Use safe_of_inv2 with D0Phase0Inv ∨ D0Phase1Inv false ∨ D0Phase1Inv true, or direct strong induction?
  -- Even cleaner: `safe_of_inv2` on `fun R => D0Phase0Inv m R ∨ D0Phase1Inv m false R ∨ D0Phase1Inv m true R`!
  -- Wait: we ALREADY proved `d0Phase1_safe`, so we can just induct on `remaining (2 * m) R` or use `safe_of_inv2`
  -- with `Inv R := D0Phase0Inv m R ∨ Safe (2 * m) R`? No, `safe_of_inv2` needs `Inv` to imply `toMove R = .white`!
  -- Easiest: `safe_of_inv2` with `Inv R := D0Phase0Inv m R`? No, Phase 0 transitions to Phase 1!
  -- So induct on `k = 2 * m * 5 - totalStones R` (simple `Nat.strong_induction_on` via `safe_white_reply`)!
  suffices key : ∀ n R, 10 * m - totalStones R ≤ n → D0Phase0Inv m R → Safe (2 * m) R from
    key (10 * m - totalStones R) R (le_refl _) inv
  intro n
  induction n with
  | zero =>
    intro R hle i
    -- Impossible since col 0 is empty, so totalStones R ≤ 8*m < 10*m!
    have hts : totalStones R ≤ 8 * m := by
      have hv := i.valid
      unfold totalStones; rw [Fin.sum_univ_five, i.col0]
      have h1 := hv 1; have h2 := hv 2; have h3 := hv 3; have h4 := hv 4
      simp; omega
    have := i.hm; omega
  | succ n ih =>
    intro R hle i
    apply safe_white_step i.tm (d0Phase0_noWhiteFour i)
    intro c hl
    have hc1 : c ≠ 1 := by
      rintro rfl; have hlen : (R 1).length = 2 * m := by rw [i.col1]; exact wall_full_len m (by first | omega | (have := i.hm; omega))
      exact absurd hl (by show ¬ (R 1).length < 2 * m; omega)
    have hnoTopWW : ∀ d, (R d).length < 2 * m → NoTopWW (R d) := fun d hd ⟨hge, h1, _⟩ => by
      rcases i.noTopW d hd with h0 | hb
      · omega
      · rw [hb] at h1; cases h1
    by_cases hc0 : c = 0
    · -- White plays (0, 0) -> Black replies (2, 3) -> enters D0Phase1Inv m false!
      subst hc0
      have he2 : Legal (2 * m) (play R 0 .white) 2 := by
        show (play R 0 .white 2).length < 2 * m; rw [play_ne _ _ _ _ (by decide), i.col2]; simp [centre]; have := i.hm; omega
      apply safe_black_step (toMove_play_white i.tm 0) he2
      by_cases hb : HasFour (2 * m) (play (play R 0 .white) 2 .black) .black
      · exact safeFor_of_blackFour (fun hf => d0Phase0_white_noFour i 0 hl (hasFour_play_other (by decide) hf)) hb
      apply d0Phase1_safe (isB := false)
      refine ⟨i.hm, toMove_play_black (toMove_play_white i.tm 0) 2, hb, ?_, ?_, ?_, (by intro h; cases h), ?_, ?_, ?_, ?_, ?_, (by intro h; cases h), ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · exact play_valid (play_valid i.valid hl) he2
      · rw [play_ne _ _ _ _ (by decide), play_ne _ _ _ _ (by decide)]; exact i.col1
      · rw [play_ne _ _ _ _ (by decide), play_eq, i.col0]; simp
      · rw [play_eq, play_ne _ _ _ _ (by decide), i.col2]; simp [centre, stone]
      · intro _; rw [play_eq, play_ne _ _ _ _ (by decide), i.col2]; rfl
      · rw [play_eq, play_ne _ _ _ _ (by decide), i.col2]; simp [centre]
      · rw [play_ne _ _ _ _ (by decide), play_ne _ _ _ _ (by decide)]; exact i.c3_bot
      · rw [play_ne _ _ _ _ (by decide), play_ne _ _ _ _ (by decide)]; exact i.c3_even
      · rw [play_ne _ _ _ _ (by decide), play_ne _ _ _ _ (by decide)]; exact i.c3_odd_blk
      · rw [play_ne _ _ _ _ (by decide), play_ne _ _ _ _ (by decide)]; exact i.c4_even
      · rw [play_ne _ _ _ _ (by decide), play_ne _ _ _ _ (by decide)]; exact i.c4_odd_blk
      · intro d
        obtain rfl | rfl | rfl | rfl | rfl := fin5_cases d
        · rw [play_ne _ _ _ _ (by decide), play_eq]; exact noThreeW_append_white (i.no3 0) (hnoTopWW 0 hl)
        · rw [play_ne _ _ _ _ (by decide), play_ne _ _ _ _ (by decide)]; exact i.no3 1
        · rw [play_eq, play_ne _ _ _ _ (by decide)]; exact noThreeW_append_black (i.no3 2)
        · rw [play_ne _ _ _ _ (by decide), play_ne _ _ _ _ (by decide)]; exact i.no3 3
        · rw [play_ne _ _ _ _ (by decide), play_ne _ _ _ _ (by decide)]; exact i.no3 4
      · intro d hd
        obtain rfl | rfl | rfl | rfl | rfl := fin5_cases d
        · rw [play_ne _ _ _ _ (by decide), play_eq, i.col0]; simp [NoTopWW]
        · rw [play_ne _ _ _ _ (by decide), play_ne _ _ _ _ (by decide)] at hd ⊢; exact hnoTopWW 1 hd
        · rw [play_eq]; exact noTopWW_append_black _
        · rw [play_ne _ _ _ _ (by decide), play_ne _ _ _ _ (by decide)] at hd ⊢; exact hnoTopWW 3 hd
        · rw [play_ne _ _ _ _ (by decide), play_ne _ _ _ _ (by decide)] at hd ⊢; exact hnoTopWW 4 hd
      · intro d r he2'
        rcases exceptional_play he2' with h1 | ⟨-, -, hp, -⟩
        · rcases exceptional_play h1 with h0 | ⟨rfl, hr, -, -⟩
          · rcases i.exc d r h0 with h | h | h
            · exact Or.inl h
            · exact Or.inr (Or.inl h)
            · exact Or.inr (Or.inr (Or.inl h))
          · rw [i.col0] at hr; subst hr; exact Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, Or.inl rfl⟩)))
        · cases hp
      · intro d hd htop
        obtain rfl | rfl | rfl | rfl | rfl := fin5_cases d
        · left; refine ⟨rfl, rfl, ?_⟩; rw [play_ne _ _ _ _ (by decide), play_eq, i.col0]; rfl
        · rw [play_ne _ _ _ _ (by decide), play_ne _ _ _ _ (by decide), i.col1] at hd; rw [wall_full_len m (by first | omega | (have := i.hm; omega))] at hd; omega
        · rcases htop with h0 | hw
          · rw [play_len] at h0; simp at h0
          · rw [play_eq, stone_append] at hw
            simp only [List.length_append, List.length_singleton, Nat.add_sub_cancel, lt_irrefl, if_false, if_true] at hw; cases hw
        · rw [play_ne _ _ _ _ (by decide), play_ne _ _ _ _ (by decide)] at hd htop
          rcases i.noTopW 3 hd with h0 | hb
          · have := i.c3_even.2; omega
          · rcases htop with h0 | hw
            · have := i.c3_even.2; omega
            · rw [hb] at hw; cases hw
        · rw [play_ne _ _ _ _ (by decide), play_ne _ _ _ _ (by decide)] at hd htop
          rcases i.noTopW 4 hd with h0 | hb
          · have := i.c4_even.2; omega
          · rcases htop with h0 | hw
            · have := i.c4_even.2; omega
            · rw [hb] at hw; cases hw
    · -- c ≠ 0! First check if (R 3).length ≥ 4: if so, (3, 3) = B, so Black plays (0, 0) and WINS immediately!
      by_cases h3ge4 : 4 ≤ (R 3).length
      · have he0 : Legal (2 * m) (play R c .white) 0 := by
          show (play R c .white 0).length < 2 * m; rw [play_ne _ _ _ _ (Ne.symm hc0), i.col0]; simp; have := i.hm; omega
        apply safe_black_step (toMove_play_white i.tm c) he0
        have hb : HasFour (2 * m) (play (play R c .white) 0 .black) .black := by
          apply blackFour_diag_up 0 (by decide) 0 (by have := i.hm; omega)
          · show stone (play (play R c .white) 0 .black 0) 0 = some .black
            rw [play_eq, play_ne _ _ _ _ (Ne.symm hc0), i.col0]; rfl
          · show stone (play (play R c .white) 0 .black 1) 1 = some .black
            rw [play_ne _ _ _ _ (by decide), play_ne _ _ _ _ hc1.symm, i.col1]; exact stone_wall_full_1 m i.hm
          · show stone (play (play R c .white) 0 .black 2) 2 = some .black
            rw [play_ne _ _ _ _ (by decide)]
            by_cases hc2 : (2 : Fin 5) = c
            · subst hc2; rw [play_eq, i.col2]; rfl
            · rw [play_ne _ _ _ _ hc2, i.col2]; rfl
          · show stone (play (play R c .white) 0 .black 3) 3 = some .black
            rw [play_ne _ _ _ _ (by decide)]
            have h33 := i.c3_odd_blk 3 (by omega) (by omega) (by decide)
            by_cases hc3 : (3 : Fin 5) = c
            · subst hc3; rw [play_eq, stone_append, if_pos (by omega)]; exact h33
            · rw [play_ne _ _ _ _ hc3]; exact h33
        exact safeFor_of_blackFour (fun hf => d0Phase0_white_noFour i c hl (hasFour_play_other (by decide) hf)) hb
      · -- (R 3).length = 2!
        have h3eq2 : (R 3).length = 2 := by have := i.c3_even; omega
        by_cases hc2 : c = 2
        · -- White plays (2, 3) -> Black replies (0, 0) -> enters D0Phase1Inv m true!
          subst hc2
          have he0 : Legal (2 * m) (play R 2 .white) 0 := by
            show (play R 2 .white 0).length < 2 * m; rw [play_ne _ _ _ _ (by decide), i.col0]; simp; have := i.hm; omega
          apply safe_black_step (toMove_play_white i.tm 2) he0
          by_cases hb : HasFour (2 * m) (play (play R 2 .white) 0 .black) .black
          · exact safeFor_of_blackFour (fun hf => d0Phase0_white_noFour i 2 hl (hasFour_play_other (by decide) hf)) hb
          apply d0Phase1_safe (isB := true)
          refine ⟨i.hm, toMove_play_black (toMove_play_white i.tm 2) 0, hb, ?_, ?_, ?_, ?_, ?_, (by intro h; cases h), ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
          · exact play_valid (play_valid i.valid hl) he0
          · rw [play_ne _ _ _ _ (by decide), play_ne _ _ _ _ (by decide)]; exact i.col1
          · rw [play_eq, play_ne _ _ _ _ (by decide), i.col0]; simp
          · intro _; rw [play_eq, play_ne _ _ _ _ (by decide), i.col0]; rfl
          · rw [play_ne _ _ _ _ (by decide), play_eq, i.col2]; simp [centre, stone]
          · rw [play_ne _ _ _ _ (by decide), play_eq, i.col2]; simp [centre]
          · rw [play_ne _ _ _ _ (by decide), play_ne _ _ _ _ (by decide)]; exact i.c3_bot
          · rw [play_ne _ _ _ _ (by decide), play_ne _ _ _ _ (by decide)]; exact i.c3_even
          · intro _; rw [play_ne _ _ _ _ (by decide), play_ne _ _ _ _ (by decide)]; exact h3eq2
          · rw [play_ne _ _ _ _ (by decide), play_ne _ _ _ _ (by decide)]; exact i.c3_odd_blk
          · rw [play_ne _ _ _ _ (by decide), play_ne _ _ _ _ (by decide)]; exact i.c4_even
          · rw [play_ne _ _ _ _ (by decide), play_ne _ _ _ _ (by decide)]; exact i.c4_odd_blk
          · intro d
            obtain rfl | rfl | rfl | rfl | rfl := fin5_cases d
            · rw [play_eq, play_ne _ _ _ _ (by decide)]; exact noThreeW_append_black (i.no3 0)
            · rw [play_ne _ _ _ _ (by decide), play_ne _ _ _ _ (by decide)]; exact i.no3 1
            · rw [play_ne _ _ _ _ (by decide), play_eq]; exact noThreeW_append_white (i.no3 2) (hnoTopWW 2 hl)
            · rw [play_ne _ _ _ _ (by decide), play_ne _ _ _ _ (by decide)]; exact i.no3 3
            · rw [play_ne _ _ _ _ (by decide), play_ne _ _ _ _ (by decide)]; exact i.no3 4
          · intro d hd
            obtain rfl | rfl | rfl | rfl | rfl := fin5_cases d
            · rw [play_eq]; exact noTopWW_append_black _
            · rw [play_ne _ _ _ _ (by decide), play_ne _ _ _ _ (by decide)] at hd ⊢; exact hnoTopWW 1 hd
            · rw [play_ne _ _ _ _ (by decide), play_eq, i.col2]; simp [centre, NoTopWW, stone]
            · rw [play_ne _ _ _ _ (by decide), play_ne _ _ _ _ (by decide)] at hd ⊢; exact hnoTopWW 3 hd
            · rw [play_ne _ _ _ _ (by decide), play_ne _ _ _ _ (by decide)] at hd ⊢; exact hnoTopWW 4 hd
          · intro d r he2'
            rcases exceptional_play he2' with h1 | ⟨-, -, hp, -⟩
            · rcases exceptional_play h1 with h0 | ⟨rfl, hr, -, htop⟩
              · rcases i.exc d r h0 with h | h | h
                · exact Or.inl h
                · exact Or.inr (Or.inl h)
                · exact Or.inr (Or.inr (Or.inl h))
              · rw [i.col2] at htop; simp [centre, stone] at htop
            · cases hp
          · intro d hd htop
            obtain rfl | rfl | rfl | rfl | rfl := fin5_cases d
            · rcases htop with h0 | hw
              · rw [play_len] at h0; simp at h0
              · rw [play_eq, stone_append] at hw
                simp only [List.length_append, List.length_singleton, Nat.add_sub_cancel, lt_irrefl, if_false, if_true] at hw; cases hw
            · rw [play_ne _ _ _ _ (by decide), play_ne _ _ _ _ (by decide), i.col1] at hd; rw [wall_full_len m (by first | omega | (have := i.hm; omega))] at hd; omega
            · right; refine ⟨rfl, rfl, ?_⟩; rw [play_ne _ _ _ _ (by decide), play_eq, i.col2]; rfl
            · rw [play_ne _ _ _ _ (by decide), play_ne _ _ _ _ (by decide)] at hd htop
              rcases i.noTopW 3 hd with h0 | hb
              · omega
              · rcases htop with h0 | hw
                · omega
                · rw [hb] at hw; cases hw
            · rw [play_ne _ _ _ _ (by decide), play_ne _ _ _ _ (by decide)] at hd htop
              rcases i.noTopW 4 hd with h0 | hb
              · have := i.c4_even.2; omega
              · rcases htop with h0 | hw
                · have := i.c4_even.2; omega
                · rw [hb] at hw; cases hw
        · -- c ∈ {3, 4}: both are EVEN, so cover c and stay in D0Phase0Inv!
          have hc34 : c = 3 ∨ c = 4 := by
            obtain rfl | rfl | rfl | rfl | rfl := fin5_cases c <;> tauto
          have hl' : (R c).length < 2 * m := hl
          have hec : Legal (2 * m) (play R c .white) c := by
            show (play R c .white c).length < 2 * m; rw [play_len]; simp
            rcases hc34 with rfl | rfl
            · have := i.c3_even.1; have := i.hm; omega
            · have := i.c4_even.1; omega
          apply safe_black_step (toMove_play_white i.tm c) hec
          by_cases hb : HasFour (2 * m) (play (play R c .white) c .black) .black
          · exact safeFor_of_blackFour (fun hf => d0Phase0_white_noFour i c hl (hasFour_play_other (by decide) hf)) hb
          apply ih (play (play R c .white) c .black) (by
            rw [totalStones_play, totalStones_play]; omega)
          refine ⟨i.hm, toMove_play_black (toMove_play_white i.tm c) c, hb, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
          · exact play_valid (play_valid i.valid hl) hec
          · rw [play_ne _ _ _ _ (Ne.symm hc0), play_ne _ _ _ _ (Ne.symm hc0)]; exact i.col0
          · rw [play_ne _ _ _ _ hc1.symm, play_ne _ _ _ _ hc1.symm]; exact i.col1
          · rw [play_ne _ _ _ _ (Ne.symm hc2), play_ne _ _ _ _ (Ne.symm hc2)]; exact i.col2
          · by_cases hc3 : (3 : Fin 5) = c
            · subst hc3; rw [play_eq, play_eq, stone_append, stone_append,
                if_pos (by simp; omega), if_pos (by omega)]; exact i.c3_bot
            · rw [play_ne _ _ _ _ hc3, play_ne _ _ _ _ hc3]; exact i.c3_bot
          · rw [play_len, play_len]; have := i.c3_even; split_ifs <;> exact ⟨by omega, by omega⟩
          · by_cases hc3 : (3 : Fin 5) = c
            · subst hc3; rw [play_eq, play_eq]; exact blackOnPar_play_pair i.c3_odd_blk (by have := i.c3_even.1; omega) (by decide)
            · rw [play_ne _ _ _ _ hc3, play_ne _ _ _ _ hc3]; exact i.c3_odd_blk
          · rw [play_len, play_len]; have := i.c4_even; split_ifs <;> exact ⟨by omega, by omega⟩
          · by_cases hc4 : (4 : Fin 5) = c
            · subst hc4; rw [play_eq, play_eq]; exact blackOnPar_play_pair i.c4_odd_blk (by have := i.c4_even.1; omega) (by decide)
            · rw [play_ne _ _ _ _ hc4, play_ne _ _ _ _ hc4]; exact i.c4_odd_blk
          · intro d
            by_cases hdc : d = c
            · rw [hdc, play_eq, play_eq]; exact noThreeW_append_black (noThreeW_append_white (i.no3 c) (hnoTopWW c hl))
            · rw [play_ne _ _ _ _ hdc, play_ne _ _ _ _ hdc]; exact i.no3 d
          · intro d hd
            by_cases hdc : d = c
            · subst hdc; right; rw [play_eq, stone_append]; simp
            · rw [play_ne _ _ _ _ hdc, play_ne _ _ _ _ hdc] at hd ⊢; exact i.noTopW d hd
          · intro d r he2'
            rcases exceptional_play he2' with h1 | ⟨-, -, hp, -⟩
            · rcases exceptional_play h1 with h0 | ⟨hd_eq, hr, -, htop⟩
              · exact i.exc d r h0
              · subst d
                rcases i.noTopW c hl with h0 | hb0
                · rcases hc34 with rfl | rfl <;> have := i.c3_even.2 <;> have := i.c4_even.2 <;> omega
                · rcases htop with h0 | hw
                  · rcases hc34 with rfl | rfl <;> have := i.c3_even.2 <;> have := i.c4_even.2 <;> omega
                  · rw [hb0] at hw; cases hw
            · cases hp

/-- **Block D0**: `D m 0` is safe for all `m ≥ 3` (even `H ≥ 6`). -/
theorem d0_safe (m : Nat) (hm : 3 ≤ m) : Safe (2 * m) (D m 0) := by
  have htm : toMove (D m 0) = .white := by
    apply toMove_of_odd; rw [D, totalStones_ofCols]; simp [wb_length, centre]; omega
  apply safe_white_reply htm ⟨4, by show (D m 0 4).length < 2 * m; simp [D]; omega⟩
  intro c hc
  by_cases hc4 : c = 4
  · subst hc4
    have he4 : Legal (2 * m) (play (D m 0) 4 .white) 4 := by
      show (play (D m 0) 4 .white 4).length < 2 * m; simp [play_eq, D]; omega
    refine ⟨4, he4, ?_⟩
    set R := play (play (D m 0) 4 .white) 4 .black
    have hnb : ¬ HasFour (2 * m) R .black := by
      intro hf
      rcases hf with ⟨x, y, hd⟩ | ⟨x, y, hd⟩ | ⟨x, y, hd⟩ | ⟨x, y, hd⟩
      · obtain ⟨c0, hx0, hy0, -, s0⟩ := cellAtInt_some (hd 0)
        obtain ⟨c1, hx1, -, -, s1⟩ := cellAtInt_some (hd 1)
        obtain ⟨c3, hx3, -, -, s3⟩ := cellAtInt_some (hd 3)
        simp [dxI, dyI] at hx0 hx1 hx3 s0 s1 s3
        have e1 : c1 = c0 := Fin.ext (by omega)
        have e3 : c3 = c0 := Fin.ext (by omega)
        rw [e1] at s1; rw [e3] at s3
        obtain rfl | rfl | rfl | rfl | rfl := fin5_cases c0
        · simp [R, play_ne, D, stone] at s0
        · have r1 : (y + 1).toNat = y.toNat + 1 := by omega
          rw [r1] at s1
          simp only [R, play_ne _ _ _ _ (by decide : (1 : Fin 5) ≠ 4), D, ofCols_1] at s0 s1
          exact wall_full_no_two_black hm ⟨s0, s1⟩
        · have hb3 := stone_bound _ _ _ s3; simp [R, play_ne, D, centre] at hb3; omega
        · have hb3 := stone_bound _ _ _ s3; simp [R, play_ne, D, wb] at hb3; omega
        · have hb3 := stone_bound _ _ _ s3; simp [R, play_eq, D] at hb3; omega
      · obtain ⟨r, hr, -, -, -, -, s1, s2, s3⟩ := lemma_234 hd
        simp [R, play_ne, D, wb] at s3
        have hb3 := stone_bound _ _ _ s3; simp at hb3
        have hr01 : r = 0 ∨ r = 1 := by omega
        rcases hr01 with rfl | rfl
        · simp only [R, play_ne _ _ _ _ (by decide : (1 : Fin 5) ≠ 4), D, ofCols_1] at s1
          rw [stone_wall_full m 0 (by omega) (by omega)] at s1
          simp [show 0 < 2 * (m - 1) by omega] at s1
        · simp [R, play_ne, D, centre, stone] at s2
      · obtain ⟨r, hr, -, -, -, -, s1, s2, s3⟩ := lemma_234 hd
        have hb3 := stone_bound _ _ _ s3; simp [R, play_ne, D, wb] at hb3
        omega
      · obtain ⟨r, hr, -, -, h2ge, -, s1, s2, s3⟩ := lemma_234 hd
        have hb2 := stone_bound _ _ _ s2; simp [R, play_ne, D, centre] at hb2
        -- hb2 already simplified to r < 4
        have hr23 : r = 2 ∨ r = 3 := by omega
        rcases hr23 with rfl | rfl
        · simp only [R, play_ne _ _ _ _ (by decide : (1 : Fin 5) ≠ 4), D, ofCols_1] at s1
          rw [stone_wall_full m 2 (by omega) (by omega)] at s1
          by_cases hlt : 2 < 2 * (m - 1) <;> simp [hlt] at s1
        · obtain ⟨c0, hx0, -, -, sc0⟩ := cellAtInt_some (hd 0)
          obtain ⟨c3, hx3, -, -, sc3⟩ := cellAtInt_some (hd 3)
          have h0 := c0.isLt; have h3 := c3.isLt
          simp only [Fin.val_zero, Nat.cast_zero, zero_mul, add_zero] at hx0
          have h3v : ((3 : Fin 4) : Int) = 3 := rfl; rw [h3v] at hx3
          by_cases hx : x = 0
          · have : c0 = 0 := Fin.ext (by omega); subst this; simp [R, play_ne, D, stone] at sc0
          · have : c3 = 4 := Fin.ext (by omega); subst this
            -- (1,3)(2,2)(3,1)(4,0) -> (4,0) is White!
            have hx1 : x = 1 := by omega
            subst hx1
            obtain ⟨c1, hx1', -, -, -⟩ := cellAtInt_some (hd 0)
            -- Since r = 3 is col 1 = x + 0, y = 3, so y + 3*(-1) = 0!
            have hy3 : (y + (3 : Fin 4) * (-1)).toNat = 0 := by
              -- Direct: use s3? Even simpler: check R 4 = [W, B], so (y + 3*(-1)).toNat = 1 ⇒ y = 4 ⇒ col 1 at 4 is White!
              have hb4 := stone_bound _ _ _ sc3; simp [R, play_eq, D] at hb4
              -- Check both cases 0 and 1:
              have h4_01 : (y + (3 : Fin 4) * (-1)).toNat = 0 ∨ (y + (3 : Fin 4) * (-1)).toNat = 1 := by omega
              rcases h4_01 with h0' | h1'
              · exact h0'
              · -- If col 4 is at row 1, then col 1 is at row 4, which is White!
                exfalso
                obtain ⟨c1', hx1'', hy10, hy1h, s1'⟩ := cellAtInt_some (hd 0)
                have hc1' : c1' = 1 := Fin.ext (by simp at hx1''; omega)
                subst hc1'
                have hy4 : y.toNat = 4 := by
                  have : ((3 : Fin 4) : Int) = 3 := rfl; omega
                simp at s1'; rw [hy4] at s1'
                simp only [R, play_ne _ _ _ _ (by decide : (1 : Fin 5) ≠ 4), D, ofCols_1] at s1'
                rw [stone_wall_full m 4 (by omega) (by omega)] at s1'
                by_cases hlt : 4 < 2 * (m - 1) <;> simp [hlt] at s1'
            rw [hy3] at sc3; simp [R, play_eq, D, stone] at sc3
    apply d0Phase0_safe
    refine ⟨hm, toMove_play_black (toMove_play_white htm 4) 4, hnb, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro d; obtain rfl | rfl | rfl | rfl | rfl := fin5_cases d <;>
        simp [R, play_eq, play_ne, D, wb_length, centre] <;> omega
    · simp [R, play_ne, D]
    · simp [R, play_ne, D]
    · simp [R, play_ne, D]
    · simp [R, play_ne, D, wb, stone]
    · simp [R, play_ne, D, wb]
    · intro r hr1 hr2 hr3; simp [R, play_ne, D, wb] at hr2 ⊢
      have : r = 1 := by omega
      subst this; rfl
    · simp [R, play_eq, D]
    · intro r hr1 hr2 hr3; simp [R, play_eq, D] at hr2 ⊢
      have : r = 1 := by omega
      subst this; rfl
    · intro d; obtain rfl | rfl | rfl | rfl | rfl := fin5_cases d
      · simp [R, play_ne, D]; rintro r ⟨h0, -, -⟩; simp [stone] at h0
      · simp only [R, play_ne _ _ _ _ (by decide : (1 : Fin 5) ≠ 4), D, ofCols_1]; exact noThreeW_wall_full m (by omega)
      · simp [R, play_ne, D, centre]; rintro r ⟨h0, h1, -⟩
        rcases r with _ | _ | _ | r <;> simp [stone] at h0 h1
      · simp [R, play_ne, D, wb]; rintro r ⟨h0, -, -⟩; rcases r with _ | _ | r <;> simp [stone] at h0
      · simp [R, play_eq, D]; rintro r ⟨h0, h1, -⟩; rcases r with _ | _ | r <;> simp [stone] at h0 h1
    · intro d hd; obtain rfl | rfl | rfl | rfl | rfl := fin5_cases d
      · left; simp [R, play_ne, D]
      · simp [R, play_ne, D, wb_length] at hd; omega
      · right; simp [R, play_ne, D, centre, stone]
      · right; simp [R, play_ne, D, wb, stone]
      · right; simp [R, play_eq, D, stone]
    · intro d r he
      obtain rfl | rfl | rfl | rfl | rfl := fin5_cases d
      · simp [R, play_ne, D, Exceptional, stone] at he
      · simp only [R, play_ne _ _ _ _ (by decide : (1 : Fin 5) ≠ 4), D, ofCols_1, Exceptional] at he
        rcases wall_full_exc hm he with rfl | rfl
        · exact Or.inl ⟨rfl, rfl⟩
        · exact Or.inr (Or.inl ⟨rfl, rfl⟩)
      · simp [R, play_ne, D, centre, Exceptional] at he; rcases r with _ | _ | _ | r <;> simp [stone] at he
      · simp [R, play_ne, D, wb, Exceptional] at he; rcases r with _ | _ | r <;> simp [stone] at he
      · simp [R, play_eq, D, Exceptional] at he
        rcases r with _ | _ | r
        · exact Or.inr (Or.inr ⟨rfl, rfl⟩)
        · simp [stone] at he
        · simp [stone] at he
  · -- White did NOT play col 4 -> Black plays (4, 0) and WINS immediately with (1,3)(2,2)(3,1)(4,0)!
    have hc1 : c ≠ 1 := by
      rintro rfl; exact absurd hc (by show ¬ (D m 0 1).length < 2 * m; simp [D, wb_length]; omega)
    have he4 : Legal (2 * m) (play (D m 0) c .white) 4 := by
      show (play (D m 0) c .white 4).length < 2 * m
      rw [play_ne _ _ _ _ (Ne.symm hc4)]; simp [D]; omega
    refine ⟨4, he4, ?_⟩
    set R := play (play (D m 0) c .white) 4 .black
    have hb : HasFour (2 * m) R .black := by
      apply blackFour_diag_down 1 (by decide) 3 (by omega) (by omega)
      · show stone (play (play (D m 0) c .white) 4 .black 1) 3 = some .black
        rw [play_ne _ _ _ _ (by decide), play_ne _ _ _ _ hc1.symm]
        simp only [D, ofCols_1]; exact stone_wall_full_3 m hm
      · show stone (play (play (D m 0) c .white) 4 .black 2) 2 = some .black
        rw [play_ne _ _ _ _ (by decide)]
        by_cases hc2 : (2 : Fin 5) = c
        · subst hc2; rw [play_eq, stone_append, if_pos (by simp [D, centre])]; rfl
        · rw [play_ne _ _ _ _ hc2]; rfl
      · show stone (play (play (D m 0) c .white) 4 .black 3) 1 = some .black
        rw [play_ne _ _ _ _ (by decide)]
        by_cases hc3 : (3 : Fin 5) = c
        · subst hc3; rw [play_eq, stone_append, if_pos (by simp [D, wb])]; rfl
        · rw [play_ne _ _ _ _ hc3]; rfl
      · show stone (play (play (D m 0) c .white) 4 .black 4) 0 = some .black
        rw [play_eq, play_ne _ _ _ _ (Ne.symm hc4)]; simp [D, stone]
    have hnw : ¬ HasFour (2 * m) R .white := by
      intro hf
      have hf1 : HasFour (2 * m) (play (D m 0) c .white) .white := hasFour_play_other (by decide) hf
      have hnb0 : ¬ HasFour (2 * m) (play (D m 0) c .white) .black := by
        intro hbf
        have hbf0 : HasFour (2 * m) (D m 0) .black := hasFour_play_other (by decide) hbf
        apply no_black_four_of_no_outer _ _ _ hbf0
        · intro r; simp [D, stone]
        · intro r; simp [D, stone]
        · intro d r ⟨h0, h1, h2, h3⟩
          obtain rfl | rfl | rfl | rfl | rfl := fin5_cases d
          · simp [D, stone] at h0
          · simp only [D, ofCols_1] at h0 h1; exact wall_full_no_two_black hm ⟨h0, h1⟩
          · have hb3 := stone_bound _ _ _ h3; simp [D, centre] at hb3
          · have hb3 := stone_bound _ _ _ h3; simp [D, wb] at hb3; omega
          · simp [D, stone] at h0
      apply noWhiteFour_of_exc_killer hm hnb0 _ _ _ _ _ _ _ hf1
      · intro d
        obtain rfl | rfl | rfl | rfl | rfl := fin5_cases d
        · by_cases hc0 : (0 : Fin 5) = c
          · subst hc0; rw [play_eq]; simp [D]; rintro r ⟨-, h1, -⟩; have := stone_bound _ _ _ h1; simp at this
          · rw [play_ne _ _ _ _ hc0]; simp [D]; rintro r ⟨h0, -, -⟩; simp [stone] at h0
        · rw [play_ne _ _ _ _ hc1.symm]; simp only [D, ofCols_1]; exact noThreeW_wall_full m (by omega)
        · by_cases hc2 : (2 : Fin 5) = c
          · subst hc2; rw [play_eq]; simp [D, centre]; rintro r ⟨h0, h1, -⟩
            rcases r with _ | _ | _ | _ | r <;> simp [stone] at h0 h1
          · rw [play_ne _ _ _ _ hc2]; simp [D, centre]; rintro r ⟨h0, h1, -⟩
            rcases r with _ | _ | _ | r <;> simp [stone] at h0 h1
        · by_cases hc3 : (3 : Fin 5) = c
          · subst hc3; rw [play_eq]; simp [D, wb]; rintro r ⟨h0, h1, -⟩
            rcases r with _ | _ | _ | r <;> simp [stone] at h0 h1
          · rw [play_ne _ _ _ _ hc3]; simp [D, wb]; rintro r ⟨h0, -, -⟩
            rcases r with _ | _ | r <;> simp [stone] at h0
        · rw [play_ne _ _ _ _ (Ne.symm hc4)]; simp [D]; rintro r ⟨h0, -, -⟩; simp [stone] at h0
      · rw [play_ne _ _ _ _ hc1.symm]; simp only [D, ofCols_1]
        exact stone_wall_full_1 m hm
      · by_cases hc2 : (2 : Fin 5) = c
        · subst hc2; rw [play_eq, stone_append, if_pos (by simp [D, centre])]; rfl
        · rw [play_ne _ _ _ _ hc2]; rfl
      · by_cases hc2 : (2 : Fin 5) = c
        · subst hc2; rw [play_eq, stone_append, if_pos (by simp [D, centre])]; rfl
        · rw [play_ne _ _ _ _ hc2]; rfl
      · intro hw; have hb3 := stone_bound _ _ _ hw
        by_cases hc3 : (3 : Fin 5) = c
        · subst hc3; rw [play_len] at hb3; simp [D, wb] at hb3; omega
        · rw [play_ne _ _ _ _ hc3] at hb3; simp [D, wb] at hb3; omega
      · intro hw; have hb3 := stone_bound _ _ _ hw
        by_cases hc3 : (3 : Fin 5) = c
        · subst hc3; rw [play_len] at hb3; simp [D, wb] at hb3; omega
        · rw [play_ne _ _ _ _ hc3] at hb3; simp [D, wb] at hb3; omega
      · intro d r he
        have hc4_3 : stone (play (D m 0) c .white 4) 3 ≠ some .white := by
          rw [play_ne _ _ _ _ (Ne.symm hc4)]; simp [D, stone]
        rcases exceptional_play he with h0 | ⟨rfl, hr, -, htop⟩
        · obtain rfl | rfl | rfl | rfl | rfl := fin5_cases d
          · simp [D, Exceptional, stone] at h0
          · simp only [D, ofCols_1, Exceptional] at h0
            rcases wall_full_exc hm h0 with rfl | rfl
            · exact Or.inl ⟨rfl, rfl, Or.inr hc4_3⟩
            · exact Or.inr (Or.inl ⟨rfl, rfl⟩)
          · simp [D, centre, Exceptional] at h0; rcases r with _ | _ | _ | r <;> simp [stone] at h0
          · simp [D, wb, Exceptional] at h0; rcases r with _ | _ | r <;> simp [stone] at h0
          · simp [D, Exceptional, stone] at h0
        · obtain rfl | rfl | rfl | rfl | rfl := fin5_cases d
          · simp [D] at hr; subst hr; exact Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))
          · exact absurd rfl hc1
          · simp [D, centre, stone] at htop
          · simp [D, wb, stone] at htop
          · exact absurd rfl hc4
    exact safeFor_of_blackFour hnw hb

end C4W5.STopZero
