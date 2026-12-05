import C4W5.Compact.STopZero.BlockD
import C4W5.Compact.STopZero.Sidegame

/-!
# Zero-Shard `STop` — Block C: `D m j` for `2 ≤ j ≤ m - 2` (Unified 2-Line Sidegame, 0 Shards)

Maps each real board `R` in `D m j` (`4 ≤ m`, `2 ≤ j ≤ m - 2`) to the 10-state-per-column
abstraction `SG` (`Sidegame.lean`, 112 reachable states verified by pure kernel `decide`).
Black uses the 4-line pure analytic policy (`top_order = [E, WT, WO, BO]`, `col_order = [0, 4, 2]`),
with ZERO external strategy tables and ZERO shards.
-/

namespace C4W5.STopZero
open Connect4 (Player opponent)
open Connect4.NarrowBoards
open C4W5

set_option linter.deprecated false

/-! ## Column abstraction `absCol` and its exact transition lemmas -/

def absCol (H crit : Nat) (l : List Player) : Nat :=
  if l.length = H then (if stone l crit = some .black then 9 else 8)
  else if l.length = 0 then 0
  else if l.length = 1 ∧ stone l 0 = some .white then 1
  else if l.length ≤ crit then (if l.length % 2 = 1 then 2 else 3)
  else if l.length % 2 = 1 then (if stone l crit = some .black then 5 else 4)
  else (if stone l crit = some .black then 7 else 6)

theorem absCol_lt (H crit : Nat) (l : List Player) : absCol H crit l < 10 := by
  unfold absCol; split_ifs <;> omega

theorem absCol_gotB {H crit : Nat} {l : List Player} (h : SG.gotB (absCol H crit l) = true) :
    stone l crit = some .black := by
  unfold absCol at h
  split_ifs at h with h1 h2 h3 h4 h5 h6 h7 h8 h9 <;> simp [SG.gotB] at h <;> assumption

theorem absCol_full_iff {H crit : Nat} {l : List Player} :
    SG.isFull (absCol H crit l) = true ↔ l.length = H := by
  unfold absCol
  split_ifs with h1 <;> simp [SG.isFull, h1]

theorem absCol_zero_iff {H crit : Nat} {l : List Player} (hH : 0 < H) :
    absCol H crit l = 0 ↔ l.length = 0 := by
  unfold absCol
  split_ifs with h1 h2 <;> simp_all <;> omega

theorem absCol_one_iff {H crit : Nat} {l : List Player} (hH : 2 ≤ H) :
    absCol H crit l = 1 ↔ l.length = 1 ∧ stone l 0 = some .white := by
  unfold absCol
  split_ifs with h1 h2 h3 <;> simp_all <;> omega

theorem absCol_cap {H crit : Nat} {l : List Player}
    (hH : H % 2 = 0) (hc1 : 2 ≤ crit) (hc2 : crit + 2 ≤ H) (hcap : l.length + 1 = H) :
    (absCol H crit l = 4 ∧ absCol H crit (l ++ [.white]) = 8) ∨
    (absCol H crit l = 5 ∧ absCol H crit (l ++ [.white]) = 9) := by
  have hst : stone (l ++ [.white]) crit = stone l crit := by
    rw [stone_append, if_pos (by omega)]
  have hlen : (l ++ [Player.white]).length = l.length + 1 := by simp
  by_cases hb : stone l crit = some .black
  · right
    constructor
    · unfold absCol; split_ifs <;> first | rfl | omega | simp_all
    · unfold absCol; rw [hlen, hst]; split_ifs <;> first | rfl | omega | simp_all
  · left
    constructor
    · unfold absCol; split_ifs <;> first | rfl | omega | simp_all
    · unfold absCol; rw [hlen, hst]; split_ifs <;> first | rfl | omega | simp_all

theorem absCol_play_black {H crit : Nat} {l : List Player}
    (hH : H % 2 = 0) (hce : crit % 2 = 0) (hc1 : 2 ≤ crit) (hc2 : crit + 2 ≤ H)
    (hlt : l.length < H) :
    absCol H crit (l ++ [Player.black]) ∈ SG.fbOuts (absCol H crit l) := by
  have hlen : (l ++ [Player.black]).length = l.length + 1 := by simp
  by_cases h0 : l.length = 0
  · have ha : absCol H crit l = 0 := by unfold absCol; split_ifs <;> first | rfl | omega
    have hst0 : stone (l ++ [Player.black]) 0 = some Player.black := by rw [stone_append, h0]; simp
    have hb : absCol H crit (l ++ [Player.black]) = 2 := by
      unfold absCol; rw [hlen]; split_ifs <;> first | rfl | omega | simp_all
    rw [ha, hb]; decide
  · by_cases h1 : l.length = 1 ∧ stone l 0 = some Player.white
    · have ha : absCol H crit l = 1 := by unfold absCol; split_ifs <;> first | rfl | omega | contradiction
      have hb : absCol H crit (l ++ [Player.black]) = 3 := by
        unfold absCol; rw [hlen]; split_ifs <;> first | rfl | omega
      rw [ha, hb]; decide
    · by_cases hle : l.length ≤ crit
      · by_cases hodd : l.length % 2 = 1
        · have ha : absCol H crit l = 2 := by unfold absCol; split_ifs <;> first | rfl | omega | contradiction
          have hb : absCol H crit (l ++ [Player.black]) = 3 := by
            unfold absCol; rw [hlen]; split_ifs <;> first | rfl | omega
          rw [ha, hb]; decide
        · have ha : absCol H crit l = 3 := by unfold absCol; split_ifs <;> first | rfl | omega | contradiction
          rw [ha]; simp only [SG.fbOuts, List.mem_cons, List.mem_singleton]
          by_cases heq : l.length = crit
          · right
            have hst : stone (l ++ [Player.black]) crit = some Player.black := by rw [stone_append, heq]; simp
            unfold absCol; rw [hlen, hst]; split_ifs <;> first | rfl | omega | simp_all
          · left
            unfold absCol; rw [hlen]; split_ifs <;> first | rfl | omega
      · have hst : stone (l ++ [Player.black]) crit = stone l crit := by
          rw [stone_append, if_pos (by omega)]
        by_cases hodd : l.length % 2 = 1
        · by_cases hb : stone l crit = some Player.black
          · have ha : absCol H crit l = 5 := by unfold absCol; split_ifs <;> first | rfl | omega | contradiction
            rw [ha]; simp only [SG.fbOuts, List.mem_cons, List.mem_singleton]
            by_cases hfull : l.length + 1 = H
            · right; unfold absCol; rw [hlen, hst]; split_ifs <;> first | rfl | omega | simp_all
            · left; unfold absCol; rw [hlen, hst]; split_ifs <;> first | rfl | omega | simp_all
          · have ha : absCol H crit l = 4 := by unfold absCol; split_ifs <;> first | rfl | omega | contradiction
            rw [ha]; simp only [SG.fbOuts, List.mem_cons, List.mem_singleton]
            by_cases hfull : l.length + 1 = H
            · right; unfold absCol; rw [hlen, hst]; split_ifs <;> first | rfl | omega | simp_all
            · left; unfold absCol; rw [hlen, hst]; split_ifs <;> first | rfl | omega | simp_all
        · by_cases hb : stone l crit = some Player.black
          · have ha : absCol H crit l = 7 := by unfold absCol; split_ifs <;> first | rfl | omega | contradiction
            have hnext : absCol H crit (l ++ [Player.black]) = 5 := by
              unfold absCol; rw [hlen, hst]; split_ifs <;> first | rfl | omega | simp_all
            rw [ha, hnext]; decide
          · have ha : absCol H crit l = 6 := by unfold absCol; split_ifs <;> first | rfl | omega | contradiction
            have hnext : absCol H crit (l ++ [Player.black]) = 4 := by
              unfold absCol; rw [hlen, hst]; split_ifs <;> first | rfl | omega | simp_all
            rw [ha, hnext]; decide

theorem absCol_play_pair {H crit : Nat} {l : List Player}
    (hH : H % 2 = 0) (hce : crit % 2 = 0) (hc1 : 2 ≤ crit) (hc2 : crit + 2 ≤ H)
    (hnc : l.length + 1 < H) :
    let a := absCol H crit l
    let b := absCol H crit (l ++ [Player.white] ++ [Player.black])
    b = a ∨
    (a = 0 ∧ b = 3) ∨
    (a = 1 ∧ (b = 2 ∨ (crit = 2 ∧ b = 5))) ∨
    (a = 2 ∧ b = 5) ∨
    (a = 3 ∧ (b = 6 ∨ b = 8)) ∨
    (a = 6 ∧ b = 8) ∨
    (a = 7 ∧ b = 9) := by
  have hlen : (l ++ [Player.white] ++ [Player.black]).length = l.length + 2 := by simp
  by_cases h0 : l.length = 0
  · have ha : absCol H crit l = 0 := by unfold absCol; split_ifs <;> first | rfl | omega
    have hb : absCol H crit (l ++ [Player.white] ++ [Player.black]) = 3 := by
      unfold absCol; rw [hlen]; split_ifs <;> first | rfl | omega
    exact Or.inr (Or.inl ⟨ha, hb⟩)
  · by_cases h1 : l.length = 1 ∧ stone l 0 = some Player.white
    · have ha : absCol H crit l = 1 := by unfold absCol; split_ifs <;> first | rfl | omega | contradiction
      by_cases hcr2 : crit = 2
      · have hst : stone (l ++ [Player.white] ++ [Player.black]) crit = some Player.black := by
          rw [hcr2, stone_append, if_neg (by simp [h1.1]), if_pos (by simp [h1.1])]
        have hb : absCol H crit (l ++ [Player.white] ++ [Player.black]) = 5 := by
          unfold absCol; rw [hlen, hst]; split_ifs <;> first | rfl | omega | simp_all
        exact Or.inr (Or.inr (Or.inl ⟨ha, Or.inr ⟨hcr2, hb⟩⟩))
      · have hb : absCol H crit (l ++ [Player.white] ++ [Player.black]) = 2 := by
          unfold absCol; rw [hlen]; split_ifs <;> first | rfl | omega
        exact Or.inr (Or.inr (Or.inl ⟨ha, Or.inl hb⟩))
    · by_cases hle : l.length ≤ crit
      · by_cases hodd : l.length % 2 = 1
        · have ha : absCol H crit l = 2 := by unfold absCol; split_ifs <;> first | rfl | omega | contradiction
          by_cases hle2 : l.length + 2 ≤ crit
          · have hb : absCol H crit (l ++ [Player.white] ++ [Player.black]) = 2 := by
              unfold absCol; rw [hlen]; split_ifs <;> first | rfl | omega
            exact Or.inl (by rw [ha, hb])
          · have hst : stone (l ++ [Player.white] ++ [Player.black]) crit = some Player.black := by
              rw [stone_append, if_neg (by simp; omega), if_pos (by simp; omega)]
            have hb : absCol H crit (l ++ [Player.white] ++ [Player.black]) = 5 := by
              unfold absCol; rw [hlen, hst]; split_ifs <;> first | rfl | omega | simp_all
            exact Or.inr (Or.inr (Or.inr (Or.inl ⟨ha, hb⟩)))
        · have ha : absCol H crit l = 3 := by unfold absCol; split_ifs <;> first | rfl | omega | contradiction
          by_cases hle2 : l.length + 2 ≤ crit
          · have hb : absCol H crit (l ++ [Player.white] ++ [Player.black]) = 3 := by
              unfold absCol; rw [hlen]; split_ifs <;> first | rfl | omega
            exact Or.inl (by rw [ha, hb])
          · have heq : l.length = crit := by omega
            have hst : stone (l ++ [Player.white] ++ [Player.black]) crit ≠ some Player.black := by
              rw [stone_append, if_pos (by simp; omega), stone_append, if_neg (by omega), if_pos heq.symm]
              decide
            by_cases hfull : l.length + 2 = H
            · have hb : absCol H crit (l ++ [Player.white] ++ [Player.black]) = 8 := by
                unfold absCol; rw [hlen]; split_ifs <;> first | rfl | omega | contradiction
              exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨ha, Or.inr hb⟩))))
            · have hb : absCol H crit (l ++ [Player.white] ++ [Player.black]) = 6 := by
                unfold absCol; rw [hlen]; split_ifs <;> first | rfl | omega | contradiction
              exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨ha, Or.inl hb⟩))))
      · have hst : stone (l ++ [Player.white] ++ [Player.black]) crit = stone l crit := by
          rw [stone_append, if_pos (by simp; omega), stone_append, if_pos (by omega)]
        by_cases hodd : l.length % 2 = 1
        · by_cases hb : stone l crit = some Player.black
          · have ha : absCol H crit l = 5 := by unfold absCol; split_ifs <;> first | rfl | omega | contradiction
            have hnext : absCol H crit (l ++ [Player.white] ++ [Player.black]) = 5 := by
              unfold absCol; rw [hlen, hst]; split_ifs <;> first | rfl | omega | simp_all
            exact Or.inl (by rw [ha, hnext])
          · have ha : absCol H crit l = 4 := by unfold absCol; split_ifs <;> first | rfl | omega | contradiction
            have hnext : absCol H crit (l ++ [Player.white] ++ [Player.black]) = 4 := by
              unfold absCol; rw [hlen, hst]; split_ifs <;> first | rfl | omega | simp_all
            exact Or.inl (by rw [ha, hnext])
        · by_cases hb : stone l crit = some Player.black
          · have ha : absCol H crit l = 7 := by unfold absCol; split_ifs <;> first | rfl | omega | contradiction
            by_cases hfull : l.length + 2 = H
            · have hnext : absCol H crit (l ++ [Player.white] ++ [Player.black]) = 9 := by
                unfold absCol; rw [hlen, hst]; split_ifs <;> first | rfl | omega | simp_all
              exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨ha, hnext⟩)))))
            · have hnext : absCol H crit (l ++ [Player.white] ++ [Player.black]) = 7 := by
                unfold absCol; rw [hlen, hst]; split_ifs <;> first | rfl | omega | simp_all
              exact Or.inl (by rw [ha, hnext])
          · have ha : absCol H crit l = 6 := by unfold absCol; split_ifs <;> first | rfl | omega | contradiction
            by_cases hfull : l.length + 2 = H
            · have hnext : absCol H crit (l ++ [Player.white] ++ [Player.black]) = 8 := by
                unfold absCol; rw [hlen, hst]; split_ifs <;> first | rfl | omega | simp_all
              exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨ha, hnext⟩)))))
            · have hnext : absCol H crit (l ++ [Player.white] ++ [Player.black]) = 6 := by
                unfold absCol; rw [hlen, hst]; split_ifs <;> first | rfl | omega | simp_all
              exact Or.inl (by rw [ha, hnext])

/-! ## Block C Real-Board Invariant -/

structure BlockCInv (m j : Nat) (R : Board 5) : Prop where
  hm : 4 ≤ m
  hj1 : 2 ≤ j
  hj2 : j ≤ m - 2
  inS : ∃ ref : Bool, SG.inSafe (absCol (2 * m) (2 * j - 2) (R 0))
                  (absCol (2 * m) (2 * j)     (R 2))
                  (absCol (2 * m) (2 * j + 2) (R 4))
                  (decide ((R 3).length = 2 * m)) ref = true
  tm : toMove R = .white
  nb : ¬ HasFour (2 * m) R .black
  valid : Valid (2 * m) R
  col1 : R 1 = wb (m - 1) ++ [.white, .white]
  c2_bot : 3 ≤ (R 2).length ∧ stone (R 2) 0 = some .black ∧ stone (R 2) 2 = some .black
  c3_even : 2 * j + 2 ≤ (R 3).length ∧ (R 3).length % 2 = 0
  c3_bot : stone (R 3) 2 = some .black ∧ stone (R 3) 4 = some .black ∧ stone (R 3) (2 * j + 1) = some .black
  c3_odd_blk : BlackOnPar (R 3) (2 * j + 1) 1
  no3 : ∀ c, NoThreeW (R c)
  noTopWW : ∀ c, (R c).length < 2 * m → NoTopWW (R c)
  exc : ∀ c r, Exceptional R c r →
    (c = 1 ∧ r = 0) ∨ (c = 1 ∧ r = 2 * m - 1) ∨
    (c = 0 ∧ (r = 0 ∨ r = 1)) ∨ (c = 4 ∧ (r = 0 ∨ r = 1))
  pot : ∀ c, (R c).length < 2 * m →
    ((R c).length = 0 ∨ stone (R c) ((R c).length - 1) = some .white) →
    (c = 0 ∧ (R 0).length ≤ 1) ∨ (c = 4 ∧ (R 4).length ≤ 1)

theorem blockC_not_bwin {m j : Nat} {R : Board 5} (i : BlockCInv m j R) :
    SG.isBWin (absCol (2 * m) (2 * j - 2) (R 0))
              (absCol (2 * m) (2 * j)     (R 2))
              (absCol (2 * m) (2 * j + 2) (R 4)) = false := by
  by_contra h
  have ht : SG.isBWin (absCol (2 * m) (2 * j - 2) (R 0))
              (absCol (2 * m) (2 * j)     (R 2))
              (absCol (2 * m) (2 * j + 2) (R 4)) = true := by cases h' : SG.isBWin _ _ _ <;> simp_all
  unfold SG.isBWin at ht
  simp only [Bool.or_eq_true, Bool.and_eq_true] at ht
  have hw1 : stone (R 1) (2 * j - 1) = some .black := by
    rw [i.col1, stone_wall_full m (2 * j - 1) (by have := i.hm; omega) (by have := i.hm; have := i.hj2; omega)]
    rw [if_pos (by have := i.hm; have := i.hj2; omega), if_neg (by have := i.hj1; omega)]
  apply i.nb
  rcases ht with ⟨h0, h1⟩ | ⟨h1, h2⟩
  · apply blackFour_diag_up 0 (by decide) (2 * j - 2) (by have := i.hj1; have := i.hj2; omega)
    · exact absCol_gotB h0
    · simpa [show 2 * j - 2 + 1 = 2 * j - 1 by have := i.hj1; omega] using hw1
    · simpa [show 2 * j - 2 + 2 = 2 * j by have := i.hj1; omega] using absCol_gotB h1
    · simpa [show 2 * j - 2 + 3 = 2 * j + 1 by have := i.hj1; omega] using i.c3_bot.2.2
  · apply blackFour_diag_up 1 (by decide) (2 * j - 1) (by have := i.hj1; have := i.hj2; omega)
    · exact hw1
    · simpa [show 2 * j - 1 + 1 = 2 * j by have := i.hj1; omega] using absCol_gotB h1
    · simpa [show 2 * j - 1 + 2 = 2 * j + 1 by have := i.hj1; omega] using i.c3_bot.2.2
    · simpa [show 2 * j - 1 + 3 = 2 * j + 2 by have := i.hj1; omega] using absCol_gotB h2

theorem blockC_noWhiteFour {m j : Nat} {R : Board 5} (i : BlockCInv m j R) :
    ¬ HasFour (2 * m) R .white := by
  apply noWhiteFour_of_exc_killer (by have := i.hm; omega) i.nb i.no3
  · rw [i.col1, stone_wall_full_1 m (by first | assumption | (have := i.hm; omega))]
  · exact i.c2_bot.2.1
  · exact i.c2_bot.2.2
  · intro hw; have hlt := stone_bound _ _ _ hw
    have hb := i.c3_odd_blk (2 * m - 1) (by have := i.hm; have := i.hj2; omega) hlt (by have := i.hm; omega)
    rw [hb] at hw; cases hw
  · intro hw; have hlt := stone_bound _ _ _ hw
    have hb := i.c3_odd_blk (2 * m - 3) (by have := i.hm; have := i.hj2; omega) hlt (by have := i.hm; omega)
    rw [hb] at hw; cases hw
  · intro c r he
    rcases i.exc c r he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl | rfl⟩ | ⟨rfl, rfl | rfl⟩
    · exact Or.inl ⟨rfl, rfl, Or.inl (by rw [i.c3_bot.1]; decide)⟩
    · exact Or.inr (Or.inl ⟨rfl, rfl⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, Or.inr (by rw [i.c3_bot.2.1]; decide)⟩))))
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, by rw [i.c3_bot.1]; decide⟩)))))

theorem blockC_white_noFour {m j : Nat} {R : Board 5} (i : BlockCInv m j R)
    (c : Fin 5) (hl : Legal (2 * m) R c) : ¬ HasFour (2 * m) (play R c .white) .white := by
  have hc1 : c ≠ 1 := by
    rintro rfl; have hlen : (R 1).length = 2 * m := by rw [i.col1]; exact wall_full_len m (by have := i.hm; omega)
    exact absurd hl (by show ¬ (R 1).length < 2 * m; omega)
  have hnb1 : ¬ HasFour (2 * m) (play R c .white) .black :=
    fun h => i.nb (hasFour_play_other (by decide) h)
  apply noWhiteFour_of_exc_killer (by have := i.hm; omega) hnb1
  · intro d
    by_cases hdc : d = c
    · subst d; rw [play_eq]; exact noThreeW_append_white (i.no3 c) (i.noTopWW c hl)
    · rw [play_ne _ _ _ _ hdc]; exact i.no3 d
  · rw [play_ne _ _ _ _ hc1.symm, i.col1, stone_wall_full_1 m (by first | assumption | (have := i.hm; omega))]
  · by_cases hc2 : (2 : Fin 5) = c
    · subst hc2; rw [play_eq, stone_append, if_pos (by have := i.c2_bot.1; omega)]; exact i.c2_bot.2.1
    · rw [play_ne _ _ _ _ hc2]; exact i.c2_bot.2.1
  · by_cases hc2 : (2 : Fin 5) = c
    · subst hc2; rw [play_eq, stone_append, if_pos (by have := i.c2_bot.1; omega)]; exact i.c2_bot.2.2
    · rw [play_ne _ _ _ _ hc2]; exact i.c2_bot.2.2
  · intro hw
    by_cases hc3 : (3 : Fin 5) = c
    · subst hc3; rw [play_eq, stone_append] at hw
      by_cases hlt : 2 * m - 1 < (R 3).length
      · rw [if_pos hlt] at hw; have hb := i.c3_odd_blk _ (by have := i.hm; have := i.hj2; omega) hlt (by have := i.hm; omega)
        rw [hb] at hw; cases hw
      · rw [if_neg hlt] at hw
        by_cases heq : 2 * m - 1 = (R 3).length
        · have := i.hm; have := i.c3_even.2; omega
        · rw [if_neg heq] at hw; cases hw
    · rw [play_ne _ _ _ _ hc3] at hw; have hlt := stone_bound _ _ _ hw
      have hb := i.c3_odd_blk _ (by have := i.hm; have := i.hj2; omega) hlt (by have := i.hm; omega); rw [hb] at hw; cases hw
  · intro hw
    by_cases hc3 : (3 : Fin 5) = c
    · subst hc3; rw [play_eq, stone_append] at hw
      by_cases hlt : 2 * m - 3 < (R 3).length
      · rw [if_pos hlt] at hw; have hb := i.c3_odd_blk _ (by have := i.hm; have := i.hj2; omega) hlt (by have := i.hm; omega)
        rw [hb] at hw; cases hw
      · rw [if_neg hlt] at hw
        by_cases heq : 2 * m - 3 = (R 3).length
        · have := i.hm; have := i.c3_even.2; omega
        · rw [if_neg heq] at hw; cases hw
    · rw [play_ne _ _ _ _ hc3] at hw; have hlt := stone_bound _ _ _ hw
      have hb := i.c3_odd_blk _ (by have := i.hm; have := i.hj2; omega) hlt (by have := i.hm; omega); rw [hb] at hw; cases hw
  · intro d r he
    have hc3_2 : stone (play R c .white 3) 2 ≠ some .white := by
      by_cases hc3 : (3 : Fin 5) = c
      · subst hc3; rw [play_eq, stone_append, if_pos (by have := i.c3_even.1; have := i.hj1; omega), i.c3_bot.1]; decide
      · rw [play_ne _ _ _ _ hc3, i.c3_bot.1]; decide
    have hc3_4 : stone (play R c .white 3) 4 ≠ some .white := by
      by_cases hc3 : (3 : Fin 5) = c
      · subst hc3; rw [play_eq, stone_append, if_pos (by have := i.c3_even.1; have := i.hj1; omega), i.c3_bot.2.1]; decide
      · rw [play_ne _ _ _ _ hc3, i.c3_bot.2.1]; decide
    rcases exceptional_play he with h0 | ⟨hd_eq, hr, -, htop⟩
    · rcases i.exc d r h0 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl | rfl⟩ | ⟨rfl, rfl | rfl⟩
      · exact Or.inl ⟨rfl, rfl, Or.inl hc3_2⟩
      · exact Or.inr (Or.inl ⟨rfl, rfl⟩)
      · exact Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, Or.inr hc3_4⟩))))
      · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, hc3_2⟩)))))
    · subst d
      rcases i.pot c hl htop with ⟨rfl, hle⟩ | ⟨rfl, hle⟩
      · have hr01 : r = 0 ∨ r = 1 := by omega
        rcases hr01 with rfl | rfl
        · exact Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, Or.inr hc3_4⟩))))
      · have hr01 : r = 0 ∨ r = 1 := by omega
        rcases hr01 with rfl | rfl
        · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, hc3_2⟩)))))

/-- Helper: preserve all structural fields of `BlockCInv` for a legal Black reply `e`
    (either cover `e = c`, or cap fallback `e ∈ {0, 2, 4}`, or empty-col refusal `c ∈ {0, 4}, e ∈ {0, 4}, e ≠ c`),
    given the new `inSafe` proof `hinS`. -/
theorem blockC_mk_next {m j : Nat} {R : Board 5} (i : BlockCInv m j R)
    (c : Fin 5) (hl : Legal (2 * m) R c) (e : Fin 5) (he : Legal (2 * m) (play R c .white) e)
    (hcase : e = c ∨ ((R c).length + 1 = 2 * m ∧ e ≠ 1 ∧ e ≠ 3) ∨
      ((c = 0 ∧ (R 0).length = 0 ∧ e = 4) ∨ (c = 4 ∧ (R 4).length = 0 ∧ e = 0)))
    (hnb2 : ¬ HasFour (2 * m) (play (play R c .white) e .black) .black)
    (ref' : Bool)
    (hinS : SG.inSafe (absCol (2 * m) (2 * j - 2) (play (play R c .white) e .black 0))
                      (absCol (2 * m) (2 * j)     (play (play R c .white) e .black 2))
                      (absCol (2 * m) (2 * j + 2) (play (play R c .white) e .black 4))
                      (decide ((play (play R c .white) e .black 3).length = 2 * m)) ref' = true) :
    BlockCInv m j (play (play R c .white) e .black) := by
  have hc1 : c ≠ 1 := by
    rintro rfl; have hlen : (R 1).length = 2 * m := by rw [i.col1]; exact wall_full_len m (by have := i.hm; omega)
    exact absurd hl (by show ¬ (R 1).length < 2 * m; omega)
  have he1 : e ≠ 1 := by
    rintro rfl; have hlen : (play R c .white 1).length = 2 * m := by
      rw [play_ne _ _ _ _ hc1.symm, i.col1]; exact wall_full_len m (by have := i.hm; omega)
    exact absurd he (by show ¬ (play R c .white 1).length < 2 * m; omega)
  have he3_eq : e = 3 → c = 3 := by
    intro h3; subst h3
    rcases hcase with rfl | ⟨-, -, hne3⟩ | ⟨-, -, habs⟩ | ⟨-, -, habs⟩
    · rfl
    · exact absurd rfl hne3
    · cases habs
    · cases habs
  have hc3_eq : c = 3 → e = 3 := by
    intro h3; subst h3
    rcases hcase with rfl | ⟨hcap, -, -⟩ | ⟨habs, -, -⟩ | ⟨habs, -, -⟩
    · rfl
    · have := i.c3_even.2; omega
    · cases habs
    · cases habs
  refine ⟨i.hm, i.hj1, i.hj2, ⟨ref', hinS⟩, toMove_play_black (toMove_play_white i.tm c) e, hnb2,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact play_valid (play_valid i.valid hl) he
  · rw [play_ne _ _ _ _ he1.symm, play_ne _ _ _ _ hc1.symm]; exact i.col1
  · refine ⟨by rw [play_len, play_len]; have := i.c2_bot.1; omega, ?_, ?_⟩
    · by_cases he2 : (2 : Fin 5) = e
      · subst he2; rw [play_eq, stone_append, if_pos (by rw [play_len]; have := i.c2_bot.1; omega)]
        by_cases hc2 : (2 : Fin 5) = c
        · subst hc2; rw [play_eq, stone_append, if_pos (by have := i.c2_bot.1; omega)]; exact i.c2_bot.2.1
        · rw [play_ne _ _ _ _ hc2]; exact i.c2_bot.2.1
      · rw [play_ne _ _ _ _ he2]
        by_cases hc2 : (2 : Fin 5) = c
        · subst hc2; rw [play_eq, stone_append, if_pos (by have := i.c2_bot.1; omega)]; exact i.c2_bot.2.1
        · rw [play_ne _ _ _ _ hc2]; exact i.c2_bot.2.1
    · by_cases he2 : (2 : Fin 5) = e
      · subst he2; rw [play_eq, stone_append, if_pos (by rw [play_len]; have := i.c2_bot.1; omega)]
        by_cases hc2 : (2 : Fin 5) = c
        · subst hc2; rw [play_eq, stone_append, if_pos (by have := i.c2_bot.1; omega)]; exact i.c2_bot.2.2
        · rw [play_ne _ _ _ _ hc2]; exact i.c2_bot.2.2
      · rw [play_ne _ _ _ _ he2]
        by_cases hc2 : (2 : Fin 5) = c
        · subst hc2; rw [play_eq, stone_append, if_pos (by have := i.c2_bot.1; omega)]; exact i.c2_bot.2.2
        · rw [play_ne _ _ _ _ hc2]; exact i.c2_bot.2.2
  · rw [play_len, play_len]
    by_cases hc3 : (3 : Fin 5) = c
    · subst hc3; have he3 := hc3_eq rfl; subst he3; simp; have := i.c3_even; omega
    · have he3 : (3 : Fin 5) ≠ e := fun h => hc3 (he3_eq h.symm).symm
      simp [hc3, he3]; exact i.c3_even
  · by_cases hc3 : (3 : Fin 5) = c
    · subst hc3; have he3 := hc3_eq rfl; subst he3
      refine ⟨?_, ?_, ?_⟩ <;>
        (rw [play_eq, play_eq, stone_append, stone_append,
          if_pos (by simp; have := i.c3_even.1; have := i.hj1; omega),
          if_pos (by have := i.c3_even.1; have := i.hj1; omega)];
         first | exact i.c3_bot.1 | exact i.c3_bot.2.1 | exact i.c3_bot.2.2)
    · have he3 : (3 : Fin 5) ≠ e := fun h => hc3 (he3_eq h.symm).symm
      rw [play_ne _ _ _ _ he3, play_ne _ _ _ _ hc3]; exact i.c3_bot
  · by_cases hc3 : (3 : Fin 5) = c
    · subst hc3; have he3 := hc3_eq rfl; subst he3
      rw [play_eq, play_eq]; exact blackOnPar_play_pair i.c3_odd_blk (by have := i.c3_even.2; omega) (by decide)
    · have he3 : (3 : Fin 5) ≠ e := fun h => hc3 (he3_eq h.symm).symm
      rw [play_ne _ _ _ _ he3, play_ne _ _ _ _ hc3]; exact i.c3_odd_blk
  · intro d
    by_cases hde : d = e
    · subst d; rw [play_eq]; apply noThreeW_append_black
      by_cases hdc : e = c
      · rw [hdc, play_eq]; exact noThreeW_append_white (i.no3 c) (i.noTopWW c hl)
      · rw [play_ne _ _ _ _ hdc]; exact i.no3 e
    · rw [play_ne _ _ _ _ hde]
      by_cases hdc : d = c
      · subst d; rw [play_eq]; exact noThreeW_append_white (i.no3 c) (i.noTopWW c hl)
      · rw [play_ne _ _ _ _ hdc]; exact i.no3 d
  · intro d hd
    by_cases hde : d = e
    · subst d; rw [play_eq]; exact noTopWW_append_black _
    · rw [play_ne _ _ _ _ hde] at hd ⊢
      by_cases hdc : d = c
      · subst d
        rcases hcase with h | ⟨hcap, -, -⟩ | ⟨rfl, h0, -⟩ | ⟨rfl, h0, -⟩
        · exact absurd h.symm hde
        · rw [play_len] at hd; simp at hd; omega
        · rw [play_eq]; rintro ⟨hge, -, -⟩; simp [h0] at hge
        · rw [play_eq]; rintro ⟨hge, -, -⟩; simp [h0] at hge
      · rw [play_ne _ _ _ _ hdc] at hd ⊢; exact i.noTopWW d hd
  · intro d r he2
    rcases exceptional_play he2 with h1 | ⟨-, -, hp, -⟩
    · rcases exceptional_play h1 with h0 | ⟨hd_eq, hr, -, htop⟩
      · exact i.exc d r h0
      · subst d
        rcases i.pot c hl htop with ⟨rfl, hle⟩ | ⟨rfl, hle⟩
        · exact Or.inr (Or.inr (Or.inl ⟨rfl, by omega⟩))
        · exact Or.inr (Or.inr (Or.inr ⟨rfl, by omega⟩))
    · cases hp
  · intro d hd htop
    by_cases hde : d = e
    · subst d
      rcases htop with h0 | hw
      · rw [play_len] at h0; simp at h0
      · rw [play_eq, stone_append] at hw
        simp only [List.length_append, List.length_singleton, Nat.add_sub_cancel, lt_irrefl, if_false, if_true] at hw; cases hw
    · rw [play_ne _ _ _ _ hde] at hd htop
      by_cases hdc : d = c
      · subst d
        rcases hcase with h | ⟨hcap, -, -⟩ | ⟨rfl, h0, -⟩ | ⟨rfl, h0, -⟩
        · exact absurd h.symm hde
        · rw [play_len] at hd; simp at hd; omega
        · left; refine ⟨rfl, ?_⟩; rw [play_ne _ _ _ _ hde, play_len]; simp [h0]
        · right; refine ⟨rfl, ?_⟩; rw [play_ne _ _ _ _ hde, play_len]; simp [h0]
      · rw [play_ne _ _ _ _ hdc] at hd htop
        rcases i.pot d hd htop with ⟨rfl, hle⟩ | ⟨rfl, hle⟩
        · left; refine ⟨rfl, ?_⟩; rw [play_ne _ _ _ _ hde, play_ne _ _ _ _ hdc]; exact hle
        · right; refine ⟨rfl, ?_⟩; rw [play_ne _ _ _ _ hde, play_ne _ _ _ _ hdc]; exact hle

theorem blockC_safe_inv {m j : Nat} {R : Board 5} (inv : BlockCInv m j R) : Safe (2 * m) R := by
  refine safe_of_inv2 (BlockCInv m j) (fun R i => ⟨i.tm, blockC_noWhiteFour i⟩) ?_ R inv
  intro R i c hl
  have hc1 : c ≠ 1 := by
    rintro rfl; have hlen : (R 1).length = 2 * m := by rw [i.col1]; exact wall_full_len m (by have := i.hm; omega)
    exact absurd hl (by show ¬ (R 1).length < 2 * m; omega)
  refine ⟨blockC_white_noFour i c hl, ?_⟩
  by_cases hfull : BoardFull (2 * m) (play R c .white)
  · exact Or.inl hfull
  right
  obtain ⟨ref, hinS⟩ := i.inS
  have hnbw := blockC_not_bwin i
  set c0 := absCol (2 * m) (2 * j - 2) (R 0)
  set c1 := absCol (2 * m) (2 * j)     (R 2)
  set c2 := absCol (2 * m) (2 * j + 2) (R 4)
  set c4f := decide ((R 3).length = 2 * m)
  have hcl : SG.stateClosed c0 c1 c2 c4f ref = true :=
    SG.stateClosed_of_lt (absCol_lt _ _ _) (absCol_lt _ _ _) (absCol_lt _ _ _) c4f ref
  unfold SG.stateClosed at hcl
  simp only [hinS, hnbw, Bool.not_true, Bool.false_or, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at hcl
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hCr0, hCr1⟩, hCr2⟩, hCp0⟩, hCp1⟩, hCp2⟩, hFl0⟩, hFl1⟩, hFl2⟩, hFl3⟩, hEm0⟩, hEm2⟩, hSt0⟩, hSt2⟩ := hcl
  -- Case split on White's move c ∈ {0, 2, 3, 4}
  obtain rfl | rfl | rfl | rfl | rfl := fin5_cases c
  · -- c = 0
    by_cases href : ref = true ∧ (R 0).length = 0 ∧ (R 4).length = 0
    · -- Refuse (0, 0), play col 4!
      obtain ⟨hrefT, h0e, h4e⟩ := href
      have hc0z : c0 = 0 := (absCol_zero_iff (by have := i.hm; omega)).mpr h0e
      have hc2z : c2 = 0 := (absCol_zero_iff (by have := i.hm; omega)).mpr h4e
      have he4 : Legal (2 * m) (play R 0 .white) 4 := by
        show (play R 0 .white 4).length < 2 * m; rw [play_ne _ _ _ _ (by decide), h4e]; have := i.hm; omega
      refine ⟨4, he4, ?_⟩
      by_cases hb : HasFour (2 * m) (play (play R 0 .white) 4 .black) .black
      · exact Or.inl hb
      right
      apply blockC_mk_next i 0 hl 4 he4 (Or.inr (Or.inr (Or.inl ⟨rfl, h0e, rfl⟩))) hb false
      simp only [play_ne _ _ _ _ (by decide : (0 : Fin 5) ≠ 4), play_eq,
        play_ne _ _ _ _ (by decide : (2 : Fin 5) ≠ 4), play_ne _ _ _ _ (by decide : (2 : Fin 5) ≠ 0),
        play_ne _ _ _ _ (by decide : (4 : Fin 5) ≠ 0),
        play_ne _ _ _ _ (by decide : (3 : Fin 5) ≠ 4), play_ne _ _ _ _ (by decide : (3 : Fin 5) ≠ 0)]
      have h0_1 : absCol (2 * m) (2 * j - 2) (R 0 ++ [.white]) = 1 := by
        rw [absCol_one_iff (by have := i.hm; omega)]; exact ⟨by simp [h0e], by rw [stone_append, h0e]; simp⟩
      rw [h0_1]
      have hmem := absCol_play_black (H := 2 * m) (crit := 2 * j + 2) (l := R 4)
        (by omega) (by omega) (by have := i.hj1; omega) (by have := i.hm; have := i.hj2; omega) (by rw [h4e]; have := i.hm; omega)
      rw [hc0z, hrefT, hc2z] at hEm0
      simp only [beq_self_eq_true, and_self, ↓reduceIte, List.all_eq_true] at hEm0
      change absCol (2 * m) (2 * j + 2) (R 4 ++ [.black]) ∈ SG.fbOuts c2 at hmem
      rw [hc2z] at hmem
      exact hEm0 _ hmem
    · -- Cover or Cap on col 0!
      by_cases hcap : (R 0).length + 1 < 2 * m
      · have he0 : Legal (2 * m) (play R 0 .white) 0 := by
          show (play R 0 .white 0).length < 2 * m; rw [play_len]; simp; omega
        refine ⟨0, he0, ?_⟩
        by_cases hb : HasFour (2 * m) (play (play R 0 .white) 0 .black) .black
        · exact Or.inl hb
        right
        apply blockC_mk_next i 0 hl 0 he0 (Or.inl rfl) hb ref
        simp only [play_eq, play_ne _ _ _ _ (by decide : (2 : Fin 5) ≠ 0),
          play_ne _ _ _ _ (by decide : (4 : Fin 5) ≠ 0), play_ne _ _ _ _ (by decide : (3 : Fin 5) ≠ 0)]
        have hp := absCol_play_pair (H := 2 * m) (crit := 2 * j - 2) (l := R 0)
          (by omega) (by omega) (by have := i.hj1; omega) (by have := i.hm; have := i.hj2; omega) hcap
        dsimp only at hp
        have hceq : absCol (2 * m) (2 * j - 2) (R 0) = c0 := rfl
        rw [hceq] at hp
        rcases hp with heq | ⟨ha, hb'⟩ | ⟨ha, hb' | ⟨-, hb'⟩⟩ | ⟨ha, hb'⟩ | ⟨ha, hb' | hb'⟩ | ⟨ha, hb'⟩ | ⟨ha, hb'⟩
        · rw [heq]; exact hinS
        · rw [hb']; rw [ha] at hEm0
          have hcond : ¬ (ref = true ∧ c2 = 0) := by
            rintro ⟨hr, h2z⟩
            exact href ⟨hr, (absCol_zero_iff (by have := i.hm; omega)).mp ha,
              (absCol_zero_iff (by have := i.hm; omega)).mp h2z⟩
          simpa [hcond] using hEm0
        · rw [hb']; rw [ha] at hSt0; simp at hSt0; exact hSt0.1
        · rw [hb']; rw [ha] at hSt0; simp at hSt0; exact hSt0.2
        · rw [hb']; rw [ha] at hCr0; exact hCr0
        · rw [hb']; rw [ha] at hCr0; exact hCr0
        · rw [hb']; rw [ha] at hFl0; exact hFl0
        · rw [hb']; rw [ha] at hFl0; exact hFl0
        · rw [hb']; rw [ha] at hFl0; exact hFl0
      · -- Cap on col 0!
        have hl' : (R 0).length < 2 * m := hl
        have hcapeq : (R 0).length + 1 = 2 * m := by omega
        have hcp := absCol_cap (H := 2 * m) (crit := 2 * j - 2) (by omega) (by have := i.hj1; omega) (by have := i.hm; have := i.hj2; omega) hcapeq
        have hchk : SG.checkFb (absCol (2 * m) (2 * j - 2) (R 0 ++ [.white])) c1 c2 c4f ref = true := by
          rcases hcp with ⟨h4, h8⟩ | ⟨h5, h9⟩
          · rw [h8]; have h4' : c0 = 4 := h4; rw [h4'] at hCp0; exact hCp0
          · rw [h9]; have h5' : c0 = 5 := h5; rw [h5'] at hCp0; exact hCp0
        set c0' := absCol (2 * m) (2 * j - 2) (R 0 ++ [.white])
        have hc0'f : SG.isFull c0' = true := by
          rcases hcp with ⟨-, h8⟩ | ⟨-, h9⟩
          · simp [c0', h8, SG.isFull]
          · simp [c0', h9, SG.isFull]
        unfold SG.checkFb at hchk
        cases hch : SG.chooseFb c0' c1 c2 with
        | none =>
          -- All side cols full! Since hchk = true, c4f = true, so BoardFull! Contradiction with hfull!
          rw [hch] at hchk
          exfalso; apply hfull; intro d
          have hch_none : SG.isFull c1 = true ∧ SG.isFull c2 = true := by
            unfold SG.chooseFb at hch
            cases hf1 : SG.isFull c1 <;> cases hf2 : SG.isFull c2 <;> simp [hc0'f, hf1, hf2] at hch <;> try (split_ifs at hch <;> simp at hch)
            exact ⟨rfl, rfl⟩
          obtain rfl | rfl | rfl | rfl | rfl := fin5_cases d
          · rw [play_eq]; simp; omega
          · rw [play_ne _ _ _ _ (by decide), i.col1]; exact wall_full_len m (by have := i.hm; omega)
          · rw [play_ne _ _ _ _ (by decide)]; exact absCol_full_iff.mp hch_none.1
          · rw [play_ne _ _ _ _ (by decide)]; exact of_decide_eq_true hchk
          · rw [play_ne _ _ _ _ (by decide)]; exact absCol_full_iff.mp hch_none.2
        | some d =>
          rw [hch] at hchk
          have hd_cases : (d = 1 ∧ SG.isFull c1 = false) ∨ (d = 2 ∧ SG.isFull c2 = false) := by
            unfold SG.chooseFb at hch
            cases hf1 : SG.isFull c1 <;> cases hf2 : SG.isFull c2 <;> simp [hc0'f, hf1, hf2] at hch
            · split_ifs at hch <;> simp at hch <;> subst hch <;> simp
            · subst hch; simp
            · subst hch; simp
          rcases hd_cases with ⟨rfl, hnf⟩ | ⟨rfl, hnf⟩
          · -- Fallback to real col 2!
            have hlt2 : (R 2).length < 2 * m := by
              have hv := i.valid 2; have hne : (R 2).length ≠ 2 * m := fun h => by
                have h1 : SG.isFull c1 = true := absCol_full_iff.mpr h; rw [h1] at hnf; cases hnf
              omega
            have he2 : Legal (2 * m) (play R 0 .white) 2 := by
              show (play R 0 .white 2).length < 2 * m; rw [play_ne _ _ _ _ (by decide)]; exact hlt2
            refine ⟨2, he2, ?_⟩
            by_cases hb : HasFour (2 * m) (play (play R 0 .white) 2 .black) .black
            · exact Or.inl hb
            right
            apply blockC_mk_next i 0 hl 2 he2 (Or.inr (Or.inl ⟨hcapeq, by decide, by decide⟩)) hb ref
            simp only [play_ne _ _ _ _ (by decide : (0 : Fin 5) ≠ 2), play_eq,
              play_ne _ _ _ _ (by decide : (2 : Fin 5) ≠ 0), play_ne _ _ _ _ (by decide : (4 : Fin 5) ≠ 2),
              play_ne _ _ _ _ (by decide : (4 : Fin 5) ≠ 0), play_ne _ _ _ _ (by decide : (3 : Fin 5) ≠ 2),
              play_ne _ _ _ _ (by decide : (3 : Fin 5) ≠ 0)]
            simp only [List.all_eq_true] at hchk
            exact hchk _ (absCol_play_black (by omega) (by omega) (by have := i.hj1; omega) (by have := i.hm; have := i.hj2; omega) hlt2)
          · -- Fallback to real col 4!
            have hlt4 : (R 4).length < 2 * m := by
              have hv := i.valid 4; have hne : (R 4).length ≠ 2 * m := fun h => by
                have h1 : SG.isFull c2 = true := absCol_full_iff.mpr h; rw [h1] at hnf; cases hnf
              omega
            have he4 : Legal (2 * m) (play R 0 .white) 4 := by
              show (play R 0 .white 4).length < 2 * m; rw [play_ne _ _ _ _ (by decide)]; exact hlt4
            refine ⟨4, he4, ?_⟩
            by_cases hb : HasFour (2 * m) (play (play R 0 .white) 4 .black) .black
            · exact Or.inl hb
            right
            apply blockC_mk_next i 0 hl 4 he4 (Or.inr (Or.inl ⟨hcapeq, by decide, by decide⟩)) hb ref
            simp only [play_ne _ _ _ _ (by decide : (0 : Fin 5) ≠ 4), play_eq,
              play_ne _ _ _ _ (by decide : (2 : Fin 5) ≠ 4), play_ne _ _ _ _ (by decide : (2 : Fin 5) ≠ 0),
              play_ne _ _ _ _ (by decide : (4 : Fin 5) ≠ 0), play_ne _ _ _ _ (by decide : (3 : Fin 5) ≠ 4),
              play_ne _ _ _ _ (by decide : (3 : Fin 5) ≠ 0)]
            simp only [List.all_eq_true] at hchk
            exact hchk _ (absCol_play_black (by omega) (by omega) (by have := i.hj1; omega) (by have := i.hm; have := i.hj2; omega) hlt4)
  · -- c = 1: impossible
    exact absurd rfl hc1
  · -- c = 2
    by_cases hcap : (R 2).length + 1 < 2 * m
    · have he2 : Legal (2 * m) (play R 2 .white) 2 := by
        show (play R 2 .white 2).length < 2 * m; rw [play_len]; simp; omega
      refine ⟨2, he2, ?_⟩
      by_cases hb : HasFour (2 * m) (play (play R 2 .white) 2 .black) .black
      · exact Or.inl hb
      right
      apply blockC_mk_next i 2 hl 2 he2 (Or.inl rfl) hb ref
      simp only [play_eq, play_ne _ _ _ _ (by decide : (0 : Fin 5) ≠ 2),
        play_ne _ _ _ _ (by decide : (4 : Fin 5) ≠ 2), play_ne _ _ _ _ (by decide : (3 : Fin 5) ≠ 2)]
      have hp := absCol_play_pair (H := 2 * m) (crit := 2 * j) (l := R 2)
        (by omega) (by omega) (by have := i.hj1; omega) (by have := i.hm; have := i.hj2; omega) hcap
      dsimp only at hp
      have hceq : absCol (2 * m) (2 * j) (R 2) = c1 := rfl
      rw [hceq] at hp
      have hne0 : c1 ≠ 0 := by
        intro h0; have := (absCol_zero_iff (by have := i.hm; omega)).mp h0; have := i.c2_bot.1; omega
      have hne1 : c1 ≠ 1 := by
        intro h1; have := ((absCol_one_iff (by have := i.hm; omega)).mp h1).1; have := i.c2_bot.1; omega
      rcases hp with heq | ⟨ha, -⟩ | ⟨ha, -⟩ | ⟨ha, hb'⟩ | ⟨ha, hb' | hb'⟩ | ⟨ha, hb'⟩ | ⟨ha, hb'⟩
      · rw [heq]; exact hinS
      · exact absurd ha hne0
      · exact absurd ha hne1
      · rw [hb']; rw [ha] at hCr1; exact hCr1
      · rw [hb']; rw [ha] at hCr1; exact hCr1
      · rw [hb']; rw [ha] at hFl1; exact hFl1
      · rw [hb']; rw [ha] at hFl1; exact hFl1
      · rw [hb']; rw [ha] at hFl1; exact hFl1
    · -- Cap on col 2!
      have hl' : (R 2).length < 2 * m := hl
      have hcapeq : (R 2).length + 1 = 2 * m := by omega
      have hcp := absCol_cap (H := 2 * m) (crit := 2 * j) (by omega) (by have := i.hj1; omega) (by have := i.hm; have := i.hj2; omega) hcapeq
      have hchk : SG.checkFb c0 (absCol (2 * m) (2 * j) (R 2 ++ [.white])) c2 c4f ref = true := by
        rcases hcp with ⟨h4, h8⟩ | ⟨h5, h9⟩
        · rw [h8]; have h4' : c1 = 4 := h4; rw [h4'] at hCp1; exact hCp1
        · rw [h9]; have h5' : c1 = 5 := h5; rw [h5'] at hCp1; exact hCp1
      set c1' := absCol (2 * m) (2 * j) (R 2 ++ [.white])
      have hc1'f : SG.isFull c1' = true := by
        rcases hcp with ⟨-, h8⟩ | ⟨-, h9⟩
        · simp [c1', h8, SG.isFull]
        · simp [c1', h9, SG.isFull]
      unfold SG.checkFb at hchk
      cases hch : SG.chooseFb c0 c1' c2 with
      | none =>
        rw [hch] at hchk; exfalso; apply hfull; intro d
        have hch_none : SG.isFull c0 = true ∧ SG.isFull c2 = true := by
          unfold SG.chooseFb at hch
          cases hf0 : SG.isFull c0 <;> cases hf2 : SG.isFull c2 <;> simp [hc1'f, hf0, hf2] at hch <;> try (split_ifs at hch <;> simp at hch)
          exact ⟨rfl, rfl⟩
        obtain rfl | rfl | rfl | rfl | rfl := fin5_cases d
        · rw [play_ne _ _ _ _ (by decide)]; exact absCol_full_iff.mp hch_none.1
        · rw [play_ne _ _ _ _ (by decide), i.col1]; exact wall_full_len m (by have := i.hm; omega)
        · rw [play_eq]; simp; omega
        · rw [play_ne _ _ _ _ (by decide)]; exact of_decide_eq_true hchk
        · rw [play_ne _ _ _ _ (by decide)]; exact absCol_full_iff.mp hch_none.2
      | some d =>
        rw [hch] at hchk
        have hd_cases : (d = 0 ∧ SG.isFull c0 = false) ∨ (d = 2 ∧ SG.isFull c2 = false) := by
          unfold SG.chooseFb at hch
          cases hf0 : SG.isFull c0 <;> cases hf2 : SG.isFull c2 <;> simp [hc1'f, hf0, hf2] at hch
          · split_ifs at hch <;> simp at hch <;> subst hch <;> simp
          · subst hch; simp
          · subst hch; simp
        rcases hd_cases with ⟨rfl, hnf⟩ | ⟨rfl, hnf⟩
        · have hlt0 : (R 0).length < 2 * m := by
            have hv := i.valid 0; have hne : (R 0).length ≠ 2 * m := fun h => by
              have h1 : SG.isFull c0 = true := absCol_full_iff.mpr h; rw [h1] at hnf; cases hnf
            omega
          have he0 : Legal (2 * m) (play R 2 .white) 0 := by
            show (play R 2 .white 0).length < 2 * m; rw [play_ne _ _ _ _ (by decide)]; exact hlt0
          refine ⟨0, he0, ?_⟩
          by_cases hb : HasFour (2 * m) (play (play R 2 .white) 0 .black) .black
          · exact Or.inl hb
          right
          apply blockC_mk_next i 2 hl 0 he0 (Or.inr (Or.inl ⟨hcapeq, by decide, by decide⟩)) hb ref
          simp only [play_ne _ _ _ _ (by decide : (0 : Fin 5) ≠ 2), play_eq,
            play_ne _ _ _ _ (by decide : (2 : Fin 5) ≠ 0), play_ne _ _ _ _ (by decide : (4 : Fin 5) ≠ 2),
            play_ne _ _ _ _ (by decide : (4 : Fin 5) ≠ 0), play_ne _ _ _ _ (by decide : (3 : Fin 5) ≠ 2),
            play_ne _ _ _ _ (by decide : (3 : Fin 5) ≠ 0)]
          simp only [List.all_eq_true] at hchk
          exact hchk _ (absCol_play_black (by omega) (by omega) (by have := i.hj1; omega) (by have := i.hm; have := i.hj2; omega) hlt0)
        · have hlt4 : (R 4).length < 2 * m := by
            have hv := i.valid 4; have hne : (R 4).length ≠ 2 * m := fun h => by
              have h1 : SG.isFull c2 = true := absCol_full_iff.mpr h; rw [h1] at hnf; cases hnf
            omega
          have he4 : Legal (2 * m) (play R 2 .white) 4 := by
            show (play R 2 .white 4).length < 2 * m; rw [play_ne _ _ _ _ (by decide)]; exact hlt4
          refine ⟨4, he4, ?_⟩
          by_cases hb : HasFour (2 * m) (play (play R 2 .white) 4 .black) .black
          · exact Or.inl hb
          right
          apply blockC_mk_next i 2 hl 4 he4 (Or.inr (Or.inl ⟨hcapeq, by decide, by decide⟩)) hb ref
          simp only [play_ne _ _ _ _ (by decide : (0 : Fin 5) ≠ 4), play_ne _ _ _ _ (by decide : (0 : Fin 5) ≠ 2),
            play_eq, play_ne _ _ _ _ (by decide : (2 : Fin 5) ≠ 4), play_ne _ _ _ _ (by decide : (4 : Fin 5) ≠ 2),
            play_ne _ _ _ _ (by decide : (3 : Fin 5) ≠ 4), play_ne _ _ _ _ (by decide : (3 : Fin 5) ≠ 2)]
          simp only [List.all_eq_true] at hchk
          exact hchk _ (absCol_play_black (by omega) (by omega) (by have := i.hj1; omega) (by have := i.hm; have := i.hj2; omega) hlt4)
  · -- c = 3: even length, always cover!
    have hl' : (R 3).length < 2 * m := hl
    have he3 : Legal (2 * m) (play R 3 .white) 3 := by
      show (play R 3 .white 3).length < 2 * m; rw [play_len]; simp; have := i.c3_even.2; omega
    refine ⟨3, he3, ?_⟩
    by_cases hb : HasFour (2 * m) (play (play R 3 .white) 3 .black) .black
    · exact Or.inl hb
    right
    apply blockC_mk_next i 3 hl 3 he3 (Or.inl rfl) hb ref
    simp only [play_ne _ _ _ _ (by decide : (0 : Fin 5) ≠ 3), play_ne _ _ _ _ (by decide : (2 : Fin 5) ≠ 3),
      play_ne _ _ _ _ (by decide : (4 : Fin 5) ≠ 3), play_len]
    simp only [↓reduceIte]
    by_cases hfull3 : (R 3).length + 2 = 2 * m
    · have hc4f_f : c4f = false := decide_eq_false (by omega)
      rw [hc4f_f] at hFl3; simp at hFl3
      have : decide ((R 3).length + 1 + 1 = 2 * m) = true := decide_eq_true (by omega)
      rw [this]; exact hFl3
    · have : decide ((R 3).length + 1 + 1 = 2 * m) = c4f := by
        simp [c4f, show (R 3).length + 1 + 1 ≠ 2 * m by omega, show (R 3).length ≠ 2 * m by omega]
      rw [this]; exact hinS
  · -- c = 4 (symmetric to c = 0!)
    by_cases href : ref = true ∧ (R 4).length = 0 ∧ (R 0).length = 0
    · obtain ⟨hrefT, h4e, h0e⟩ := href
      have hc0z : c0 = 0 := (absCol_zero_iff (by have := i.hm; omega)).mpr h0e
      have hc2z : c2 = 0 := (absCol_zero_iff (by have := i.hm; omega)).mpr h4e
      have he0 : Legal (2 * m) (play R 4 .white) 0 := by
        show (play R 4 .white 0).length < 2 * m; rw [play_ne _ _ _ _ (by decide), h0e]; have := i.hm; omega
      refine ⟨0, he0, ?_⟩
      by_cases hb : HasFour (2 * m) (play (play R 4 .white) 0 .black) .black
      · exact Or.inl hb
      right
      apply blockC_mk_next i 4 hl 0 he0 (Or.inr (Or.inr (Or.inr ⟨rfl, h4e, rfl⟩))) hb false
      simp only [play_eq, play_ne _ _ _ _ (by decide : (0 : Fin 5) ≠ 4),
        play_ne _ _ _ _ (by decide : (2 : Fin 5) ≠ 0), play_ne _ _ _ _ (by decide : (2 : Fin 5) ≠ 4),
        play_ne _ _ _ _ (by decide : (4 : Fin 5) ≠ 0),
        play_ne _ _ _ _ (by decide : (3 : Fin 5) ≠ 0), play_ne _ _ _ _ (by decide : (3 : Fin 5) ≠ 4)]
      have h4_1 : absCol (2 * m) (2 * j + 2) (R 4 ++ [.white]) = 1 := by
        rw [absCol_one_iff (by have := i.hm; omega)]; exact ⟨by simp [h4e], by rw [stone_append, h4e]; simp⟩
      rw [h4_1]
      have hmem := absCol_play_black (H := 2 * m) (crit := 2 * j - 2) (l := R 0)
        (by omega) (by omega) (by have := i.hj1; omega) (by have := i.hm; have := i.hj2; omega) (by rw [h0e]; have := i.hm; omega)
      rw [hc2z, hrefT, hc0z] at hEm2
      simp only [beq_self_eq_true, and_self, ↓reduceIte, List.all_eq_true] at hEm2
      change absCol (2 * m) (2 * j - 2) (R 0 ++ [.black]) ∈ SG.fbOuts c0 at hmem
      rw [hc0z] at hmem
      exact hEm2 _ hmem
    · by_cases hcap : (R 4).length + 1 < 2 * m
      · have he4 : Legal (2 * m) (play R 4 .white) 4 := by
          show (play R 4 .white 4).length < 2 * m; rw [play_len]; simp; omega
        refine ⟨4, he4, ?_⟩
        by_cases hb : HasFour (2 * m) (play (play R 4 .white) 4 .black) .black
        · exact Or.inl hb
        right
        apply blockC_mk_next i 4 hl 4 he4 (Or.inl rfl) hb ref
        simp only [play_eq, play_ne _ _ _ _ (by decide : (0 : Fin 5) ≠ 4),
          play_ne _ _ _ _ (by decide : (2 : Fin 5) ≠ 4), play_ne _ _ _ _ (by decide : (3 : Fin 5) ≠ 4)]
        have hp := absCol_play_pair (H := 2 * m) (crit := 2 * j + 2) (l := R 4)
          (by omega) (by omega) (by have := i.hj1; omega) (by have := i.hm; have := i.hj2; omega) hcap
        dsimp only at hp
        have hceq : absCol (2 * m) (2 * j + 2) (R 4) = c2 := rfl
        rw [hceq] at hp
        rcases hp with heq | ⟨ha, hb'⟩ | ⟨ha, hb' | ⟨hcr2, -⟩⟩ | ⟨ha, hb'⟩ | ⟨ha, hb' | hb'⟩ | ⟨ha, hb'⟩ | ⟨ha, hb'⟩
        · rw [heq]; exact hinS
        · rw [hb']; rw [ha] at hEm2
          have hcond : ¬ (ref = true ∧ c0 = 0) := by
            rintro ⟨hr, h0z⟩
            exact href ⟨hr, (absCol_zero_iff (by have := i.hm; omega)).mp ha,
              (absCol_zero_iff (by have := i.hm; omega)).mp h0z⟩
          simpa [hcond] using hEm2
        · rw [hb']; rw [ha] at hSt2; exact hSt2
        · have := i.hj1; omega
        · rw [hb']; rw [ha] at hCr2; exact hCr2
        · rw [hb']; rw [ha] at hCr2; exact hCr2
        · rw [hb']; rw [ha] at hFl2; exact hFl2
        · rw [hb']; rw [ha] at hFl2; exact hFl2
        · rw [hb']; rw [ha] at hFl2; exact hFl2
      · have hl' : (R 4).length < 2 * m := hl
        have hcapeq : (R 4).length + 1 = 2 * m := by omega
        have hcp := absCol_cap (H := 2 * m) (crit := 2 * j + 2) (by omega) (by have := i.hj1; omega) (by have := i.hm; have := i.hj2; omega) hcapeq
        have hchk : SG.checkFb c0 c1 (absCol (2 * m) (2 * j + 2) (R 4 ++ [.white])) c4f ref = true := by
          rcases hcp with ⟨h4, h8⟩ | ⟨h5, h9⟩
          · rw [h8]; have h4' : c2 = 4 := h4; rw [h4'] at hCp2; exact hCp2
          · rw [h9]; have h5' : c2 = 5 := h5; rw [h5'] at hCp2; exact hCp2
        set c2' := absCol (2 * m) (2 * j + 2) (R 4 ++ [.white])
        have hc2'f : SG.isFull c2' = true := by
          rcases hcp with ⟨-, h8⟩ | ⟨-, h9⟩
          · simp [c2', h8, SG.isFull]
          · simp [c2', h9, SG.isFull]
        unfold SG.checkFb at hchk
        cases hch : SG.chooseFb c0 c1 c2' with
        | none =>
          rw [hch] at hchk; exfalso; apply hfull; intro d
          have hch_none : SG.isFull c0 = true ∧ SG.isFull c1 = true := by
            unfold SG.chooseFb at hch
            cases hf0 : SG.isFull c0 <;> cases hf1 : SG.isFull c1 <;> simp [hc2'f, hf0, hf1] at hch <;> try (split_ifs at hch <;> simp at hch)
            exact ⟨rfl, rfl⟩
          obtain rfl | rfl | rfl | rfl | rfl := fin5_cases d
          · rw [play_ne _ _ _ _ (by decide)]; exact absCol_full_iff.mp hch_none.1
          · rw [play_ne _ _ _ _ (by decide), i.col1]; exact wall_full_len m (by have := i.hm; omega)
          · rw [play_ne _ _ _ _ (by decide)]; exact absCol_full_iff.mp hch_none.2
          · rw [play_ne _ _ _ _ (by decide)]; exact of_decide_eq_true hchk
          · rw [play_eq]; simp; omega
        | some d =>
          rw [hch] at hchk
          have hd_cases : (d = 0 ∧ SG.isFull c0 = false) ∨ (d = 1 ∧ SG.isFull c1 = false) := by
            unfold SG.chooseFb at hch
            cases hf0 : SG.isFull c0 <;> cases hf1 : SG.isFull c1 <;> simp [hc2'f, hf0, hf1] at hch
            · split_ifs at hch <;> simp at hch <;> subst hch <;> simp
            · subst hch; simp
            · subst hch; simp
          rcases hd_cases with ⟨rfl, hnf⟩ | ⟨rfl, hnf⟩
          · have hlt0 : (R 0).length < 2 * m := by
              have hv := i.valid 0; have hne : (R 0).length ≠ 2 * m := fun h => by
                have h1 : SG.isFull c0 = true := absCol_full_iff.mpr h; rw [h1] at hnf; cases hnf
              omega
            have he0 : Legal (2 * m) (play R 4 .white) 0 := by
              show (play R 4 .white 0).length < 2 * m; rw [play_ne _ _ _ _ (by decide)]; exact hlt0
            refine ⟨0, he0, ?_⟩
            by_cases hb : HasFour (2 * m) (play (play R 4 .white) 0 .black) .black
            · exact Or.inl hb
            right
            apply blockC_mk_next i 4 hl 0 he0 (Or.inr (Or.inl ⟨hcapeq, by decide, by decide⟩)) hb ref
            simp only [play_eq, play_ne _ _ _ _ (by decide : (0 : Fin 5) ≠ 4),
              play_ne _ _ _ _ (by decide : (2 : Fin 5) ≠ 0), play_ne _ _ _ _ (by decide : (2 : Fin 5) ≠ 4),
              play_ne _ _ _ _ (by decide : (4 : Fin 5) ≠ 0), play_ne _ _ _ _ (by decide : (3 : Fin 5) ≠ 0),
              play_ne _ _ _ _ (by decide : (3 : Fin 5) ≠ 4)]
            simp only [List.all_eq_true] at hchk
            exact hchk _ (absCol_play_black (by omega) (by omega) (by have := i.hj1; omega) (by have := i.hm; have := i.hj2; omega) hlt0)
          · have hlt2 : (R 2).length < 2 * m := by
              have hv := i.valid 2; have hne : (R 2).length ≠ 2 * m := fun h => by
                have h1 : SG.isFull c1 = true := absCol_full_iff.mpr h; rw [h1] at hnf; cases hnf
              omega
            have he2 : Legal (2 * m) (play R 4 .white) 2 := by
              show (play R 4 .white 2).length < 2 * m; rw [play_ne _ _ _ _ (by decide)]; exact hlt2
            refine ⟨2, he2, ?_⟩
            by_cases hb : HasFour (2 * m) (play (play R 4 .white) 2 .black) .black
            · exact Or.inl hb
            right
            apply blockC_mk_next i 4 hl 2 he2 (Or.inr (Or.inl ⟨hcapeq, by decide, by decide⟩)) hb ref
            simp only [play_ne _ _ _ _ (by decide : (0 : Fin 5) ≠ 2), play_ne _ _ _ _ (by decide : (0 : Fin 5) ≠ 4),
              play_eq, play_ne _ _ _ _ (by decide : (2 : Fin 5) ≠ 4), play_ne _ _ _ _ (by decide : (4 : Fin 5) ≠ 2),
              play_ne _ _ _ _ (by decide : (3 : Fin 5) ≠ 2), play_ne _ _ _ _ (by decide : (3 : Fin 5) ≠ 4)]
            simp only [List.all_eq_true] at hchk
            exact hchk _ (absCol_play_black (by omega) (by omega) (by have := i.hj1; omega) (by have := i.hm; have := i.hj2; omega) hlt2)

/-- **Block C**: `D m j` is safe for all `m ≥ 4` and `2 ≤ j ≤ m - 2`. -/
theorem d_mid_safe (m j : Nat) (hm : 4 ≤ m) (hj1 : 2 ≤ j) (hj2 : j ≤ m - 2) :
    Safe (2 * m) (D m j) := by
  have hnb : ¬ HasFour (2 * m) (D m j) .black := by
    apply no_black_four_of_no_outer
    · intro r; simp [D, stone]
    · intro r; simp [D, stone]
    · intro d r ⟨h0, h1, h2, h3⟩
      obtain rfl | rfl | rfl | rfl | rfl := fin5_cases d
      · simp [D, stone] at h0
      · simp only [D, ofCols_1] at h0 h1; exact wall_full_no_two_black (by omega) ⟨h0, h1⟩
      · have hb3 := stone_bound _ _ _ h3; simp [D, centre] at hb3
      · simp only [D, ofCols_3] at h0 h1 h2 h3
        rw [stone_d_col3] at h0 h1 h2 h3
        by_cases h00 : r = 0
        · subst h00; simp [show 1 < 2 * j + 1 by omega] at h1
        · by_cases hlt1 : r < 2 * j + 1
          · rw [if_neg h00, if_pos hlt1] at h0
            by_cases hlt2 : r + 1 < 2 * j + 1
            · rw [if_neg (by omega), if_pos hlt2] at h1
              by_cases hp : r % 2 = 1
              · rw [if_pos hp] at h0; cases h0
              · rw [if_pos (by omega)] at h1; cases h1
            · rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)] at h2; cases h2
          · rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)] at h1; cases h1
      · simp [D, stone] at h0
  apply blockC_safe_inv
  refine ⟨hm, hj1, hj2, ⟨true, ?_⟩, ?_, hnb, ?_, rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have h0 : absCol (2 * m) (2 * j - 2) (D m j 0) = 0 := (absCol_zero_iff (by omega)).mpr rfl
    have h4 : absCol (2 * m) (2 * j + 2) (D m j 4) = 0 := (absCol_zero_iff (by omega)).mpr rfl
    have h2 : absCol (2 * m) (2 * j) (D m j 2) = 2 := by
      unfold absCol; simp [D, centre, show 3 ≠ 2 * m by omega, show 3 ≤ 2 * j by omega]
    have h3 : decide ((D m j 3).length = 2 * m) = false :=
      decide_eq_false (by rw [D, ofCols_3, col3_init_len]; omega)
    rw [h0, h2, h4, h3]; exact SG.init_inSafe
  · apply toMove_of_odd; rw [D, totalStones_ofCols]; simp [wb_length, centre]; omega
  · intro d; obtain rfl | rfl | rfl | rfl | rfl := fin5_cases d <;>
      simp [D, wb_length, centre] <;> omega
  · simp [D, centre, stone]
  · simp only [D, ofCols_3, col3_init_len]; omega
  · simp only [D, ofCols_3]
    refine ⟨?_, ?_, ?_⟩ <;> (rw [stone_d_col3]; simp [show 2 < 2 * j + 1 by omega, show 4 < 2 * j + 1 by omega])
  · intro r hr1 hr2 hr3; simp only [D, ofCols_3] at hr2 ⊢
    rw [col3_init_len] at hr2
    have : r = 2 * j + 1 := by omega
    subst this; rw [stone_d_col3]; simp
  · intro d; obtain rfl | rfl | rfl | rfl | rfl := fin5_cases d
    · simp [D]; rintro r ⟨h0, -, -⟩; simp [stone] at h0
    · simp only [D, ofCols_1]; exact noThreeW_wall_full m (by omega)
    · simp [D, centre]; rintro r ⟨h0, h1, -⟩; rcases r with _ | _ | _ | r <;> simp [stone] at h0 h1
    · simp only [D, ofCols_3]; rintro r ⟨h0, h1, -⟩
      rw [stone_d_col3] at h0 h1
      by_cases h00 : r = 0
      · subst h00; simp at h0
      · by_cases hlt1 : r < 2 * j + 1
        · rw [if_neg h00, if_pos hlt1] at h0
          by_cases hlt2 : r + 1 < 2 * j + 1
          · rw [if_neg (by omega), if_pos hlt2] at h1
            by_cases hp : r % 2 = 1
            · rw [if_neg (by omega)] at h1; cases h1
            · rw [if_neg hp] at h0; cases h0
          · rw [if_neg (by omega), if_neg hlt2] at h1
            by_cases heq : r + 1 = 2 * j + 1 <;> simp [heq] at h1
        · rw [if_neg h00, if_neg hlt1] at h0
          by_cases heq : r = 2 * j + 1 <;> simp [heq] at h0
    · simp [D]; rintro r ⟨h0, -, -⟩; simp [stone] at h0
  · intro d hd; obtain rfl | rfl | rfl | rfl | rfl := fin5_cases d
    · simp [D, NoTopWW]
    · simp [D, wb_length] at hd; omega
    · simp [D, centre, NoTopWW, stone]
    · rintro ⟨hge, h1, -⟩; simp only [D, ofCols_3, col3_init_len] at h1
      rw [stone_d_col3] at h1; simp [show 2 * j + 2 - 1 = 2 * j + 1 by omega] at h1
    · simp [D, NoTopWW]
  · intro d r he; obtain rfl | rfl | rfl | rfl | rfl := fin5_cases d
    · simp [D, Exceptional, stone] at he
    · simp only [D, ofCols_1, Exceptional] at he
      rcases wall_full_exc (by omega) he with rfl | rfl
      · exact Or.inl ⟨rfl, rfl⟩
      · exact Or.inr (Or.inl ⟨rfl, rfl⟩)
    · simp [D, centre, Exceptional] at he; rcases r with _ | _ | _ | r <;> simp [stone] at he
    · simp only [D, ofCols_3, Exceptional] at he
      obtain ⟨h1, h2⟩ := he
      rw [stone_d_col3] at h1
      rcases h2 with rfl | h2
      · simp at h1
      · by_cases h00 : r = 0
        · subst h00; simp at h1
        · by_cases hlt1 : r < 2 * j + 1
          · rw [if_neg h00, if_pos hlt1] at h1
            have hp : r % 2 = 1 := by by_contra h; rw [if_neg h] at h1; cases h1
            rw [stone_d_col3] at h2
            by_cases hr1 : r - 1 = 0
            · rw [if_pos hr1] at h2; cases h2
            · rw [if_neg hr1, if_pos (by omega), if_neg (by omega)] at h2; cases h2
          · rw [if_neg h00, if_neg hlt1] at h1
            by_cases heq : r = 2 * j + 1 <;> simp [heq] at h1
    · simp [D, Exceptional, stone] at he
  · intro d hd htop; obtain rfl | rfl | rfl | rfl | rfl := fin5_cases d
    · left; simp [D]
    · simp [D, wb_length] at hd; omega
    · simp [D, centre, stone] at htop
    · simp only [D, ofCols_3, col3_init_len] at htop
      rcases htop with h0 | hw
      · omega
      · rw [stone_d_col3] at hw; simp [show 2 * j + 2 - 1 = 2 * j + 1 by omega] at hw
    · right; simp [D]

end C4W5.STopZero
