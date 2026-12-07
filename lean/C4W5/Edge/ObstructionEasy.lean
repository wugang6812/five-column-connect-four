import C4W5.Edge.ObstructionCount
import C4W5.Theory.ClaimStretch
import LongThreat
import Mathlib.Tactic.FinCases

/-!
# Easy Cases, Small-3 Constant Trees, and Exact Non-Known Partition (`ObstructionEasy`)

Establishes for every `m ≥ 3` (`H = 2 * m`):
1. The exact algebraic partition `partition_non_known` of all bounded non-known seeds
   (`¬ known m s ∧ ¬ known m (rev s)`) into `EasyCase`, `Small3`, `SmallB2` (and mirror),
   `GroupBLt` (and mirror), and `GroupBGt` (and mirror).
2. `easy_case_safe`: Black avoids loss on every `EasyCase` seed via full board, 1-move
   diagonal wins (and mirror), or 1-move `C4W5.ClaimHyp`.
3. `small3_safe`: Black avoids loss on all four `Small3` seeds `(0,1,1,0)`, `(0,1,1,1)`,
   `(1,1,1,0)`, `(1,1,1,1)` uniformly for every `m ≥ 3` via fixed depth-3 exit trees
   ending in immediate Black four, `C4W5.ClaimHyp`, or `C4W5.LongThreat.Hyp`.
-/

namespace Grand.Obstructions
open Connect4 (Player opponent)
open Connect4.NarrowBoards
open Grand.Passive (Seed side)
set_option maxHeartbeats 4000000
set_option linter.deprecated false

/-! ## 1. Public Case Classification and Algebraic Partition -/

/-- Easy seeds solved immediately (full board, 1-move Claim, or 1-move Black diagonal win). -/
def EasyCase (m : Nat) (s : Seed) : Prop :=
  (s.a = m ∧ s.b = m ∧ s.c = m ∧ s.d = m) ∨
  (2 ≤ s.a ∧ 2 ≤ s.d) ∨
  s.b = 0 ∨
  s.c = 0 ∨
  (2 ≤ s.a ∧ s.c = 1) ∨
  (2 ≤ s.d ∧ s.b = 1) ∨
  (s.a < m ∧ ((s.a < s.b ∧ s.a + 1 < s.c) ∨ (2 ≤ s.a ∧ s.a ≤ s.b ∧ s.a ≤ s.c + 1))) ∨
  (s.d < m ∧ ((s.d < s.c ∧ s.d + 1 < s.b) ∨ (2 ≤ s.d ∧ s.d ≤ s.c ∧ s.d ≤ s.b + 1)))

def Small3 (s : Seed) : Prop :=
  s = ⟨0, 1, 1, 0⟩ ∨ s = ⟨0, 1, 1, 1⟩ ∨ s = ⟨1, 1, 1, 0⟩ ∨ s = ⟨1, 1, 1, 1⟩

def SmallB2 (s : Seed) : Prop :=
  s = ⟨0, 2, 1, 1⟩ ∨ s = ⟨1, 2, 1, 1⟩

def GroupBLt (m : Nat) (s : Seed) : Prop :=
  s.a ≤ 1 ∧ 2 ≤ s.b ∧ s.b < s.d ∧ s.d < m ∧ (s.c = 1 ∨ (s.c = 2 ∧ s.a = 1 ∧ 3 ≤ s.d))

def GroupBGt (m : Nat) (s : Seed) : Prop :=
  s.a ≤ 1 ∧ 3 ≤ s.b ∧ s.b < m ∧ 1 ≤ s.d ∧ s.d < s.b ∧ (s.c = 1 ∨ (s.c = 2 ∧ s.a = 1 ∧ 3 ≤ s.d))

private theorem partition_d_ge2 (m a b c d : Nat) (hm : 3 ≤ m)
    (ha : a ≤ m) (hb : b ≤ m) (hc : c ≤ m) (hd : d ≤ m)
    (hd2 : 2 ≤ d) (ha1 : a ≤ 1) (hb2 : 2 ≤ b) (hc1 : 1 ≤ c)
    (hnoL : ¬ (a < m ∧ ((a < b ∧ a + 1 < c) ∨ (2 ≤ a ∧ a ≤ b ∧ a ≤ c + 1))))
    (hnoR : ¬ (d < m ∧ ((d < c ∧ d + 1 < b) ∨ (2 ≤ d ∧ d ≤ c ∧ d ≤ b + 1))))
    (hnk : ¬ known m ⟨a, b, c, d⟩) :
    GroupBLt m ⟨a, b, c, d⟩ ∨ GroupBGt m ⟨a, b, c, d⟩ := by
  have hca : c ≤ a + 1 := by
    by_contra h
    exact hnoL ⟨by omega, Or.inl ⟨by omega, by omega⟩⟩
  have hc12 : c = 1 ∨ (c = 2 ∧ a = 1) := by omega
  have hdm : d < m := by
    by_contra h
    have hde : d = m := by omega
    apply hnk; left; unfold Grand.CapArithmetic.leftForms; dsimp only
    rcases hc12 with rfl | ⟨rfl, rfl⟩
    · by_cases ha0 : a = 0
      · subst ha0; exact Or.inl ⟨rfl, rfl, Or.inl ⟨hde, hb2⟩⟩
      · have hae : a = 1 := by omega
        subst hae; exact Or.inr (Or.inl ⟨rfl, rfl, hb2, hd2, Or.inr hde⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨rfl, rfl, Or.inr (Or.inl ⟨hde, hb2⟩)⟩))
  have hd3_if_c2 : c = 2 → 3 ≤ d := by
    intro hc2
    by_contra h
    have hde : d = 2 := by omega
    exact hnoR ⟨hdm, Or.inr ⟨hd2, by omega, by omega⟩⟩
  have hbm : b < m := by
    by_contra h
    have hbe : b = m := by omega
    apply hnk; left; unfold Grand.CapArithmetic.leftForms; dsimp only
    rcases hc12 with rfl | ⟨rfl, rfl⟩
    · by_cases ha0 : a = 0
      · subst ha0; exact Or.inl ⟨rfl, rfl, Or.inr ⟨hbe, by omega⟩⟩
      · have hae : a = 1 := by omega
        subst hae; exact Or.inr (Or.inl ⟨rfl, rfl, hb2, hd2, Or.inl hbe⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨rfl, rfl, Or.inr (Or.inr ⟨hbe, hd3_if_c2 rfl⟩)⟩))
  have hbd_ne : b ≠ d := by
    intro hbd
    apply hnk; right; refine ⟨hbd, ?_⟩
    unfold Grand.Cross.family; dsimp only
    rcases hc12 with rfl | ⟨rfl, rfl⟩
    · exact ⟨hbm, Or.inl ⟨ha1, rfl, hb2⟩⟩
    · exact ⟨hbm, Or.inr ⟨rfl, rfl, by have := hd3_if_c2 rfl; omega⟩⟩
  by_cases hlt : b < d
  · left
    unfold GroupBLt; dsimp only
    refine ⟨ha1, hb2, hlt, hdm, ?_⟩
    rcases hc12 with rfl | ⟨rfl, rfl⟩
    · exact Or.inl rfl
    · exact Or.inr ⟨rfl, rfl, hd3_if_c2 rfl⟩
  · right
    unfold GroupBGt; dsimp only
    refine ⟨ha1, by omega, hbm, by omega, by omega, ?_⟩
    rcases hc12 with rfl | ⟨rfl, rfl⟩
    · exact Or.inl rfl
    · exact Or.inr ⟨rfl, rfl, hd3_if_c2 rfl⟩

theorem partition_non_known (m : Nat) (hm : 3 ≤ m) (s : Seed) (hb : bounded m s)
    (hnk : ¬ known m s) (hnkr : ¬ known m (rev s)) :
    EasyCase m s ∨ Small3 s ∨ SmallB2 s ∨ SmallB2 (rev s) ∨
      GroupBLt m s ∨ GroupBLt m (rev s) ∨ GroupBGt m s ∨ GroupBGt m (rev s) := by
  rcases s with ⟨a, b, c, d⟩
  rcases hb with ⟨ha, hb', hc, hd⟩
  dsimp only at ha hb' hc hd
  by_cases he : EasyCase m ⟨a, b, c, d⟩
  · exact Or.inl he
  right
  have hno22 : ¬ (2 ≤ a ∧ 2 ≤ d) := fun h => he (Or.inr (Or.inl h))
  have hb1 : 1 ≤ b := by by_contra h; exact he (Or.inr (Or.inr (Or.inl (by dsimp; omega))))
  have hc1 : 1 ≤ c := by by_contra h; exact he (Or.inr (Or.inr (Or.inr (Or.inl (by dsimp; omega)))))
  have hnoa2c1 : ¬ (2 ≤ a ∧ c = 1) := fun h =>
    he (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))
  have hnod2b1 : ¬ (2 ≤ d ∧ b = 1) := fun h =>
    he (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))
  have hnoL : ¬ (a < m ∧ ((a < b ∧ a + 1 < c) ∨ (2 ≤ a ∧ a ≤ b ∧ a ≤ c + 1))) := fun h =>
    he (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))))
  have hnoR : ¬ (d < m ∧ ((d < c ∧ d + 1 < b) ∨ (2 ≤ d ∧ d ≤ c ∧ d ≤ b + 1))) := fun h =>
    he (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h)))))))
  clear he
  by_cases ha2 : 2 ≤ a
  · have hd1 : d ≤ 1 := by omega
    have hc2 : 2 ≤ c := by omega
    rcases partition_d_ge2 m d c b a hm hd hc hb' ha ha2 hd1 hc2 hb1 hnoR hnoL hnkr with hlt | hgt
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hlt))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr hgt)))))
  · by_cases hd2 : 2 ≤ d
    · have ha1 : a ≤ 1 := by omega
      have hb2 : 2 ≤ b := by omega
      rcases partition_d_ge2 m a b c d hm ha hb' hc hd hd2 ha1 hb2 hc1 hnoL hnoR hnk with hlt | hgt
      · exact Or.inr (Or.inr (Or.inr (Or.inl hlt)))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hgt)))))
    · have ha1 : a ≤ 1 := by omega
      have hd1 : d ≤ 1 := by omega
      by_cases hb1' : b = 1
      · by_cases hc1' : c = 1
        · left
          subst hb1'; subst hc1'
          have ha01 : a = 0 ∨ a = 1 := by omega
          have hd01 : d = 0 ∨ d = 1 := by omega
          rcases ha01 with rfl | rfl <;> rcases hd01 with rfl | rfl <;> simp [Small3]
        · have hc2 : 2 ≤ c := by omega
          have hae : a = 1 := by
            by_contra h
            exact hnoL ⟨by omega, Or.inl ⟨by omega, by omega⟩⟩
          have hcm : c < m := by
            by_contra h
            have hce : c = m := by omega
            apply hnkr; left; unfold Grand.CapArithmetic.leftForms; dsimp only [rev]
            by_cases hd0 : d = 0
            · subst hd0; exact Or.inl ⟨rfl, hb1', Or.inr ⟨hce, by omega⟩⟩
            · have hde : d = 1 := by omega
              subst hde; exact Or.inr (Or.inr (Or.inr ⟨rfl, hce, hb1', hae⟩))
          by_cases hc2' : c = 2
          · right; right; left
            subst hb1'; subst hae; subst hc2'
            have hd01 : d = 0 ∨ d = 1 := by omega
            rcases hd01 with rfl | rfl <;> simp [SmallB2, rev]
          · right; right; right; right; right; right
            unfold GroupBGt; dsimp only [rev]
            exact ⟨hd1, by omega, hcm, by omega, by omega, Or.inl hb1'⟩
      · by_cases hc1' : c = 1
        · have hb2 : 2 ≤ b := by omega
          have hde : d = 1 := by
            by_contra h
            exact hnoR ⟨by omega, Or.inl ⟨by omega, by omega⟩⟩
          have hbm : b < m := by
            by_contra h
            have hbe : b = m := by omega
            apply hnk; left; unfold Grand.CapArithmetic.leftForms; dsimp only
            by_cases ha0 : a = 0
            · subst ha0; exact Or.inl ⟨rfl, hc1', Or.inr ⟨hbe, by omega⟩⟩
            · have hae : a = 1 := by omega
              subst hae; exact Or.inr (Or.inr (Or.inr ⟨rfl, hbe, hc1', hde⟩))
          by_cases hb2' : b = 2
          · right; left
            subst hc1'; subst hde; subst hb2'
            have ha01 : a = 0 ∨ a = 1 := by omega
            rcases ha01 with rfl | rfl <;> simp [SmallB2]
          · right; right; right; right; right; left
            unfold GroupBGt; dsimp only
            exact ⟨ha1, by omega, hbm, by omega, by omega, Or.inl hc1'⟩
        · exfalso
          have hb2 : 2 ≤ b := by omega
          have hc2 : 2 ≤ c := by omega
          have hae : a = 1 := by
            by_contra h; exact hnoL ⟨by omega, Or.inl ⟨by omega, by omega⟩⟩
          have hde : d = 1 := by
            by_contra h; exact hnoR ⟨by omega, Or.inl ⟨by omega, by omega⟩⟩
          have hce : c = 2 := by
            by_contra h; exact hnoL ⟨by omega, Or.inl ⟨by omega, by omega⟩⟩
          have hbe : b = 2 := by
            by_contra h; exact hnoR ⟨by omega, Or.inl ⟨by omega, by omega⟩⟩
          apply hnk; left; unfold Grand.CapArithmetic.leftForms; dsimp only
          exact Or.inr (Or.inr (Or.inl ⟨hae, hce, Or.inl ⟨hbe, hde⟩⟩))

/-! ## 2. Basic Properties of `capped m s` and `easy_case_safe` -/

private theorem safe_of_boardFull {H : Nat} {B : Board 5}
    (hnw : ¬ HasFour H B .white) (hfull : BoardFull H B) : C4W5.Safe H B := by
  intro k
  cases k with
  | zero => exact hnw
  | succ _ => exact ⟨hnw, Or.inr (Or.inl hfull)⟩

private theorem safe_of_blackFour {H : Nat} {B : Board 5}
    (hnw : ¬ HasFour H B .white) (hwin : HasFour H B .black) : C4W5.Safe H B := by
  intro k
  cases k with
  | zero => exact hnw
  | succ _ => exact ⟨hnw, Or.inl hwin⟩

private theorem capped_len (m : Nat) (s : Seed) (c : Fin 5) :
    (capped m s c).length = Grand.Passive.base s m c := by
  simp [capped, Grand.Passive.board]

private theorem capped_valid {m : Nat} {s : Seed} (hb : bounded m s) :
    Valid (2 * m) (capped m s) := by
  rcases hb with ⟨ha, hb', hc, hd⟩
  intro c
  rw [capped_len]
  fin_cases c <;> simp [Grand.Passive.base, Grand.Passive.side] <;> omega

private theorem capped_toMove (m : Nat) (s : Seed) : toMove (capped m s) = .black := by
  have htot : totalStones (capped m s) = 2 * (s.a + s.b + m + s.c + s.d) := by
    simp [totalStones, Fin.sum_univ_five, capped, Grand.Passive.board,
      Grand.Passive.base, Grand.Passive.side]
    omega
  simp [toMove, htot]

private def covColor (c : Fin 5) (r : Nat) : Player :=
  if (c.val = 2) ↔ (r % 2 = 0) then .black else .white

private theorem covColor_eq_iff (c₁ c₂ : Fin 5) (r₁ r₂ : Nat) :
    covColor c₁ r₁ = covColor c₂ r₂ ↔
      (((c₁.val = 2) ↔ (r₁ % 2 = 0)) ↔ ((c₂.val = 2) ↔ (r₂ % 2 = 0))) := by
  unfold covColor
  by_cases h₁ : (c₁.val = 2) ↔ (r₁ % 2 = 0) <;>
    by_cases h₂ : (c₂.val = 2) ↔ (r₂ % 2 = 0) <;>
    simp [h₁, h₂]

private theorem capped_stone (m : Nat) (s : Seed) (c : Fin 5) (r : Nat)
    (hr : r < (capped m s c).length) :
    stone (capped m s c) r = some (covColor c r) := by
  rw [capped_len] at hr
  change stone (Grand.Passive.word s c.val (Grand.Passive.base s m c)) r = some (covColor c r)
  rw [Grand.Passive.stone_word s c.val (Grand.Passive.base s m c) r hr]
  congr 1
  unfold covColor Grand.Passive.ink Grand.Passive.colorB Grand.Passive.band
  fin_cases c <;> simp [Grand.Passive.base, Grand.Passive.side] at hr ⊢ <;>
    (split_ifs <;> first | rfl | omega)

private theorem capped_cell_cov {m : Nat} {s : Seed} {x y : Int} {p : Player}
    (hs : cellAtInt (2 * m) (capped m s) x y = some p) :
    ∃ c : Fin 5, x = (c.val : Int) ∧ 0 ≤ y ∧ y < (2 * m : Int) ∧ covColor c y.toNat = p := by
  obtain ⟨c, rfl, hy, hH, hst⟩ := cellAtInt_some hs
  have hlt := stone_bound (capped m s c) y.toNat p hst
  rw [capped_stone m s c y.toNat hlt] at hst
  cases hst
  exact ⟨c, rfl, hy, hH, rfl⟩

private theorem capped_noDir {m : Nat} {s : Seed} (p : Player) (x y dx dy : Int)
    (dir : (dx = 0 ∧ dy = 1) ∨ (dx = 1 ∧ (dy = 0 ∨ dy = 1 ∨ dy = -1))) :
    ¬ HasFourDir (2 * m) (capped m s) p x y dx dy := by
  intro hd
  obtain ⟨c0, hx0, hy0, _, hp0⟩ := capped_cell_cov (by simpa using hd 0)
  obtain ⟨c1, hx1, hy1, _, hp1⟩ := capped_cell_cov (by simpa using hd 1)
  obtain ⟨c2, hx2, hy2, _, hp2⟩ := capped_cell_cov (by simpa using hd 2)
  obtain ⟨c3, hx3, hy3, _, hp3⟩ := capped_cell_cov (by simpa using hd 3)
  have h01 := (covColor_eq_iff c0 c1 _ _).mp (hp0.trans hp1.symm)
  have h12 := (covColor_eq_iff c1 c2 _ _).mp (hp1.trans hp2.symm)
  have h23 := (covColor_eq_iff c2 c3 _ _).mp (hp2.trans hp3.symm)
  rcases dir with ⟨rfl, rfl⟩ | ⟨rfl, rfl | rfl | rfl⟩
  · have : c0.val = c1.val := by omega
    have : (y + 1).toNat = y.toNat + 1 := by omega
    omega
  · have := c0.isLt; have := c3.isLt
    have : c1.val = c0.val + 1 := by omega
    have : c2.val = c0.val + 2 := by omega
    have : c0.val = 0 ∨ c0.val = 1 := by omega
    rcases this with h | h <;> omega
  · have := c0.isLt; have := c3.isLt
    have : c1.val = c0.val + 1 := by omega
    have : c2.val = c0.val + 2 := by omega
    have : c3.val = c0.val + 3 := by omega
    have : (y + 1).toNat = y.toNat + 1 := by omega
    have : (y + 3).toNat = (y + 2).toNat + 1 := by omega
    have : c0.val = 0 ∨ c0.val = 1 := by omega
    rcases this with h | h <;> omega
  · have := c0.isLt; have := c3.isLt
    have : c1.val = c0.val + 1 := by omega
    have : c2.val = c0.val + 2 := by omega
    have : c3.val = c0.val + 3 := by omega
    have : y.toNat = (y + -1).toNat + 1 := by omega
    have : (y + 2 * -1).toNat = (y + 3 * -1).toNat + 1 := by omega
    have : c0.val = 0 ∨ c0.val = 1 := by omega
    rcases this with h | h <;> omega

private theorem capped_no_four {m : Nat} {s : Seed} (p : Player) :
    ¬ HasFour (2 * m) (capped m s) p := by
  rintro (⟨x, y, hd⟩ | ⟨x, y, hd⟩ | ⟨x, y, hd⟩ | ⟨x, y, hd⟩)
  all_goals exact capped_noDir p x y _ _ (by decide) hd

private theorem capped_cell_black {m : Nat} {s : Seed} (hb : bounded m s)
    (c : Fin 5) (r : Nat) (hr : r < (capped m s c).length)
    (hcol : (c.val = 2) ↔ (r % 2 = 0)) :
    cellAtInt (2 * m) (capped m s) (c.val : Int) (r : Int) = some .black := by
  have hv := capped_valid hb c
  rw [C4W5.cellAtInt_fin _ c _ (by omega) (by omega)]
  simp only [Int.toNat_natCast]
  rw [capped_stone m s c r hr]
  simp [covColor, hcol]

private theorem play_self_cell {H : Nat} {B : Board 5} (q : Fin 5) (hl : Legal H B q) (p : Player) :
    cellAtInt H (play B q p) (q.val : Int) ((B q).length : Int) = some p := by
  have hlt : (B q).length < H := hl
  rw [C4W5.cellAtInt_fin _ q _ (by omega) (by omega)]
  simp only [Int.toNat_natCast]
  rw [play_eq, stone_append, if_neg (by omega), if_pos rfl]

private theorem left_diag_win_safe {m : Nat} {s : Seed} (hb : bounded m s)
    (ha : s.a < m)
    (hdiag : (s.a < s.b ∧ s.a + 1 < s.c) ∨ (2 ≤ s.a ∧ s.a ≤ s.b ∧ s.a ≤ s.c + 1)) :
    CanAvoidLoss (2 * m) .black (capped m s) := by
  rcases hb with ⟨ha', hb', hc', hd'⟩
  have hbd : bounded m s := ⟨ha', hb', hc', hd'⟩
  have hl0 : Legal (2 * m) (capped m s) 0 := by
    unfold Legal; rw [capped_len]; simp [Grand.Passive.base, Grand.Passive.side]; omega
  apply C4W5.safe_black_step (capped_toMove m s) hl0
  have hnw : ¬ HasFour (2 * m) (play (capped m s) 0 .black) .white :=
    fun hf => capped_no_four .white (C4W5.hasFour_play_other (by decide) hf)
  apply safe_of_blackFour hnw
  have hlen0 : (capped m s 0).length = 2 * s.a := by
    rw [capped_len]; simp [Grand.Passive.base, Grand.Passive.side]
  have hlen1 : (capped m s 1).length = 2 * s.b := by
    rw [capped_len]; simp [Grand.Passive.base, Grand.Passive.side]
  have hlen2 : (capped m s 2).length = 2 * m := by
    rw [capped_len]; simp [Grand.Passive.base]
  have hlen3 : (capped m s 3).length = 2 * s.c := by
    rw [capped_len]; simp [Grand.Passive.base, Grand.Passive.side]
  rcases hdiag with ⟨hab, hac⟩ | ⟨ha2, hab, hac⟩
  · refine Or.inr (Or.inr (Or.inl ⟨0, (2 * s.a : Int), fun i => ?_⟩))
    fin_cases i
    · have h := play_self_cell (H := 2 * m) (B := capped m s) 0 hl0 .black
      rw [hlen0] at h
      simpa using h
    · have h := C4W5.cell_play_mono
        (capped_cell_black hbd 1 (2 * s.a + 1) (by omega) (by omega)) 0 .black
      convert h using 2 <;> push_cast <;> omega
    · have h := C4W5.cell_play_mono
        (capped_cell_black hbd 2 (2 * s.a + 2) (by omega) (by omega)) 0 .black
      convert h using 2 <;> push_cast <;> omega
    · have h := C4W5.cell_play_mono
        (capped_cell_black hbd 3 (2 * s.a + 3) (by omega) (by omega)) 0 .black
      convert h using 2 <;> push_cast <;> omega
  · refine Or.inr (Or.inr (Or.inr ⟨0, (2 * s.a : Int), fun i => ?_⟩))
    fin_cases i
    · have h := play_self_cell (H := 2 * m) (B := capped m s) 0 hl0 .black
      rw [hlen0] at h
      simpa using h
    · have h := C4W5.cell_play_mono
        (capped_cell_black hbd 1 (2 * s.a - 1) (by omega) (by omega)) 0 .black
      convert h using 2 <;> push_cast <;> omega
    · have h := C4W5.cell_play_mono
        (capped_cell_black hbd 2 (2 * s.a - 2) (by omega) (by omega)) 0 .black
      convert h using 2 <;> push_cast <;> omega
    · have h := C4W5.cell_play_mono
        (capped_cell_black hbd 3 (2 * s.a - 3) (by omega) (by omega)) 0 .black
      convert h using 2 <;> push_cast <;> omega

private theorem play_capped_white_stone {m : Nat} {s : Seed} {q c : Fin 5} {r : Nat}
    (hs : stone (play (capped m s) q .black c) r = some .white) :
    stone (capped m s c) r = some .white := by
  by_cases hcq : c = q
  · subst hcq
    rw [play_eq] at hs
    exact stone_append_other (by decide) hs
  · rwa [play_ne _ _ _ _ hcq] at hs

private theorem play_capped_no_white_pair {m : Nat} {s : Seed} {q c : Fin 5} {r : Nat}
    (h0 : stone (play (capped m s) q .black c) r = some .white)
    (h1 : stone (play (capped m s) q .black c) (r + 1) = some .white) : False := by
  have w0 := play_capped_white_stone h0
  have w1 := play_capped_white_stone h1
  have lt0 := stone_bound _ _ _ w0
  have lt1 := stone_bound _ _ _ w1
  rw [capped_stone m s c r lt0] at w0
  rw [capped_stone m s c (r + 1) lt1] at w1
  have heq := (covColor_eq_iff c c r (r + 1)).mp (Option.some.inj (w0.trans w1.symm))
  omega

private theorem play_capped_source_row0 {m : Nat} (hm : 3 ≤ m) {s : Seed} {q c : Fin 5}
    (hq2 : q ≠ 2) {r : Nat}
    (hcell : C4W5.Exceptional (play (capped m s) q .black) c r ∨
      C4W5.PotExc (2 * m) (play (capped m s) q .black) c r) :
    r = 0 ∧ c ≠ 2 := by
  have hcol2_not_white0 : stone (play (capped m s) q .black 2) 0 ≠ some .white := by
    intro h1
    have w0 := play_capped_white_stone h1
    have hlt : 0 < (capped m s 2).length := by
      rw [capped_len]; simp [Grand.Passive.base]; omega
    rw [capped_stone m s 2 0 hlt] at w0
    simp [covColor] at w0
  rcases hcell with ⟨h1, hr0 | hprev⟩ | hP
  · refine ⟨hr0, ?_⟩
    rintro rfl
    subst hr0
    exact hcol2_not_white0 h1
  · by_cases hr0 : r = 0
    · refine ⟨hr0, ?_⟩
      rintro rfl
      subst hr0
      exact hcol2_not_white0 h1
    · exfalso
      have : r - 1 + 1 = r := by omega
      exact play_capped_no_white_pair hprev (this ▸ h1)
  · by_cases hcq : c = q
    · subst hcq
      exact (C4W5.not_exc_top_black hP).elim
    · obtain ⟨rfl, hlt, h0 | htop⟩ := hP
      · rw [play_ne _ _ _ _ hcq] at h0 hlt ⊢
        refine ⟨h0, ?_⟩
        rintro rfl
        rw [capped_len] at h0
        simp [Grand.Passive.base] at h0
        omega
      · exfalso
        rw [play_ne _ _ _ _ hcq] at htop hlt
        have hc2 : c ≠ 2 := by
          rintro rfl
          rw [capped_len] at hlt
          simp [Grand.Passive.base] at hlt
        have hlen := capped_len m s c
        have hne0 : (capped m s c).length ≠ 0 := by
          intro hz
          have hnil : capped m s c = [] := List.eq_nil_of_length_eq_zero hz
          rw [hnil] at htop; simp [stone] at htop
        have hbl : stone (capped m s c) ((capped m s c).length - 1) = some .black := by
          rw [capped_stone m s c _ (by omega)]
          unfold covColor
          have hev : (capped m s c).length % 2 = 0 := by
            rw [hlen]; fin_cases c <;> simp_all [Grand.Passive.base, Grand.Passive.side]
          have hne2 : c.val ≠ 2 := fun h => hc2 (Fin.ext h)
          have hodd : ((capped m s c).length - 1) % 2 = 1 := by omega
          simp [hne2, hodd]
        rw [hbl] at htop
        cases htop

private theorem four_cases (i : Fin 4) : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by
  fin_cases i <;> decide

private theorem capped_one_move_claim {m : Nat} (hm : 3 ≤ m) {s : Seed} (hb : bounded m s)
    (q : Fin 5) (hq2 : q ≠ 2) (hl : Legal (2 * m) (capped m s) q)
    (hDL : 2 ≤ s.a ∨ (q = 1 ∧ s.b ≤ 1) ∨ (q = 3 ∧ s.c = 0))
    (hDR : 2 ≤ s.d ∨ (q = 3 ∧ s.c ≤ 1) ∨ (q = 1 ∧ s.b = 0)) :
    CanAvoidLoss (2 * m) .black (capped m s) := by
  apply C4W5.safe_black_step (capped_toMove m s) hl
  have hnw : ¬ HasFour (2 * m) (play (capped m s) q .black) .white :=
    fun hf => capped_no_four .white (C4W5.hasFour_play_other (by decide) hf)
  by_cases hwin : HasFour (2 * m) (play (capped m s) q .black) .black
  · exact safe_of_blackFour hnw hwin
  have hvB : Valid (2 * m) (capped m s) := capped_valid hb
  have hvR : Valid (2 * m) (play (capped m s) q .black) := play_valid hvB hl
  have hlenB2 : (capped m s 2).length = 2 * m := by rw [capped_len]; simp [Grand.Passive.base]
  have hlenB0 : (capped m s 0).length = 2 * s.a := by rw [capped_len]; simp [Grand.Passive.base, Grand.Passive.side]
  have hlenB1 : (capped m s 1).length = 2 * s.b := by rw [capped_len]; simp [Grand.Passive.base, Grand.Passive.side]
  have hlenB3 : (capped m s 3).length = 2 * s.c := by rw [capped_len]; simp [Grand.Passive.base, Grand.Passive.side]
  have hlenB4 : (capped m s 4).length = 2 * s.d := by rw [capped_len]; simp [Grand.Passive.base, Grand.Passive.side]
  have hRq_len : (play (capped m s) q .black q).length = (capped m s q).length + 1 := by
    simp [play_eq]
  have hBq_even : (capped m s q).length % 2 = 0 := by
    rcases Grand.Cross.five q with rfl | rfl | rfl | rfl | rfl
    · omega
    · omega
    · exact (hq2 rfl).elim
    · omega
    · omega
  have hcell20 : cellAtInt (2 * m) (play (capped m s) q .black) 2 0 = some .black :=
    C4W5.cell_play_mono (capped_cell_black hb 2 0 (by omega) (by decide)) q .black
  have hcell22 : cellAtInt (2 * m) (play (capped m s) q .black) 2 2 = some .black :=
    C4W5.cell_play_mono (capped_cell_black hb 2 2 (by omega) (by decide)) q .black
  have hDL_ok : C4W5.LineOK (2 * m) (play (capped m s) q .black) q
      (play (capped m s) q .black q).length 0 3 (-1) := by
    rcases hDL with ha2 | ⟨rfl, hb1⟩ | ⟨rfl, hc0⟩
    · refine ⟨0, Or.inl ?_⟩
      have h := C4W5.cell_play_mono (capped_cell_black hb 0 3 (by omega) (by decide)) q .black
      simpa using h
    · by_cases hb0 : s.b = 0
      · refine ⟨1, Or.inr (Or.inl ?_)⟩
        unfold C4W5.Claimed
        rw [hRq_len, hlenB1, hb0]
        norm_num
      · have hbe : s.b = 1 := by omega
        refine ⟨1, Or.inl ?_⟩
        have h := play_self_cell (H := 2 * m) (B := capped m s) 1 hl .black
        rw [hlenB1, hbe] at h
        simpa using h
    · refine ⟨3, Or.inl ?_⟩
      have h := play_self_cell (H := 2 * m) (B := capped m s) 3 hl .black
      rw [hlenB3, hc0] at h
      simpa using h
  have hDR_ok : C4W5.LineOK (2 * m) (play (capped m s) q .black) q
      (play (capped m s) q .black q).length 1 0 1 := by
    rcases hDR with hd2 | ⟨rfl, hc1⟩ | ⟨rfl, hb0⟩
    · refine ⟨3, Or.inl ?_⟩
      have h := C4W5.cell_play_mono (capped_cell_black hb 4 3 (by omega) (by decide)) q .black
      simpa using h
    · by_cases hc0 : s.c = 0
      · refine ⟨2, Or.inr (Or.inl ?_)⟩
        unfold C4W5.Claimed
        rw [hRq_len, hlenB3, hc0]
        norm_num
      · have hce : s.c = 1 := by omega
        refine ⟨2, Or.inl ?_⟩
        have h := play_self_cell (H := 2 * m) (B := capped m s) 3 hl .black
        rw [hlenB3, hce] at h
        simpa using h
    · refine ⟨0, Or.inl ?_⟩
      have h := play_self_cell (H := 2 * m) (B := capped m s) 1 hl .black
      rw [hlenB1, hb0] at h
      simpa using h
  refine C4W5.claimHyp_safe (q := q) ?_ (C4W5.toMove_play_black (capped_toMove m s) q) hnw hwin
  refine ⟨by omega, hvR, ?_, ?_, ?_⟩
  · have := hvR q; omega
  · intro c _ ⟨h3, hw1, hw2, _⟩
    have : (play (capped m s) q .black c).length - 2 + 1 =
        (play (capped m s) q .black c).length - 1 := by omega
    exact play_capped_no_white_pair hw2 (this ▸ hw1)
  · intro c r hcell
    obtain ⟨rfl, hc2⟩ := play_capped_source_row0 hm hq2 hcell
    intro dy hdy i
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hdy
    rcases hdy with rfl | rfl | rfl
    · rcases Grand.Cross.five c with rfl | rfl | rfl | rfl | rfl <;>
        rcases four_cases i with rfl | rfl | rfl | rfl
      all_goals try exact (hc2 rfl).elim
      all_goals first
        | (refine ⟨0, Or.inr (Or.inr ?_)⟩; omega)
        | (refine ⟨3, Or.inr (Or.inr ?_)⟩; omega)
        | (refine ⟨2, Or.inl ?_⟩; simpa using hcell20)
        | (refine ⟨1, Or.inl ?_⟩; simpa using hcell20)
    · rcases four_cases i with rfl | rfl | rfl | rfl
      · rcases Grand.Cross.five c with rfl | rfl | rfl | rfl | rfl
        · refine ⟨2, Or.inl ?_⟩; simpa using hcell22
        · simpa using hDR_ok
        · exact (hc2 rfl).elim
        · refine ⟨3, Or.inr (Or.inr ?_)⟩; omega
        · refine ⟨3, Or.inr (Or.inr ?_)⟩; omega
      · refine ⟨0, Or.inr (Or.inr ?_)⟩; omega
      · refine ⟨0, Or.inr (Or.inr ?_)⟩; omega
      · refine ⟨0, Or.inr (Or.inr ?_)⟩; omega
    · rcases four_cases i with rfl | rfl | rfl | rfl
      · refine ⟨3, Or.inr (Or.inr ?_)⟩; omega
      · refine ⟨3, Or.inr (Or.inr ?_)⟩; omega
      · refine ⟨3, Or.inr (Or.inr ?_)⟩; omega
      · rcases Grand.Cross.five c with rfl | rfl | rfl | rfl | rfl
        · refine ⟨0, Or.inr (Or.inr ?_)⟩; omega
        · refine ⟨0, Or.inr (Or.inr ?_)⟩; omega
        · exact (hc2 rfl).elim
        · simpa using hDL_ok
        · refine ⟨1, Or.inl ?_⟩; simpa using hcell22

theorem easy_case_safe {m : Nat} (hm : 3 ≤ m) {s : Seed} (hb : bounded m s) (he : EasyCase m s) :
    CanAvoidLoss (2 * m) .black (capped m s) := by
  by_cases hfull : s.a = m ∧ s.b = m ∧ s.c = m ∧ s.d = m
  · apply safe_of_boardFull (capped_no_four .white)
    intro c
    rw [capped_len]
    fin_cases c <;> simp [Grand.Passive.base, Grand.Passive.side, hfull]
  rcases he with h | ⟨ha2, hd2⟩ | hb0 | hc0 | ⟨ha2, hc1⟩ | ⟨hd2, hb1⟩ | ⟨ha, hdiag⟩ | ⟨hd, hdiag⟩
  · exact (hfull h).elim
  · rcases hb with ⟨ha', hb', hc', hd'⟩
    have hbd : bounded m s := ⟨ha', hb', hc', hd'⟩
    have hnot : s.a < m ∨ s.b < m ∨ s.c < m ∨ s.d < m := by omega
    rcases hnot with hlt | hlt | hlt | hlt
    · exact capped_one_move_claim hm hbd 0 (by decide)
        (by unfold Legal; rw [capped_len]; simp [Grand.Passive.base, Grand.Passive.side]; omega)
        (Or.inl ha2) (Or.inl hd2)
    · exact capped_one_move_claim hm hbd 1 (by decide)
        (by unfold Legal; rw [capped_len]; simp [Grand.Passive.base, Grand.Passive.side]; omega)
        (Or.inl ha2) (Or.inl hd2)
    · exact capped_one_move_claim hm hbd 3 (by decide)
        (by unfold Legal; rw [capped_len]; simp [Grand.Passive.base, Grand.Passive.side]; omega)
        (Or.inl ha2) (Or.inl hd2)
    · exact capped_one_move_claim hm hbd 4 (by decide)
        (by unfold Legal; rw [capped_len]; simp [Grand.Passive.base, Grand.Passive.side]; omega)
        (Or.inl ha2) (Or.inl hd2)
  · exact capped_one_move_claim hm hb 1 (by decide)
      (by unfold Legal; rw [capped_len]; simp [Grand.Passive.base, Grand.Passive.side, hb0]; omega)
      (Or.inr (Or.inl ⟨rfl, by omega⟩)) (Or.inr (Or.inr ⟨rfl, hb0⟩))
  · exact capped_one_move_claim hm hb 3 (by decide)
      (by unfold Legal; rw [capped_len]; simp [Grand.Passive.base, Grand.Passive.side, hc0]; omega)
      (Or.inr (Or.inr ⟨rfl, hc0⟩)) (Or.inr (Or.inl ⟨rfl, by omega⟩))
  · exact capped_one_move_claim hm hb 3 (by decide)
      (by unfold Legal; rw [capped_len]; simp [Grand.Passive.base, Grand.Passive.side, hc1]; omega)
      (Or.inl ha2) (Or.inr (Or.inl ⟨rfl, by omega⟩))
  · exact capped_one_move_claim hm hb 1 (by decide)
      (by unfold Legal; rw [capped_len]; simp [Grand.Passive.base, Grand.Passive.side, hb1]; omega)
      (Or.inr (Or.inl ⟨rfl, by omega⟩)) (Or.inl hd2)
  · exact left_diag_win_safe hb ha hdiag
  · apply C4W5.safe_of_mirror
    rw [mirror_root m s]
    have hbr : bounded m (rev s) := by
      rcases hb with ⟨ha', hb', hc', hd'⟩
      exact ⟨hd', hc', hb', ha'⟩
    exact left_diag_win_safe hbr hd hdiag

/-! ## 3. Uniform All-`m ≥ 3` Pure-`Nat` Low-Board Decision-Tree Checker and `small3_safe` -/

private structure SideBoard where
  c0 : List Player
  c1 : List Player
  c3 : List Player
  c4 : List Player
  deriving DecidableEq

private def SideBoard.col (sb : SideBoard) (c : Nat) : List Player :=
  match c with
  | 0 => sb.c0
  | 1 => sb.c1
  | 3 => sb.c3
  | 4 => sb.c4
  | _ => []

private def SideBoard.play (sb : SideBoard) (c : Nat) (p : Player) : SideBoard :=
  match c with
  | 0 => { sb with c0 := sb.c0 ++ [p] }
  | 1 => { sb with c1 := sb.c1 ++ [p] }
  | 3 => { sb with c3 := sb.c3 ++ [p] }
  | 4 => { sb with c4 := sb.c4 ++ [p] }
  | _ => sb

private def bw (m : Nat) : List Player :=
  Grand.Passive.word ⟨0, 0, 0, 0⟩ 2 (2 * m)

private theorem bw_length (m : Nat) : (bw m).length = 2 * m := by
  simp [bw]

private theorem stone_bw (m r : Nat) (hr : r < 2 * m) :
    stone (bw m) r = some (if r % 2 = 0 then .black else .white) := by
  unfold bw
  rw [Grand.Passive.stone_word ⟨0, 0, 0, 0⟩ 2 (2 * m) r hr]
  simp only [Grand.Passive.ink, Grand.Passive.colorB]
  have hmod : ((r : Int) % 2 = 0) ↔ (r % 2 = 0) := by omega
  simp [hmod]

private def sideBoard (m : Nat) (sb : SideBoard) : Board 5 :=
  ![sb.c0, sb.c1, bw m, sb.c3, sb.c4]

private theorem sideBoard_col (m : Nat) (sb : SideBoard) (c : Fin 5) (hc : c ≠ 2) :
    sideBoard m sb c = sb.col c.val := by
  fin_cases c <;> simp_all [sideBoard, SideBoard.col]

private theorem sideBoard_col2 (m : Nat) (sb : SideBoard) :
    sideBoard m sb 2 = bw m := rfl

private theorem sideBoard_play (m : Nat) (sb : SideBoard) (c : Fin 5) (hc : c ≠ 2) (p : Player) :
    play (sideBoard m sb) c p = sideBoard m (sb.play c.val p) := by
  funext d
  fin_cases c <;> fin_cases d <;> simp_all [play, sideBoard, SideBoard.play]

private def sbAllLe5 (sb : SideBoard) : Bool :=
  (sb.c0.length ≤ 5) && (sb.c1.length ≤ 5) && (sb.c3.length ≤ 5) && (sb.c4.length ≤ 5)

private theorem sbAllLe5_col {sb : SideBoard} (hle : sbAllLe5 sb = true)
    (c : Fin 5) (hc : c ≠ 2) : (sb.col c.val).length ≤ 5 := by
  simp only [sbAllLe5, Bool.and_eq_true, decide_eq_true_eq] at hle
  fin_cases c <;> simp_all [SideBoard.col]

private theorem sbAllLe5_play {sb : SideBoard} (hle : sbAllLe5 sb = true)
    {c : Fin 5} (hlt : (sb.col c.val).length < 5) (p : Player) :
    sbAllLe5 (sb.play c.val p) = true := by
  simp only [sbAllLe5, Bool.and_eq_true, decide_eq_true_eq] at hle ⊢
  fin_cases c <;> simp_all [SideBoard.play, SideBoard.col] <;> omega

private theorem sideBoard_valid {m : Nat} (hm : 3 ≤ m) {sb : SideBoard}
    (hle : sbAllLe5 sb = true) : Valid (2 * m) (sideBoard m sb) := by
  intro c
  by_cases hc : c = 2
  · subst hc; rw [sideBoard_col2, bw_length]
  · rw [sideBoard_col m sb c hc]
    have := sbAllLe5_col hle c hc
    omega

private def sbTotalEven (sb : SideBoard) : Bool :=
  (sb.c0.length + sb.c1.length + sb.c3.length + sb.c4.length) % 2 == 0

private theorem sideBoard_toMove_black {m : Nat} {sb : SideBoard} (hev : sbTotalEven sb = true) :
    toMove (sideBoard m sb) = .black := by
  simp only [sbTotalEven, beq_iff_eq] at hev
  have htot : totalStones (sideBoard m sb) =
      sb.c0.length + sb.c1.length + 2 * m + sb.c3.length + sb.c4.length := by
    simp [totalStones, Fin.sum_univ_five, sideBoard, bw_length]
  unfold toMove
  rw [if_pos (by omega)]

private def sbCellNat (sb : SideBoard) (x y : Nat) : Option Player :=
  if y < 6 then
    match x with
    | 0 => stone sb.c0 y
    | 1 => stone sb.c1 y
    | 2 => some (if y % 2 == 0 then .black else .white)
    | 3 => stone sb.c3 y
    | 4 => stone sb.c4 y
    | _ => none
  else none

private theorem sbCellNat_bounds {sb : SideBoard} {x y : Nat} {p : Player}
    (h : sbCellNat sb x y = some p) : x < 5 ∧ y < 6 := by
  unfold sbCellNat at h
  by_cases hy : y < 6
  · rw [if_pos hy] at h
    match x with
    | 0 | 1 | 2 | 3 | 4 => exact ⟨by omega, hy⟩
    | n + 5 => simp at h
  · rw [if_neg hy] at h; cases h

private theorem cellAtInt_eq_sbCellNat {m : Nat} (hm : 3 ≤ m) (sb : SideBoard) (x y : Nat)
    (hy : y < 6) :
    cellAtInt (2 * m) (sideBoard m sb) (x : Int) (y : Int) = sbCellNat sb x y := by
  unfold cellAtInt sbCellNat
  rw [if_pos hy]
  by_cases hx : x < 5
  · rw [dif_pos (by omega), if_pos (by omega)]
    simp only [Int.toNat_natCast]
    match x with
    | 0 => rfl
    | 1 => rfl
    | 2 =>
      change stone (bw m) y = some (if y % 2 == 0 then .black else .white)
      rw [stone_bw m y (by omega)]
      by_cases h2 : y % 2 = 0 <;> simp [h2]
    | 3 => rfl
    | 4 => rfl
  · rw [dif_neg (by omega)]
    match x with
    | 0 | 1 | 2 | 3 | 4 => omega
    | n + 5 => rfl

/-! Pure-`Nat` unrolled combinators for fast kernel evaluation (no `Int`, no `List.finRange`). -/

private def all4 (f : Nat → Bool) : Bool := f 0 && f 1 && f 2 && f 3
private def any4 (f : Nat → Bool) : Bool := f 0 || f 1 || f 2 || f 3
private def all3 (f : Nat → Bool) : Bool := f 0 && f 1 && f 2
private def any3 (f : Nat → Bool) : Bool := f 0 || f 1 || f 2
private def any5 (f : Nat → Bool) : Bool := f 0 || f 1 || f 2 || f 3 || f 4
private def any6 (f : Nat → Bool) : Bool := f 0 || f 1 || f 2 || f 3 || f 4 || f 5
private def allSides (f : Nat → Bool) : Bool := f 0 && f 1 && f 3 && f 4
private def anySides (f : Nat → Bool) : Bool := f 0 || f 1 || f 3 || f 4

private theorem all4_iff {f : Nat → Bool} : all4 f = true ↔ ∀ i : Fin 4, f i.val = true := by
  unfold all4
  simp only [Bool.and_eq_true]
  constructor
  · rintro ⟨⟨⟨h0, h1⟩, h2⟩, h3⟩ i; fin_cases i <;> assumption
  · intro h; exact ⟨⟨⟨h 0, h 1⟩, h 2⟩, h 3⟩

private theorem any4_iff {f : Nat → Bool} : any4 f = true ↔ ∃ i : Fin 4, f i.val = true := by
  unfold any4
  simp only [Bool.or_eq_true]
  constructor
  · rintro (((h | h) | h) | h)
    · exact ⟨0, h⟩
    · exact ⟨1, h⟩
    · exact ⟨2, h⟩
    · exact ⟨3, h⟩
  · rintro ⟨i, hi⟩; fin_cases i
    · exact Or.inl (Or.inl (Or.inl hi))
    · exact Or.inl (Or.inl (Or.inr hi))
    · exact Or.inl (Or.inr hi)
    · exact Or.inr hi

private theorem all3_iff {f : Nat → Bool} : all3 f = true ↔ ∀ d : Fin 3, f d.val = true := by
  unfold all3
  simp only [Bool.and_eq_true]
  constructor
  · rintro ⟨⟨h0, h1⟩, h2⟩ d; fin_cases d <;> assumption
  · intro h; exact ⟨⟨h 0, h 1⟩, h 2⟩

private theorem any3_iff {f : Nat → Bool} : any3 f = true ↔ ∃ d : Fin 3, f d.val = true := by
  unfold any3
  simp only [Bool.or_eq_true]
  constructor
  · rintro ((h | h) | h)
    · exact ⟨0, h⟩
    · exact ⟨1, h⟩
    · exact ⟨2, h⟩
  · rintro ⟨d, hd⟩; fin_cases d
    · exact Or.inl (Or.inl hd)
    · exact Or.inl (Or.inr hd)
    · exact Or.inr hd

private theorem any5_iff {f : Nat → Bool} : any5 f = true ↔ ∃ x : Fin 5, f x.val = true := by
  unfold any5
  simp only [Bool.or_eq_true]
  constructor
  · rintro ((((h | h) | h) | h) | h)
    · exact ⟨0, h⟩
    · exact ⟨1, h⟩
    · exact ⟨2, h⟩
    · exact ⟨3, h⟩
    · exact ⟨4, h⟩
  · rintro ⟨x, hx⟩; fin_cases x
    · exact Or.inl (Or.inl (Or.inl (Or.inl hx)))
    · exact Or.inl (Or.inl (Or.inl (Or.inr hx)))
    · exact Or.inl (Or.inl (Or.inr hx))
    · exact Or.inl (Or.inr hx)
    · exact Or.inr hx

private theorem any6_iff {f : Nat → Bool} : any6 f = true ↔ ∃ y : Fin 6, f y.val = true := by
  unfold any6
  simp only [Bool.or_eq_true]
  constructor
  · rintro (((((h | h) | h) | h) | h) | h)
    · exact ⟨0, h⟩
    · exact ⟨1, h⟩
    · exact ⟨2, h⟩
    · exact ⟨3, h⟩
    · exact ⟨4, h⟩
    · exact ⟨5, h⟩
  · rintro ⟨y, hy⟩; fin_cases y
    · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl hy))))
    · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hy))))
    · exact Or.inl (Or.inl (Or.inl (Or.inr hy)))
    · exact Or.inl (Or.inl (Or.inr hy))
    · exact Or.inl (Or.inr hy)
    · exact Or.inr hy

private theorem allSides_iff {f : Nat → Bool} :
    allSides f = true ↔ ∀ c : Fin 5, c ≠ 2 → f c.val = true := by
  unfold allSides
  simp only [Bool.and_eq_true]
  constructor
  · rintro ⟨⟨⟨h0, h1⟩, h3⟩, h4⟩ c hc
    fin_cases c <;> simp_all
  · intro h
    exact ⟨⟨⟨h 0 (by decide), h 1 (by decide)⟩, h 3 (by decide)⟩, h 4 (by decide)⟩

private theorem anySides_iff {f : Nat → Bool} :
    anySides f = true ↔ ∃ c : Fin 5, c ≠ 2 ∧ f c.val = true := by
  unfold anySides
  simp only [Bool.or_eq_true]
  constructor
  · rintro (((h | h) | h) | h)
    · exact ⟨0, by decide, h⟩
    · exact ⟨1, by decide, h⟩
    · exact ⟨3, by decide, h⟩
    · exact ⟨4, by decide, h⟩
  · rintro ⟨c, hc, hf⟩
    fin_cases c <;> simp_all

private def sbHasFourAt (sb : SideBoard) (p : Player) (x y : Nat) : Bool :=
  all4 (fun i => sbCellNat sb x (y + i) == some p) ||
  all4 (fun i => sbCellNat sb (x + i) y == some p) ||
  all4 (fun i => sbCellNat sb (x + i) (y + i) == some p) ||
  (3 ≤ y && all4 (fun i => sbCellNat sb (x + i) (y - i) == some p))

private def sbHasFour (sb : SideBoard) (p : Player) : Bool :=
  any5 fun x => any6 fun y => sbHasFourAt sb p x y

private theorem sbHasFour_sound {m : Nat} (hm : 3 ≤ m) {sb : SideBoard} {p : Player}
    (h : sbHasFour sb p = true) : HasFour (2 * m) (sideBoard m sb) p := by
  rw [sbHasFour, any5_iff] at h
  obtain ⟨x, hx⟩ := h
  rw [any6_iff] at hx
  obtain ⟨y, hy⟩ := hx
  simp only [sbHasFourAt, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hy
  rcases hy with ((h1 | h2) | h3) | ⟨hy3, h4⟩
  · rw [all4_iff] at h1
    refine Or.inl ⟨(x.val : Int), (y.val : Int), fun i => ?_⟩
    have hi := beq_iff_eq.mp (h1 i)
    have hb := sbCellNat_bounds hi
    have e1 : (x.val : Int) + (i : Int) * 0 = ((x.val : Nat) : Int) := by omega
    have e2 : (y.val : Int) + (i : Int) * 1 = ((y.val + i.val : Nat) : Int) := by push_cast; omega
    rw [e1, e2, cellAtInt_eq_sbCellNat hm sb _ _ hb.2]; exact hi
  · rw [all4_iff] at h2
    refine Or.inr (Or.inl ⟨(x.val : Int), (y.val : Int), fun i => ?_⟩)
    have hi := beq_iff_eq.mp (h2 i)
    have hb := sbCellNat_bounds hi
    have e1 : (x.val : Int) + (i : Int) * 1 = ((x.val + i.val : Nat) : Int) := by push_cast; omega
    have e2 : (y.val : Int) + (i : Int) * 0 = ((y.val : Nat) : Int) := by omega
    rw [e1, e2, cellAtInt_eq_sbCellNat hm sb _ _ hb.2]; exact hi
  · rw [all4_iff] at h3
    refine Or.inr (Or.inr (Or.inl ⟨(x.val : Int), (y.val : Int), fun i => ?_⟩))
    have hi := beq_iff_eq.mp (h3 i)
    have hb := sbCellNat_bounds hi
    have e1 : (x.val : Int) + (i : Int) * 1 = ((x.val + i.val : Nat) : Int) := by push_cast; omega
    have e2 : (y.val : Int) + (i : Int) * 1 = ((y.val + i.val : Nat) : Int) := by push_cast; omega
    rw [e1, e2, cellAtInt_eq_sbCellNat hm sb _ _ hb.2]; exact hi
  · rw [all4_iff] at h4
    refine Or.inr (Or.inr (Or.inr ⟨(x.val : Int), (y.val : Int), fun i => ?_⟩))
    have hi := beq_iff_eq.mp (h4 i)
    have hb := sbCellNat_bounds hi
    have hiLt := i.isLt
    have e1 : (x.val : Int) + (i : Int) * 1 = ((x.val + i.val : Nat) : Int) := by push_cast; omega
    have e2 : (y.val : Int) + (i : Int) * (-1) = ((y.val - i.val : Nat) : Int) := by omega
    rw [e1, e2, cellAtInt_eq_sbCellNat hm sb _ _ hb.2]; exact hi

private theorem hasFourDir_to_sb {m : Nat} (hm : 3 ≤ m) {sb : SideBoard}
    (hle : sbAllLe5 sb = true) {p : Player} {x y dx dy : Int}
    (dir : (dx = 0 ∧ dy = 1) ∨ (dx = 1 ∧ (dy = 0 ∨ dy = 1 ∨ dy = -1)))
    (hf : HasFourDir (2 * m) (sideBoard m sb) p x y dx dy) :
    sbHasFour sb p = true := by
  obtain ⟨k0, hx0, hy0, _, hs0⟩ := cellAtInt_some (by simpa using hf 0)
  obtain ⟨k1, hx1, hy1, _, hs1⟩ := cellAtInt_some (by simpa using hf 1)
  obtain ⟨k3, hx3, hy3, _, hs3⟩ := cellAtInt_some (by simpa using hf 3)
  have hk0 : k0.val < 5 := k0.isLt
  have hk3 : k3.val < 5 := k3.isLt
  have hxy : 0 ≤ x ∧ x < 5 ∧ 0 ≤ y ∧ y < 6 ∧ ∀ i : Fin 4, y + (i : Int) * dy < 6 := by
    rcases dir with ⟨rfl, rfl⟩ | ⟨rfl, rfl | rfl | rfl⟩
    · by_cases hk2 : k0 = 2
      · exfalso
        subst hk2
        have hk1e : k1 = 2 := Fin.ext (by omega)
        subst hk1e
        rw [sideBoard_col2] at hs0 hs1
        have lt0 := stone_bound _ _ _ hs0
        have lt1 := stone_bound _ _ _ hs1
        rw [bw_length] at lt0 lt1
        rw [stone_bw m _ lt0] at hs0
        rw [stone_bw m _ lt1] at hs1
        have hinc : (y + 1).toNat = y.toNat + 1 := by omega
        rw [hinc] at hs1
        have heq := Option.some.inj (hs0.trans hs1.symm)
        split_ifs at heq <;> omega
      · have hle0 := sbAllLe5_col hle k0 hk2
        have hk3e : k3 = k0 := Fin.ext (by omega)
        rw [hk3e, sideBoard_col m sb k0 hk2] at hs3
        have lt3 := stone_bound _ _ _ hs3
        refine ⟨by omega, by omega, by omega, by omega, fun i => by have := i.isLt; omega⟩
    · have hk0ne2 : k0 ≠ 2 := by intro h; rw [h] at hx0; omega
      have hle0 := sbAllLe5_col hle k0 hk0ne2
      rw [sideBoard_col m sb k0 hk0ne2] at hs0
      have lt0 := stone_bound _ _ _ hs0
      refine ⟨by omega, by omega, by omega, by omega, fun i => by simp; omega⟩
    · have hk3ne2 : k3 ≠ 2 := by intro h; rw [h] at hx3; omega
      have hle3 := sbAllLe5_col hle k3 hk3ne2
      rw [sideBoard_col m sb k3 hk3ne2] at hs3
      have lt3 := stone_bound _ _ _ hs3
      refine ⟨by omega, by omega, by omega, by omega, fun i => by have := i.isLt; omega⟩
    · have hk0ne2 : k0 ≠ 2 := by intro h; rw [h] at hx0; omega
      have hle0 := sbAllLe5_col hle k0 hk0ne2
      rw [sideBoard_col m sb k0 hk0ne2] at hs0
      have lt0 := stone_bound _ _ _ hs0
      refine ⟨by omega, by omega, by omega, by omega, fun i => by have := i.isLt; omega⟩
  obtain ⟨hx0', hx5', hy0', hy6', hyi⟩ := hxy
  rw [sbHasFour, any5_iff]
  refine ⟨⟨x.toNat, by omega⟩, ?_⟩
  rw [any6_iff]
  refine ⟨⟨y.toNat, by omega⟩, ?_⟩
  simp only [sbHasFourAt, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]
  rcases dir with ⟨rfl, rfl⟩ | ⟨rfl, rfl | rfl | rfl⟩
  · left; left; left; rw [all4_iff]; intro i
    have hi := hf i
    have hlt := hyi i
    have e1 : x + (i : Int) * 0 = ((x.toNat : Nat) : Int) := by omega
    have e2 : y + (i : Int) * 1 = ((y.toNat + i.val : Nat) : Int) := by push_cast; omega
    rw [e1, e2, cellAtInt_eq_sbCellNat hm sb _ _ (by omega)] at hi
    exact beq_iff_eq.mpr hi
  · left; left; right; rw [all4_iff]; intro i
    have hi := hf i
    have hlt := hyi i
    have e1 : x + (i : Int) * 1 = ((x.toNat + i.val : Nat) : Int) := by push_cast; omega
    have e2 : y + (i : Int) * 0 = ((y.toNat : Nat) : Int) := by omega
    rw [e1, e2, cellAtInt_eq_sbCellNat hm sb _ _ (by omega)] at hi
    exact beq_iff_eq.mpr hi
  · left; right; rw [all4_iff]; intro i
    have hi := hf i
    have hlt := hyi i
    have e1 : x + (i : Int) * 1 = ((x.toNat + i.val : Nat) : Int) := by push_cast; omega
    have e2 : y + (i : Int) * 1 = ((y.toNat + i.val : Nat) : Int) := by push_cast; omega
    rw [e1, e2, cellAtInt_eq_sbCellNat hm sb _ _ (by omega)] at hi
    exact beq_iff_eq.mpr hi
  · right
    have hy3' : 3 ≤ y.toNat := by omega
    refine ⟨hy3', ?_⟩
    rw [all4_iff]; intro i
    have hi := hf i
    have hlt := hyi i
    have hiLt := i.isLt
    have e1 : x + (i : Int) * 1 = ((x.toNat + i.val : Nat) : Int) := by push_cast; omega
    have e2 : y + (i : Int) * (-1) = ((y.toNat - i.val : Nat) : Int) := by omega
    rw [e1, e2, cellAtInt_eq_sbCellNat hm sb _ _ (by omega)] at hi
    exact beq_iff_eq.mpr hi

private theorem sbHasFour_false_sound {m : Nat} (hm : 3 ≤ m) {sb : SideBoard}
    (hle : sbAllLe5 sb = true) {p : Player} (hf : sbHasFour sb p = false) :
    ¬ HasFour (2 * m) (sideBoard m sb) p := by
  intro h
  have ht : sbHasFour sb p = true := by
    rcases h with ⟨x, y, hd⟩ | ⟨x, y, hd⟩ | ⟨x, y, hd⟩ | ⟨x, y, hd⟩
    all_goals exact hasFourDir_to_sb hm hle (by decide) hd
  rw [hf] at ht
  cases ht

/-! Shifted-by-3 pure-`Nat` line geometry (zero `Int` in kernel evaluation). -/

private def yShift (d r i j : Nat) : Nat :=
  match d with
  | 0 => r + 3
  | 1 => r + 3 - i + j
  | _ => r + 3 + i - j

private def dyOf3 (d : Nat) : Int :=
  match d with
  | 0 => 0
  | 1 => 1
  | _ => -1

private theorem xShift_eq (c i j : Nat) (hi : i < 4) :
    ((c + 3 - i + j : Nat) : Int) = (c : Int) - (i : Int) * 1 + (j : Int) * 1 + 3 := by
  omega

private theorem yShift_eq (d r i j : Nat) (hd : d < 3) (hi : i < 4) (hj : j < 4) :
    ((yShift d r i j : Nat) : Int) = (r : Int) - (i : Int) * dyOf3 d + (j : Int) * dyOf3 d + 3 := by
  have hd' : d = 0 ∨ d = 1 ∨ d = 2 := by omega
  rcases hd' with rfl | rfl | rfl <;> simp only [yShift, dyOf3] <;> omega

private def sbCellBlackOrOOBN (sb : SideBoard) (X Y : Nat) : Bool :=
  (X < 3) || (8 ≤ X) || (Y < 3) ||
  (X == 5 && (Y - 3) % 2 == 0) ||
  (Y < 9 && sbCellNat sb (X - 3) (Y - 3) == some .black)

private theorem sbCellBlackOrOOBN_sound {m : Nat} (hm : 3 ≤ m) {sb : SideBoard}
    {X Y : Nat} {x y : Int} (ex : (X : Int) = x + 3) (ey : (Y : Int) = y + 3)
    (h : sbCellBlackOrOOBN sb X Y = true) :
    cellAtInt (2 * m) (sideBoard m sb) x y = some .black ∨
      ¬ (0 ≤ x ∧ x < 5 ∧ 0 ≤ y ∧ y < (2 * m : Int)) := by
  simp only [sbCellBlackOrOOBN, Bool.or_eq_true, Bool.and_eq_true,
    decide_eq_true_eq, beq_iff_eq] at h
  rcases h with (((h | h) | h) | ⟨hX5, hY2⟩) | ⟨hY9, hbl⟩
  · exact Or.inr (by omega)
  · exact Or.inr (by omega)
  · exact Or.inr (by omega)
  · by_cases hbd : 0 ≤ y ∧ y < (2 * m : Int)
    · left
      have hx2 : x = ((2 : Fin 5).val : Int) := by simp; omega
      rw [hx2, C4W5.cellAtInt_fin _ 2 y hbd.1 hbd.2, sideBoard_col2, stone_bw m y.toNat (by omega)]
      have hy2 : y.toNat % 2 = 0 := by omega
      simp [hy2]
    · exact Or.inr (by omega)
  · by_cases hbd : 0 ≤ x ∧ 0 ≤ y
    · left
      have ex' : x = ((X - 3 : Nat) : Int) := by omega
      have ey' : y = ((Y - 3 : Nat) : Int) := by omega
      rw [ex', ey', cellAtInt_eq_sbCellNat hm sb (X - 3) (Y - 3) (by omega)]
      exact hbl
    · exact Or.inr (by omega)

private def isColSrc (l : List Player) (r : Nat) : Bool :=
  (r < l.length && stone l r == some .white &&
    (r == 0 || stone l (r - 1) == some .white)) ||
  (r == l.length && (l.length == 0 || stone l (l.length - 1) == some .white))

private theorem sideBoard_source_ok {m : Nat} (_hm : 3 ≤ m) {sb : SideBoard}
    (hle : sbAllLe5 sb = true) {c : Fin 5} {r : Nat}
    (hcell : C4W5.Exceptional (sideBoard m sb) c r ∨
      C4W5.PotExc (2 * m) (sideBoard m sb) c r) :
    c ≠ 2 ∧ r < 6 ∧ isColSrc (sb.col c.val) r = true := by
  have hc2 : c ≠ 2 := by
    rintro rfl
    rcases hcell with ⟨h1, hr0 | hprev⟩ | ⟨_, hlt, _⟩
    · rw [sideBoard_col2] at h1
      have hlt := stone_bound _ _ _ h1
      rw [bw_length] at hlt
      rw [stone_bw m r hlt] at h1
      subst hr0; simp at h1
    · rw [sideBoard_col2] at h1 hprev
      have lt1 := stone_bound _ _ _ h1
      have lt0 := stone_bound _ _ _ hprev
      rw [bw_length] at lt1 lt0
      rw [stone_bw m r lt1] at h1
      rw [stone_bw m (r - 1) lt0] at hprev
      by_cases hr0 : r = 0
      · subst hr0; simp at h1
      · split_ifs at h1 hprev <;> first | omega | simp_all
    · rw [sideBoard_col2, bw_length] at hlt; omega
  have hclen := sbAllLe5_col hle c hc2
  rcases hcell with ⟨h1, hr0 | hprev⟩ | ⟨rfl, _, h0 | htop⟩
  · rw [sideBoard_col m sb c hc2] at h1
    subst hr0
    have hlt := stone_bound _ _ _ h1
    refine ⟨hc2, by omega, ?_⟩
    simp [isColSrc, hlt, h1]
  · rw [sideBoard_col m sb c hc2] at h1 hprev
    have hlt := stone_bound _ _ _ h1
    refine ⟨hc2, by omega, ?_⟩
    simp [isColSrc, hlt, h1, hprev]
  · rw [sideBoard_col m sb c hc2] at h0 ⊢
    refine ⟨hc2, by omega, ?_⟩
    simp [isColSrc, h0]
  · rw [sideBoard_col m sb c hc2] at htop ⊢
    refine ⟨hc2, by omega, ?_⟩
    simp [isColSrc, htop]

private def colNoTopThree (l : List Player) : Bool :=
  !(3 ≤ l.length && stone l (l.length - 1) == some .white &&
    stone l (l.length - 2) == some .white && stone l (l.length - 3) == some .white)

private def sbNtr (sb : SideBoard) : Bool :=
  allSides fun c => colNoTopThree (sb.col c)

private theorem sbNtr_sound {m : Nat} {sb : SideBoard} (h : sbNtr sb = true) :
    ∀ c : Fin 5, (sideBoard m sb c).length < 2 * m → ¬ C4W5.TopThree (sideBoard m sb) c := by
  intro c hlt ht
  by_cases hc2 : c = 2
  · subst hc2; rw [sideBoard_col2, bw_length] at hlt; omega
  · rw [sbNtr, allSides_iff] at h
    have hc := h c hc2
    unfold C4W5.TopThree at ht
    rw [sideBoard_col m sb c hc2] at ht
    obtain ⟨h3, hw1, hw2, hw3⟩ := ht
    simp [colNoTopThree, h3, hw1, hw2, hw3] at hc

private def all6 (f : Nat → Bool) : Bool := f 0 && f 1 && f 2 && f 3 && f 4 && f 5

private theorem all6_iff {f : Nat → Bool} : all6 f = true ↔ ∀ r : Fin 6, f r.val = true := by
  unfold all6
  simp only [Bool.and_eq_true]
  constructor
  · rintro ⟨⟨⟨⟨⟨h0, h1⟩, h2⟩, h3⟩, h4⟩, h5⟩ r; fin_cases r <;> assumption
  · intro h; exact ⟨⟨⟨⟨⟨h 0, h 1⟩, h 2⟩, h 3⟩, h 4⟩, h 5⟩

private def sbClaimLineOKN (sb : SideBoard) (q hq c r d i : Nat) : Bool :=
  any4 fun j =>
    let X := c + 3 - i + j
    let Y := yShift d r i j
    sbCellBlackOrOOBN sb X Y ||
      (X == q + 3 && hq + 3 < Y && (Y - (hq + 3)) % 2 == 1)

private def sbClaimOK (sb : SideBoard) (q : Nat) : Bool :=
  (q < 5) && (q != 2) &&
  sbAllLe5 sb &&
  ((sb.col q).length % 2 == 1) &&
  !sbHasFour sb .white &&
  sbNtr sb &&
  allSides fun c =>
    all6 fun r =>
      !isColSrc (sb.col c) r ||
      all3 fun d => all4 fun i => sbClaimLineOKN sb q (sb.col q).length c r d i

private theorem sbClaimOK_safe {m : Nat} (hm : 3 ≤ m) {sb : SideBoard} {q : Fin 5}
    (htm : toMove (sideBoard m sb) = .white) (hok : sbClaimOK sb q.val = true) :
    C4W5.Safe (2 * m) (sideBoard m sb) := by
  simp only [sbClaimOK, Bool.and_eq_true, bne_iff_ne, Bool.not_eq_true',
    beq_iff_eq, decide_eq_true_eq] at hok
  obtain ⟨⟨⟨⟨⟨⟨_, hq2v⟩, hle⟩, hodd⟩, hnwB⟩, hntr⟩, hdead⟩ := hok
  have hq2 : q ≠ 2 := fun h => hq2v (congrArg Fin.val h)
  have hnw : ¬ HasFour (2 * m) (sideBoard m sb) .white := sbHasFour_false_sound hm hle hnwB
  by_cases hnb : HasFour (2 * m) (sideBoard m sb) .black
  · exact safe_of_blackFour hnw hnb
  have hqcol : sideBoard m sb q = sb.col q.val := sideBoard_col m sb q hq2
  have hqle : (sb.col q.val).length ≤ 5 := sbAllLe5_col hle q hq2
  refine C4W5.claimHyp_safe (q := q) ?_ htm hnw hnb
  refine ⟨by omega, sideBoard_valid hm hle, by rw [hqcol]; omega, sbNtr_sound hntr, ?_⟩
  intro c r hcell dy hdy i
  obtain ⟨hc2, hr6, hsrc⟩ := sideBoard_source_ok hm hle hcell
  obtain ⟨d, hd⟩ : ∃ d : Fin 3, dyOf3 d.val = dy := by
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hdy
    rcases hdy with rfl | rfl | rfl
    · exact ⟨0, rfl⟩
    · exact ⟨1, rfl⟩
    · exact ⟨2, rfl⟩
  rw [allSides_iff] at hdead
  have h1 := hdead c hc2
  rw [all6_iff] at h1
  have h2 := h1 ⟨r, hr6⟩
  simp only [Bool.or_eq_true, Bool.not_eq_true'] at h2
  rw [hsrc] at h2
  simp only [reduceCtorEq, false_or] at h2
  rw [all3_iff] at h2
  have h3 := h2 d
  rw [all4_iff] at h3
  have h4 := h3 i
  rw [sbClaimLineOKN, any4_iff] at h4
  obtain ⟨j, hj⟩ := h4
  simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hj
  have ex := xShift_eq c.val i.val j.val i.isLt
  have ey := yShift_eq d.val r i.val j.val d.isLt i.isLt j.isLt
  rw [hd] at ey
  refine ⟨j, ?_⟩
  rcases hj with hbo | ⟨⟨hXq, hYgt⟩, hYpar⟩
  · rcases sbCellBlackOrOOBN_sound hm ex ey hbo with hbl | hoob
    · exact Or.inl hbl
    · exact Or.inr (Or.inr hoob)
  · right; left
    unfold C4W5.Claimed
    rw [hqcol]
    refine ⟨by omega, by omega, by omega⟩

private def sbThreat (sb : SideBoard) (t rho : Nat) : Bool :=
  any3 fun d =>
    any4 fun i =>
      all4 fun j =>
        (j == i) ||
        (let X := t + 3 - i + j
         let Y := yShift d rho i j
         3 ≤ X && X < 8 && 3 ≤ Y && Y < 9 && sbCellNat sb (X - 3) (Y - 3) == some .black)

private def sbLongLineOKN (sb : SideBoard) (t ht rho c r d i : Nat) : Bool :=
  any4 fun j =>
    let X := c + 3 - i + j
    let Y := yShift d r i j
    sbCellBlackOrOOBN sb X Y ||
    (X == t + 3 && (rho + 3 ≤ Y || (ht + 3 < Y && (Y - (ht + 3)) % 2 == 1))) ||
    anySides fun q =>
      (q != t) && ((sb.col q).length % 2 == 0) &&
      (X == q + 3) && ((sb.col q).length + 3 < Y) &&
      ((Y - ((sb.col q).length + 3)) % 2 == 1)

private def sbLongOK (sb : SideBoard) (t rho : Nat) : Bool :=
  (t < 5) && (t != 2) &&
  sbAllLe5 sb &&
  ((sb.col t).length % 2 == 1) &&
  ((sb.col t).length < rho) &&
  (rho < 6) &&
  ((rho - (sb.col t).length) % 2 == 1) &&
  !sbHasFour sb .white &&
  sbNtr sb &&
  sbThreat sb t rho &&
  allSides fun c =>
    all6 fun r =>
      !isColSrc (sb.col c) r ||
      all3 fun d => all4 fun i => sbLongLineOKN sb t (sb.col t).length rho c r d i

private theorem sbLongOK_safe {m : Nat} (hm : 3 ≤ m) {sb : SideBoard} {t : Fin 5} {rho : Nat}
    (htm : toMove (sideBoard m sb) = .white) (hok : sbLongOK sb t.val rho = true) :
    C4W5.Safe (2 * m) (sideBoard m sb) := by
  simp only [sbLongOK, Bool.and_eq_true, bne_iff_ne, Bool.not_eq_true',
    beq_iff_eq, decide_eq_true_eq] at hok
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨_, ht2v⟩, hle⟩, hodd⟩, hgt⟩, hlt6⟩, hrodd⟩, hnwB⟩, hntr⟩, hthr⟩, hdead⟩ := hok
  have ht2 : t ≠ 2 := fun h => ht2v (congrArg Fin.val h)
  have hnw : ¬ HasFour (2 * m) (sideBoard m sb) .white := sbHasFour_false_sound hm hle hnwB
  by_cases hnb : HasFour (2 * m) (sideBoard m sb) .black
  · exact safe_of_blackFour hnw hnb
  let Q : Fin 5 → Prop := fun q => q ≠ 2 ∧ q ≠ t ∧ (sb.col q.val).length % 2 = 0
  have htcol : sideBoard m sb t = sb.col t.val := sideBoard_col m sb t ht2
  have htle : (sb.col t.val).length ≤ 5 := sbAllLe5_col hle t ht2
  refine C4W5.LongThreat.hyp_safe (t := t) (rho := rho) (Q := Q) ?_ htm hnw hnb
  refine ⟨by omega, sideBoard_valid hm hle, fun h => h.2.1 rfl,
    by rw [htcol]; omega, ?_, by rw [htcol]; exact hgt, by omega, by rw [htcol]; exact hrodd,
    fun c hl => sbNtr_sound hntr c hl, ?_, ?_⟩
  · intro q ⟨hq2, _, hqev⟩
    rw [sideBoard_col m sb q hq2]
    have := sbAllLe5_col hle q hq2
    omega
  · rw [sbThreat, any3_iff] at hthr
    obtain ⟨d, hd⟩ := hthr
    rw [any4_iff] at hd
    obtain ⟨i, hi⟩ := hd
    rw [all4_iff] at hi
    have hdy_mem : dyOf3 d.val ∈ ([0, 1, -1] : List Int) := by
      fin_cases d <;> simp [dyOf3]
    refine ⟨(t.val : Int) - (i : Int) * 1, (rho : Int) - (i : Int) * dyOf3 d.val,
      dyOf3 d.val, i, hdy_mem, by omega, by omega, ?_⟩
    intro j hji
    have hj := hi j
    simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hj
    rcases hj with hje | ⟨⟨⟨⟨hX3, hX8⟩, hY3⟩, hY9⟩, hbl⟩
    · exact (hji (Fin.ext hje)).elim
    · have ex := xShift_eq t.val i.val j.val i.isLt
      have ey := yShift_eq d.val rho i.val j.val d.isLt i.isLt j.isLt
      have ex' : (t.val : Int) - (i : Int) * 1 + (j : Int) * 1 = ((t.val + 3 - i.val + j.val - 3 : Nat) : Int) := by omega
      have ey' : (rho : Int) - (i : Int) * dyOf3 d.val + (j : Int) * dyOf3 d.val = ((yShift d.val rho i.val j.val - 3 : Nat) : Int) := by omega
      rw [ex', ey', cellAtInt_eq_sbCellNat hm sb _ _ (by omega)]
      exact hbl
  · intro c r hcell dy hdy i
    obtain ⟨hc2, hr6, hsrc⟩ := sideBoard_source_ok hm hle hcell
    obtain ⟨d, hd⟩ : ∃ d : Fin 3, dyOf3 d.val = dy := by
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hdy
      rcases hdy with rfl | rfl | rfl
      · exact ⟨0, rfl⟩
      · exact ⟨1, rfl⟩
      · exact ⟨2, rfl⟩
    rw [allSides_iff] at hdead
    have h1 := hdead c hc2
    rw [all6_iff] at h1
    have h2 := h1 ⟨r, hr6⟩
    simp only [Bool.or_eq_true, Bool.not_eq_true'] at h2
    rw [hsrc] at h2
    simp only [reduceCtorEq, false_or] at h2
    rw [all3_iff] at h2
    have h3 := h2 d
    rw [all4_iff] at h3
    have h4 := h3 i
    rw [sbLongLineOKN, any4_iff] at h4
    obtain ⟨j, hj⟩ := h4
    simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hj
    have ex := xShift_eq c.val i.val j.val i.isLt
    have ey := yShift_eq d.val r i.val j.val d.isLt i.isLt j.isLt
    rw [hd] at ey
    refine ⟨j, ?_⟩
    dsimp only
    rcases hj with (hbo | ⟨hXt, hbar | ⟨hgt', hpar'⟩⟩) | hqany
    · rcases sbCellBlackOrOOBN_sound hm ex ey hbo with hbl | hoob
      · exact Or.inl hbl
      · exact Or.inr (Or.inr hoob)
    · exact Or.inr (Or.inl (Or.inr ⟨by omega, by omega⟩))
    · refine Or.inr (Or.inl (Or.inl ⟨t, Or.inl rfl, ?_⟩))
      unfold C4W5.Claimed; dsimp only
      rw [htcol]
      exact ⟨by omega, by omega, by omega⟩
    · rw [anySides_iff] at hqany
      obtain ⟨q, hq2, hqcond⟩ := hqany
      simp only [Bool.and_eq_true, bne_iff_ne, beq_iff_eq, decide_eq_true_eq] at hqcond
      obtain ⟨⟨⟨⟨hqtv, hqev⟩, hXq⟩, hqgt⟩, hqpar⟩ := hqcond
      have hqt : q ≠ t := fun h => hqtv (congrArg Fin.val h)
      refine Or.inr (Or.inl (Or.inl ⟨q, Or.inr ⟨hq2, hqt, hqev⟩, ?_⟩))
      unfold C4W5.Claimed; dsimp only
      rw [sideBoard_col m sb q hq2]
      exact ⟨by omega, by omega, by omega⟩

private inductive SmallTree
  | win (b : Fin 5)
  | claim (b q : Fin 5)
  | long (b t : Fin 5) (rho : Nat)
  | branch (b : Fin 5) (r0 r1 r3 r4 : SmallTree)

private def checkTree (sb : SideBoard) : SmallTree → Bool
  | .win b =>
      sbTotalEven sb && (b.val != 2) && sbAllLe5 sb && ((sb.col b.val).length < 5) &&
      !sbHasFour sb .white && sbHasFour (sb.play b.val .black) .black
  | .claim b q =>
      sbTotalEven sb && (b.val != 2) && sbAllLe5 sb && ((sb.col b.val).length < 5) &&
      sbClaimOK (sb.play b.val .black) q.val
  | .long b t rho =>
      sbTotalEven sb && (b.val != 2) && sbAllLe5 sb && ((sb.col b.val).length < 5) &&
      sbLongOK (sb.play b.val .black) t.val rho
  | .branch b r0 r1 r3 r4 =>
      let sb1 := sb.play b.val .black
      sbTotalEven sb && (b.val != 2) && sbAllLe5 sb && ((sb.col b.val).length < 5) &&
      !sbHasFour sb1 .white &&
      checkTree (sb1.play 0 .white) r0 &&
      checkTree (sb1.play 1 .white) r1 &&
      checkTree (sb1.play 3 .white) r3 &&
      checkTree (sb1.play 4 .white) r4

private theorem checkTree_sound {m : Nat} (hm : 3 ≤ m) :
    ∀ (tr : SmallTree) (sb : SideBoard), checkTree sb tr = true →
      CanAvoidLoss (2 * m) .black (sideBoard m sb)
  | .win b, sb, h => by
      simp only [checkTree, Bool.and_eq_true, bne_iff_ne, decide_eq_true_eq,
        Bool.not_eq_true'] at h
      obtain ⟨⟨⟨⟨⟨hev, hb2v⟩, hle⟩, hlt5⟩, hnwB⟩, hwinB⟩ := h
      have hb2 : b ≠ 2 := fun h => hb2v (congrArg Fin.val h)
      have htm : toMove (sideBoard m sb) = .black := sideBoard_toMove_black hev
      have hl : Legal (2 * m) (sideBoard m sb) b := by
        unfold Legal; rw [sideBoard_col m sb b hb2]; omega
      apply C4W5.safe_black_step htm hl
      rw [sideBoard_play m sb b hb2 .black]
      have hnw : ¬ HasFour (2 * m) (sideBoard m (sb.play b.val .black)) .white := by
        rw [← sideBoard_play m sb b hb2 .black]
        exact fun hf => sbHasFour_false_sound hm hle hnwB (C4W5.hasFour_play_other (by decide) hf)
      exact safe_of_blackFour hnw (sbHasFour_sound hm hwinB)
  | .claim b q, sb, h => by
      simp only [checkTree, Bool.and_eq_true, bne_iff_ne, decide_eq_true_eq] at h
      obtain ⟨⟨⟨⟨hev, hb2v⟩, _⟩, hlt5⟩, hcl⟩ := h
      have hb2 : b ≠ 2 := fun h => hb2v (congrArg Fin.val h)
      have htm : toMove (sideBoard m sb) = .black := sideBoard_toMove_black hev
      have hl : Legal (2 * m) (sideBoard m sb) b := by
        unfold Legal; rw [sideBoard_col m sb b hb2]; omega
      apply C4W5.safe_black_step htm hl
      have htm1 : toMove (sideBoard m (sb.play b.val .black)) = .white := by
        rw [← sideBoard_play m sb b hb2 .black]
        exact C4W5.toMove_play_black htm b
      rw [sideBoard_play m sb b hb2 .black]
      exact sbClaimOK_safe hm htm1 hcl
  | .long b t rho, sb, h => by
      simp only [checkTree, Bool.and_eq_true, bne_iff_ne, decide_eq_true_eq] at h
      obtain ⟨⟨⟨⟨hev, hb2v⟩, _⟩, hlt5⟩, hlg⟩ := h
      have hb2 : b ≠ 2 := fun h => hb2v (congrArg Fin.val h)
      have htm : toMove (sideBoard m sb) = .black := sideBoard_toMove_black hev
      have hl : Legal (2 * m) (sideBoard m sb) b := by
        unfold Legal; rw [sideBoard_col m sb b hb2]; omega
      apply C4W5.safe_black_step htm hl
      have htm1 : toMove (sideBoard m (sb.play b.val .black)) = .white := by
        rw [← sideBoard_play m sb b hb2 .black]
        exact C4W5.toMove_play_black htm b
      rw [sideBoard_play m sb b hb2 .black]
      exact sbLongOK_safe hm htm1 hlg
  | .branch b r0 r1 r3 r4, sb, h => by
      simp only [checkTree, Bool.and_eq_true, bne_iff_ne, decide_eq_true_eq,
        Bool.not_eq_true'] at h
      obtain ⟨⟨⟨⟨⟨⟨⟨⟨hev, hb2v⟩, hle⟩, hlt5⟩, hnw1B⟩, hr0⟩, hr1⟩, hr3⟩, hr4⟩ := h
      have hb2 : b ≠ 2 := fun h => hb2v (congrArg Fin.val h)
      have htm : toMove (sideBoard m sb) = .black := sideBoard_toMove_black hev
      have hl : Legal (2 * m) (sideBoard m sb) b := by
        unfold Legal; rw [sideBoard_col m sb b hb2]; omega
      apply C4W5.safe_black_step htm hl
      have htm1 : toMove (sideBoard m (sb.play b.val .black)) = .white := by
        rw [← sideBoard_play m sb b hb2 .black]
        exact C4W5.toMove_play_black htm b
      rw [sideBoard_play m sb b hb2 .black]
      have hle1 : sbAllLe5 (sb.play b.val .black) = true := sbAllLe5_play hle hlt5 .black
      have hnw1 : ¬ HasFour (2 * m) (sideBoard m (sb.play b.val .black)) .white :=
        sbHasFour_false_sound hm hle1 hnw1B
      apply C4W5.safe_white_step htm1 hnw1
      intro w hw
      rcases Grand.Cross.five w with rfl | rfl | rfl | rfl | rfl
      · rw [sideBoard_play m _ 0 (by decide) .white]
        exact checkTree_sound hm r0 _ hr0
      · rw [sideBoard_play m _ 1 (by decide) .white]
        exact checkTree_sound hm r1 _ hr1
      · exfalso
        change (sideBoard m (sb.play b.val .black) 2).length < 2 * m at hw
        rw [sideBoard_col2, bw_length] at hw
        omega
      · rw [sideBoard_play m _ 3 (by decide) .white]
        exact checkTree_sound hm r3 _ hr3
      · rw [sideBoard_play m _ 4 (by decide) .white]
        exact checkTree_sound hm r4 _ hr4

private def sb0110 : SideBoard := ⟨[], [.white, .black], [.white, .black], []⟩
private def sb0111 : SideBoard := ⟨[], [.white, .black], [.white, .black], [.white, .black]⟩
private def sb1111 : SideBoard := ⟨[.white, .black], [.white, .black], [.white, .black], [.white, .black]⟩

private def tree0110 : SmallTree :=
  .branch 1
    (.long 1 0 4)
    (.branch 0 (.claim 3 3) (.long 3 0 2) (.win 3) (.claim 3 3))
    (.branch 0 (.win 3) (.win 3) (.long 1 0 4) (.win 3))
    (.branch 0 (.claim 3 1) (.claim 3 3) (.win 3) (.claim 3 0))

private def tree0111 : SmallTree :=
  .branch 1
    (.long 1 0 4)
    (.claim 3 3)
    (.branch 0 (.win 3) (.win 3) (.long 1 0 4) (.win 3))
    (.branch 3 (.claim 1 3) (.claim 4 3) (.claim 4 1) (.claim 1 3))

private def tree1111 : SmallTree :=
  .branch 1
    (.branch 3 (.claim 1 3) (.claim 0 3) (.claim 0 1) (.claim 1 3))
    (.claim 3 3)
    (.branch 1 (.win 1) (.long 0 0 4) (.long 0 0 4) (.win 1))
    (.branch 3 (.claim 1 3) (.win 0) (.win 0) (.win 0))

private theorem check_tree0110 : checkTree sb0110 tree0110 = true := by decide +kernel
private theorem check_tree0111 : checkTree sb0111 tree0111 = true := by decide +kernel
private theorem check_tree1111 : checkTree sb1111 tree1111 = true := by decide +kernel

private theorem capped_eq_sideBoard_col2 (m : Nat) (s : Seed) :
    capped m s 2 = bw m := by
  unfold capped Grand.Passive.board bw Grand.Passive.word
  simp [Grand.Passive.base, Grand.Passive.ink, Grand.Passive.colorB]

private theorem capped_0110_eq (m : Nat) : capped m ⟨0, 1, 1, 0⟩ = sideBoard m sb0110 := by
  funext c
  fin_cases c
  · rfl
  · rfl
  · exact capped_eq_sideBoard_col2 m ⟨0, 1, 1, 0⟩
  · rfl
  · rfl

private theorem capped_0111_eq (m : Nat) : capped m ⟨0, 1, 1, 1⟩ = sideBoard m sb0111 := by
  funext c
  fin_cases c
  · rfl
  · rfl
  · exact capped_eq_sideBoard_col2 m ⟨0, 1, 1, 1⟩
  · rfl
  · rfl

private theorem capped_1111_eq (m : Nat) : capped m ⟨1, 1, 1, 1⟩ = sideBoard m sb1111 := by
  funext c
  fin_cases c
  · rfl
  · rfl
  · exact capped_eq_sideBoard_col2 m ⟨1, 1, 1, 1⟩
  · rfl
  · rfl

theorem small3_safe {m : Nat} (hm : 3 ≤ m) {s : Seed} (hs : Small3 s) :
    CanAvoidLoss (2 * m) .black (capped m s) := by
  rcases hs with rfl | rfl | rfl | rfl
  · rw [capped_0110_eq m]
    exact checkTree_sound hm tree0110 sb0110 check_tree0110
  · rw [capped_0111_eq m]
    exact checkTree_sound hm tree0111 sb0111 check_tree0111
  · apply C4W5.safe_of_mirror
    rw [mirror_root m ⟨1, 1, 1, 0⟩]
    change CanAvoidLoss (2 * m) .black (capped m ⟨0, 1, 1, 1⟩)
    rw [capped_0111_eq m]
    exact checkTree_sound hm tree0111 sb0111 check_tree0111
  · rw [capped_1111_eq m]
    exact checkTree_sound hm tree1111 sb1111 check_tree1111

#print axioms partition_non_known
#print axioms easy_case_safe
#print axioms small3_safe

end Grand.Obstructions
