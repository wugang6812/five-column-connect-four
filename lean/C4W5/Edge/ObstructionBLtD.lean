import C4W5.Edge.ObstructionCount
import C4W5.Theory.ClaimStretch
import LongThreat
import Mathlib.Tactic.FinCases

/-!
# Analytic Safety of `GroupBLt` Bounded Obstruction Roots (`ObstructionBLtD`)

Proves analytically for all `m ≥ 4` and every bounded seed `s = (a, b, c, d)` satisfying
`a ≤ 1`, `2 ≤ b < d < m`, and `c = 1 ∨ (c = 2 ∧ a = 1 ∧ 3 ≤ d)` that Black avoids loss
from `capped m s` on the `5 × (2m)` board (`CanAvoidLoss (2 * m) .black (capped m s)`).

The proof uses zero tables, zero `sorry`, zero `native_decide`, and only standard axioms.
After Black opens at `(4, 2d)`, a four-phase parity invariant maintains a single odd-height
column in `{1, 3, 4}` while keeping column `0` even `(W, B)^*`, ensuring that every
non-vertical line through any exceptional or potentially exceptional White cell is dead
or guarded by column `0`, until Black either completes the diagonal `(1, 2d-3)..(4, 2d)`
or exits into `C4W5.LongThreat.Hyp` on the horizontal threat at row `2d`.
-/

namespace Grand.Obstructions
open Connect4 (Player opponent)
open Connect4.NarrowBoards
open C4W5
open Grand.Passive (Seed side)
set_option maxHeartbeats 2000000
set_option linter.deprecated false

private theorem four (i : Fin 4) : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by
  fin_cases i <;> decide

/-! ## 1. Two-ply invariant principle with `Safe` exits -/

private theorem safe_of_inv2_exit {H : Nat} (Inv : Board 5 → Prop)
    (h0 : ∀ R, Inv R → toMove R = .white ∧ ¬ HasFour H R .white)
    (hstep : ∀ R, Inv R → ∀ c, Legal H R c →
      ¬ HasFour H (play R c .white) .white ∧
      (BoardFull H (play R c .white) ∨ ∃ e, Legal H (play R c .white) e ∧
        (HasFour H (play (play R c .white) e .black) .black ∨
         Safe H (play (play R c .white) e .black) ∨
         Inv (play (play R c .white) e .black)))) :
    ∀ R, Inv R → Safe H R := by
  have key : ∀ k R, Inv R → SafeFor H .black k R := by
    intro k
    induction k using Nat.strong_induction_on with
    | _ k ih =>
      intro R hR
      obtain ⟨htm, hnw⟩ := h0 R hR
      cases k with
      | zero => exact hnw
      | succ k =>
        refine ⟨hnw, Or.inr (Or.inr ?_)⟩
        have hne : ¬ toMove R = .black := by rw [htm]; decide
        rw [if_neg hne, htm]
        intro c hc
        obtain ⟨hnw1, hrest⟩ := hstep R hR c hc
        cases k with
        | zero => exact hnw1
        | succ k =>
          refine ⟨hnw1, ?_⟩
          rcases hrest with hfull | ⟨e, he, hout⟩
          · exact Or.inr (Or.inl hfull)
          · refine Or.inr (Or.inr ?_)
            have htb : toMove (play R c .white) = .black := toMove_play_white htm c
            rw [if_pos htb, htb]
            refine ⟨e, he, ?_⟩
            have hnw2 : ¬ HasFour H (play (play R c .white) e .black) .white :=
              fun hf => hnw1 (hasFour_play_other (by decide) hf)
            rcases hout with hwin | hsafe | hinv
            · exact safeFor_of_blackFour hnw2 hwin k
            · exact hsafe k
            · exact ih k (by omega) _ hinv
  exact fun R hR k => key k R hR

/-! ## 2. Column-level stone helpers and discipline predicates -/

private theorem stone_append_old {L : List Player} {p : Player} {r : Nat}
    (hr : r < L.length) : stone (L ++ [p]) r = stone L r := by
  rw [stone_append, if_pos hr]

private theorem stone_append_last (L : List Player) (p : Player) :
    stone (L ++ [p]) L.length = some p := by
  rw [stone_append, if_neg (Nat.lt_irrefl _), if_pos rfl]

private theorem stone_append2_old {L : List Player} {p q : Player} {r : Nat}
    (hr : r < L.length) : stone ((L ++ [p]) ++ [q]) r = stone L r := by
  rw [stone_append_old (by simp; omega), stone_append_old hr]

private theorem stone_append2_mid (L : List Player) (p q : Player) :
    stone ((L ++ [p]) ++ [q]) L.length = some p := by
  rw [stone_append_old (by simp), stone_append_last]

private theorem stone_append2_last (L : List Player) (p q : Player) :
    stone ((L ++ [p]) ++ [q]) (L.length + 1) = some q := by
  have hlen : (L ++ [p]).length = L.length + 1 := by simp
  rw [← hlen, stone_append_last]

private theorem stone_play_mono {B : Board 5} {c d : Fin 5} {p q : Player} {r : Nat}
    (hs : stone (B d) r = some q) : stone (play B c p d) r = some q := by
  by_cases h : d = c
  · subst h
    rw [play_eq, stone_append_old (stone_bound _ _ _ hs)]
    exact hs
  · rw [play_ne _ _ _ _ h]; exact hs

private theorem stone_play2_mono {B : Board 5} {w e d : Fin 5} {q : Player} {r : Nat}
    (hs : stone (B d) r = some q) :
    stone (play (play B w .white) e .black d) r = some q :=
  stone_play_mono (stone_play_mono hs)

private theorem len_play2_ge (B : Board 5) (w e d : Fin 5) :
    (B d).length ≤ (play (play B w .white) e .black d).length := by
  rw [play_len, play_len]; omega

private theorem play2_len (B : Board 5) (w e d : Fin 5) :
    (play (play B w .white) e .black d).length =
      (B d).length + (if d = w then 1 else 0) + (if d = e then 1 else 0) := by
  rw [play_len, play_len]

/-- Column `0` stays even and strictly `(W, B)^*`. -/
private def Col0OK (L : List Player) : Prop :=
  L.length % 2 = 0 ∧
  ∀ r, r < L.length → stone L r = some (if r % 2 = 0 then .white else .black)

/-- Column `4` has no `WW` pair and has a Black top whenever not full. -/
private def Col4OK (H : Nat) (L : List Player) : Prop :=
  (∀ r, r + 1 < L.length → ¬ (stone L r = some .white ∧ stone L (r + 1) = some .white)) ∧
  (L.length < H → stone L (L.length - 1) = some .black)

/-- Columns `1` and `3` have no `WW` pair except possibly `(row - 2, row - 1)`,
    and have a Black top whenever `< H` and height `≠ row - 1`. -/
private def Col13OK (H row : Nat) (L : List Player) : Prop :=
  (∀ r, r + 1 < L.length →
    stone L r = some .white → stone L (r + 1) = some .white → r = row - 2) ∧
  (L.length < H → L.length ≠ row - 1 → stone L (L.length - 1) = some .black)

private theorem col0OK_cover {L : List Player} (h : Col0OK L) :
    Col0OK ((L ++ [.white]) ++ [.black]) := by
  have hev := h.1
  refine ⟨by simp; omega, ?_⟩
  intro r hr
  simp only [List.length_append, List.length_singleton] at hr
  by_cases hlt : r < L.length
  · rw [stone_append2_old hlt]; exact h.2 r hlt
  · by_cases heq : r = L.length
    · subst heq; rw [stone_append2_mid, if_pos hev]
    · have heq2 : r = L.length + 1 := by omega
      subst heq2
      rw [stone_append2_last, if_neg (by omega)]

private theorem col4OK_cover {H : Nat} {L : List Player} (h : Col4OK H L)
    (hlt : L.length < H) :
    Col4OK H ((L ++ [.white]) ++ [.black]) := by
  refine ⟨?_, ?_⟩
  · intro r hr ⟨h1, h2⟩
    simp only [List.length_append, List.length_singleton] at hr
    by_cases hlt' : r + 1 < L.length
    · rw [stone_append2_old (by omega)] at h1
      rw [stone_append2_old hlt'] at h2
      exact h.1 r hlt' ⟨h1, h2⟩
    · by_cases heq : r + 1 = L.length
      · have hr' : r = L.length - 1 := by omega
        rw [hr', stone_append2_old (by omega), h.2 hlt] at h1
        cases h1
      · have hr' : r + 1 = L.length + 1 := by omega
        rw [hr', stone_append2_last] at h2
        cases h2
  · intro _
    have e : ((L ++ [Player.white]) ++ [Player.black]).length - 1 = L.length + 1 := by simp
    rw [e, stone_append2_last]

private theorem col4OK_black {H : Nat} {L : List Player} (h : Col4OK H L) :
    Col4OK H (L ++ [.black]) := by
  refine ⟨?_, ?_⟩
  · intro r hr ⟨h1, h2⟩
    simp only [List.length_append, List.length_singleton] at hr
    by_cases hlt' : r + 1 < L.length
    · rw [stone_append_old (by omega)] at h1
      rw [stone_append_old hlt'] at h2
      exact h.1 r hlt' ⟨h1, h2⟩
    · have heq : r + 1 = L.length := by omega
      rw [heq, stone_append_last] at h2
      cases h2
  · intro _
    have e : (L ++ [Player.black]).length - 1 = L.length := by simp
    rw [e, stone_append_last]

private theorem col4OK_fillW {H : Nat} {L : List Player} (h : Col4OK H L)
    (hfull : L.length + 1 = H) :
    Col4OK H (L ++ [.white]) := by
  refine ⟨?_, ?_⟩
  · intro r hr ⟨h1, h2⟩
    simp only [List.length_append, List.length_singleton] at hr
    by_cases hlt' : r + 1 < L.length
    · rw [stone_append_old (by omega)] at h1
      rw [stone_append_old hlt'] at h2
      exact h.1 r hlt' ⟨h1, h2⟩
    · have hr' : r = L.length - 1 := by omega
      rw [hr', stone_append_old (by omega), h.2 (by omega)] at h1
      cases h1
  · intro hlt; simp at hlt; omega

private theorem col13OK_cover {H row : Nat} {L : List Player} (h : Col13OK H row L)
    (hlt : L.length < H) :
    Col13OK H row ((L ++ [.white]) ++ [.black]) := by
  refine ⟨?_, ?_⟩
  · intro r hr h1 h2
    simp only [List.length_append, List.length_singleton] at hr
    by_cases hlt' : r + 1 < L.length
    · rw [stone_append2_old (by omega)] at h1
      rw [stone_append2_old hlt'] at h2
      exact h.1 r hlt' h1 h2
    · by_cases heq : r + 1 = L.length
      · have hr' : r = L.length - 1 := by omega
        rw [hr', stone_append2_old (by omega)] at h1
        by_cases hne : L.length = row - 1
        · omega
        · rw [h.2 hlt hne] at h1; cases h1
      · have hr' : r + 1 = L.length + 1 := by omega
        rw [hr', stone_append2_last] at h2
        cases h2
  · intro _ _
    have e : ((L ++ [Player.white]) ++ [Player.black]).length - 1 = L.length + 1 := by simp
    rw [e, stone_append2_last]

private theorem col13OK_black {H row : Nat} {L : List Player} (h : Col13OK H row L) :
    Col13OK H row (L ++ [.black]) := by
  refine ⟨?_, ?_⟩
  · intro r hr h1 h2
    simp only [List.length_append, List.length_singleton] at hr
    by_cases hlt' : r + 1 < L.length
    · rw [stone_append_old (by omega)] at h1
      rw [stone_append_old hlt'] at h2
      exact h.1 r hlt' h1 h2
    · have heq : r + 1 = L.length := by omega
      rw [heq, stone_append_last] at h2
      cases h2
  · intro _ _
    have e : (L ++ [Player.black]).length - 1 = L.length := by simp
    rw [e, stone_append_last]

private theorem col13OK_white {H row : Nat} {L : List Player} (h : Col13OK H row L)
    (hlt : L.length < H) (hne : L.length ≠ row - 1)
    (hend : L.length + 1 = H ∨ L.length + 1 = row - 1) :
    Col13OK H row (L ++ [.white]) := by
  refine ⟨?_, ?_⟩
  · intro r hr h1 h2
    simp only [List.length_append, List.length_singleton] at hr
    by_cases hlt' : r + 1 < L.length
    · rw [stone_append_old (by omega)] at h1
      rw [stone_append_old hlt'] at h2
      exact h.1 r hlt' h1 h2
    · have hr' : r = L.length - 1 := by omega
      rw [hr', stone_append_old (by omega), h.2 hlt hne] at h1
      cases h1
  · intro hlt' hne'
    simp only [List.length_append, List.length_singleton] at hlt' hne'
    omega

/-! ## 3. Common board invariants, Dead-line theorem, and LongThreat / Win exits -/

private structure Common (m d : Nat) (B : Board 5) : Prop where
  hd3 : 3 ≤ d
  hdm : d < m
  valid : Valid (2 * m) B
  tm : toMove B = .white
  len2 : (B 2).length = 2 * m
  col2 : ∀ r, r < 2 * m → stone (B 2) r = some (if r % 2 = 0 then .black else .white)
  col0 : Col0OK (B 0)
  len4 : 2 * d + 1 ≤ (B 4).length
  b4_1 : stone (B 4) 1 = some .black
  b4_3 : stone (B 4) 3 = some .black
  b4_rm1 : stone (B 4) (2 * d - 1) = some .black
  b4_r : stone (B 4) (2 * d) = some .black
  col4 : Col4OK (2 * m) (B 4)
  len1 : 4 ≤ (B 1).length
  b1_1 : stone (B 1) 1 = some .black
  b1_3 : stone (B 1) 3 = some .black
  col1 : Col13OK (2 * m) (2 * d) (B 1)
  len3 : 2 ≤ (B 3).length
  b3_1 : stone (B 3) 1 = some .black
  col3 : Col13OK (2 * m) (2 * d) (B 3)

private theorem common_of_step {m d : Nat} {B : Board 5} (hC : Common m d B)
    {w e : Fin 5} (hw : Legal (2 * m) B w) (he : Legal (2 * m) (play B w .white) e)
    (h0 : Col0OK (play (play B w .white) e .black 0))
    (h4 : Col4OK (2 * m) (play (play B w .white) e .black 4))
    (h1 : Col13OK (2 * m) (2 * d) (play (play B w .white) e .black 1))
    (h3 : Col13OK (2 * m) (2 * d) (play (play B w .white) e .black 3)) :
    Common m d (play (play B w .white) e .black) := by
  have hw2 : w ≠ 2 := by
    rintro rfl; change (B 2).length < 2 * m at hw; have := hC.len2; omega
  have he2 : e ≠ 2 := by
    rintro rfl
    change (play B w .white 2).length < 2 * m at he
    rw [play_ne _ _ _ _ hw2.symm] at he
    have := hC.len2; omega
  have hcol2eq : play (play B w .white) e .black 2 = B 2 := by
    rw [play_ne _ _ _ _ he2.symm, play_ne _ _ _ _ hw2.symm]
  exact {
    hd3 := hC.hd3
    hdm := hC.hdm
    valid := play_valid (play_valid hC.valid hw) he
    tm := toMove_play_black (toMove_play_white hC.tm w) e
    len2 := by rw [hcol2eq]; exact hC.len2
    col2 := by rw [hcol2eq]; exact hC.col2
    col0 := h0
    len4 := le_trans hC.len4 (len_play2_ge B w e 4)
    b4_1 := stone_play2_mono hC.b4_1
    b4_3 := stone_play2_mono hC.b4_3
    b4_rm1 := stone_play2_mono hC.b4_rm1
    b4_r := stone_play2_mono hC.b4_r
    col4 := h4
    len1 := le_trans hC.len1 (len_play2_ge B w e 1)
    b1_1 := stone_play2_mono hC.b1_1
    b1_3 := stone_play2_mono hC.b1_3
    col1 := h1
    len3 := le_trans hC.len3 (len_play2_ge B w e 3)
    b3_1 := stone_play2_mono hC.b3_1
    col3 := h3
  }

private theorem common_ntr {m d : Nat} {B : Board 5} (hC : Common m d B)
    (c : Fin 5) (hl : Legal (2 * m) B c) : ¬ TopThree B c := by
  rintro ⟨hlen, ht1, ht2, ht3⟩
  rcases Grand.Cross.five c with rfl | rfl | rfl | rfl | rfl
  · have h1 := hC.col0.2 ((B 0).length - 1) (by omega)
    have h2 := hC.col0.2 ((B 0).length - 2) (by omega)
    rw [h1] at ht1; rw [h2] at ht2
    split_ifs at ht1 ht2 <;> first | omega | exact absurd ht1 (by decide) | exact absurd ht2 (by decide)
  · have e1 : (B 1).length - 3 + 1 = (B 1).length - 2 := by omega
    have e2 : (B 1).length - 2 + 1 = (B 1).length - 1 := by omega
    have r1 := hC.col1.1 ((B 1).length - 3) (by omega) ht3 (by rw [e1]; exact ht2)
    have r2 := hC.col1.1 ((B 1).length - 2) (by omega) ht2 (by rw [e2]; exact ht1)
    omega
  · change (B 2).length < 2 * m at hl; have := hC.len2; omega
  · have e1 : (B 3).length - 3 + 1 = (B 3).length - 2 := by omega
    have e2 : (B 3).length - 2 + 1 = (B 3).length - 1 := by omega
    have r1 := hC.col3.1 ((B 3).length - 3) (by omega) ht3 (by rw [e1]; exact ht2)
    have r2 := hC.col3.1 ((B 3).length - 2) (by omega) ht2 (by rw [e2]; exact ht1)
    omega
  · have e2 : (B 4).length - 2 + 1 = (B 4).length - 1 := by omega
    exact hC.col4.1 ((B 4).length - 2) (by omega) ⟨ht2, by rw [e2]; exact ht1⟩

private theorem common_exc_cases {m d : Nat} {B : Board 5} (hC : Common m d B)
    {c : Fin 5} {r : Nat} (hcell : Exceptional B c r ∨ PotExc (2 * m) B c r) :
    (c = 0 ∧ r = 0) ∨
    (c = 1 ∧ (r = 0 ∨ r = 2 * d - 1)) ∨
    (c = 3 ∧ (r = 0 ∨ r = 2 * d - 1)) ∨
    (c = 4 ∧ r = 0) := by
  have hd3 := hC.hd3
  rcases Grand.Cross.five c with rfl | rfl | rfl | rfl | rfl
  · left; refine ⟨rfl, ?_⟩
    rcases hcell with ⟨h1, rfl | h2⟩ | ⟨rfl, hlt, h0 | htop⟩
    · rfl
    · have hr := stone_bound _ _ _ h1
      by_cases hz : r = 0
      · exact hz
      · have hs1 := hC.col0.2 r hr
        have hs2 := hC.col0.2 (r - 1) (by omega)
        rw [hs1] at h1; rw [hs2] at h2
        split_ifs at h1 h2 <;> first | omega | exact absurd h1 (by decide) | exact absurd h2 (by decide)
    · exact h0
    · by_cases hz : (B 0).length = 0
      · exact hz
      · have hs := hC.col0.2 ((B 0).length - 1) (by omega)
        have hev := hC.col0.1
        rw [hs, if_neg (by omega)] at htop
        cases htop
  · right; left; refine ⟨rfl, ?_⟩
    rcases hcell with ⟨h1, rfl | h2⟩ | ⟨rfl, hlt, h0 | htop⟩
    · exact Or.inl rfl
    · by_cases hz : r = 0
      · exact Or.inl hz
      · have hr := stone_bound _ _ _ h1
        have e : r - 1 + 1 = r := by omega
        have := hC.col1.1 (r - 1) (by omega) h2 (by rw [e]; exact h1)
        exact Or.inr (by omega)
    · have := hC.len1; omega
    · by_cases heq : (B 1).length = 2 * d - 1
      · exact Or.inr heq
      · rw [hC.col1.2 hlt heq] at htop; cases htop
  · exfalso
    rcases hcell with ⟨h1, rfl | h2⟩ | ⟨_, hlt, _⟩
    · have hs := hC.col2 0 (by have := hC.hdm; omega)
      rw [hs] at h1; cases h1
    · have hr := stone_bound _ _ _ h1
      rw [hC.len2] at hr
      by_cases hz : r = 0
      · subst hz; have hs := hC.col2 0 (by have := hC.hdm; omega); rw [hs] at h1; cases h1
      · have hs1 := hC.col2 r hr
        have hs2 := hC.col2 (r - 1) (by omega)
        rw [hs1] at h1; rw [hs2] at h2
        split_ifs at h1 h2 <;> first | omega | exact absurd h1 (by decide) | exact absurd h2 (by decide)
    · have := hC.len2; omega
  · right; right; left; refine ⟨rfl, ?_⟩
    rcases hcell with ⟨h1, rfl | h2⟩ | ⟨rfl, hlt, h0 | htop⟩
    · exact Or.inl rfl
    · by_cases hz : r = 0
      · exact Or.inl hz
      · have hr := stone_bound _ _ _ h1
        have e : r - 1 + 1 = r := by omega
        have := hC.col3.1 (r - 1) (by omega) h2 (by rw [e]; exact h1)
        exact Or.inr (by omega)
    · have := hC.len3; omega
    · by_cases heq : (B 3).length = 2 * d - 1
      · exact Or.inr heq
      · rw [hC.col3.2 hlt heq] at htop; cases htop
  · right; right; right; refine ⟨rfl, ?_⟩
    rcases hcell with ⟨h1, rfl | h2⟩ | ⟨rfl, hlt, h0 | htop⟩
    · rfl
    · by_cases hz : r = 0
      · exact hz
      · have hr := stone_bound _ _ _ h1
        have e : r - 1 + 1 = r := by omega
        exact absurd ⟨h2, by rw [e]; exact h1⟩ (hC.col4.1 (r - 1) (by omega))
    · have := hC.len4; omega
    · rw [hC.col4.2 hlt] at htop; cases htop

private theorem common_cell_black {m : Nat} {B : Board 5}
    {c : Fin 5} {r : Nat} (hr : r < 2 * m) (hs : stone (B c) r = some .black) :
    cellAtInt (2 * m) B (c.val : Int) (r : Int) = some .black := by
  rw [cellAtInt_fin B c (r : Int) (by omega) (by omega)]
  simpa using hs

private theorem common_col2_black {m d : Nat} {B : Board 5} (hC : Common m d B)
    {r : Nat} (hr : r < 2 * m) (hev : r % 2 = 0) :
    cellAtInt (2 * m) B 2 (r : Int) = some .black := by
  have hs := hC.col2 r hr
  rw [if_pos hev] at hs
  exact common_cell_black (c := 2) (m := m) hr hs

private theorem common_col0_black_or_guard {m d : Nat} {B : Board 5} (hC : Common m d B)
    {t : Fin 5} {rho : Nat} {Q : Fin 5 → Prop} (h0Q : t = 0 ∨ Q 0)
    {r : Nat} (hr : r < 2 * m) (hodd : r % 2 = 1) :
    cellAtInt (2 * m) B 0 (r : Int) = some .black ∨
    C4W5.LongThreat.Guard t rho Q (fun q => (B q).length) 0 (r : Int) := by
  by_cases hlt : r < (B 0).length
  · left
    have hs := hC.col0.2 r hlt
    rw [if_neg (by omega)] at hs
    exact common_cell_black (c := 0) (m := m) hr hs
  · right
    left
    refine ⟨0, h0Q.imp Eq.symm id, rfl, ?_, ?_⟩
    · dsimp only; have hev := hC.col0.1; omega
    · dsimp only; have hev := hC.col0.1; omega

private theorem common_dead {m d : Nat} {B : Board 5} (hC : Common m d B)
    {t : Fin 5} {rho : Nat} {Q : Fin 5 → Prop} (h0Q : t = 0 ∨ Q 0)
    (c : Fin 5) (r : Nat) (hcell : Exceptional B c r ∨ PotExc (2 * m) B c r) :
    C4W5.LongThreat.Dead (2 * m) B t rho Q (fun q => (B q).length) c r := by
  have hd3 := hC.hd3
  have hdm := hC.hdm
  have hc2_0 : cellAtInt (2 * m) B 2 0 = some .black :=
    common_col2_black hC (r := 0) (by omega) (by decide)
  have hc2_2 : cellAtInt (2 * m) B 2 2 = some .black :=
    common_col2_black hC (r := 2) (by omega) (by decide)
  have hc2_rm2 : cellAtInt (2 * m) B 2 ((2 * d - 2 : Nat) : Int) = some .black :=
    common_col2_black hC (r := 2 * d - 2) (by omega) (by omega)
  have hc2_r : cellAtInt (2 * m) B 2 ((2 * d : Nat) : Int) = some .black :=
    common_col2_black hC (r := 2 * d) (by omega) (by omega)
  have hc1_1 : cellAtInt (2 * m) B 1 1 = some .black :=
    common_cell_black (c := 1) (m := m) (r := 1) (by omega) hC.b1_1
  have hc4_3 : cellAtInt (2 * m) B 4 3 = some .black :=
    common_cell_black (c := 4) (m := m) (r := 3) (by omega) hC.b4_3
  have hc4_rm1 : cellAtInt (2 * m) B 4 ((2 * d - 1 : Nat) : Int) = some .black :=
    common_cell_black (c := 4) (m := m) (r := 2 * d - 1) (by omega) hC.b4_rm1
  have hc0_3 := common_col0_black_or_guard hC (rho := rho) h0Q (r := 3) (by omega) (by decide)
  have hc0_rm1 := common_col0_black_or_guard hC (rho := rho) h0Q (r := 2 * d - 1) (by omega) (by omega)
  intro dy hdy i
  have hdy' : dy = 0 ∨ dy = 1 ∨ dy = -1 := by simpa using hdy
  rcases common_exc_cases hC hcell with
    ⟨rfl, rfl⟩ | ⟨rfl, rfl | rfl⟩ | ⟨rfl, rfl | rfl⟩ | ⟨rfl, rfl⟩
  · -- (0, 0)
    rcases four i with rfl | rfl | rfl | rfl
    · rcases hdy' with rfl | rfl | rfl
      · exact ⟨2, Or.inl (by simpa using hc2_0)⟩
      · exact ⟨1, Or.inl (by simpa using hc1_1)⟩
      · exact ⟨1, Or.inr (Or.inr (by omega))⟩
    · exact ⟨0, Or.inr (Or.inr (by omega))⟩
    · exact ⟨0, Or.inr (Or.inr (by omega))⟩
    · exact ⟨0, Or.inr (Or.inr (by omega))⟩
  · -- (1, 0)
    rcases four i with rfl | rfl | rfl | rfl
    · rcases hdy' with rfl | rfl | rfl
      · exact ⟨1, Or.inl (by simpa using hc2_0)⟩
      · exact ⟨3, Or.inl (by simpa using hc4_3)⟩
      · exact ⟨1, Or.inr (Or.inr (by omega))⟩
    · rcases hdy' with rfl | rfl | rfl
      · exact ⟨2, Or.inl (by simpa using hc2_0)⟩
      · exact ⟨0, Or.inr (Or.inr (by omega))⟩
      · exact ⟨3, Or.inr (Or.inr (by omega))⟩
    · exact ⟨0, Or.inr (Or.inr (by omega))⟩
    · exact ⟨0, Or.inr (Or.inr (by omega))⟩
  · -- (1, 2d - 1)
    rcases four i with rfl | rfl | rfl | rfl
    · rcases hdy' with rfl | rfl | rfl
      · exact ⟨3, Or.inl (by convert hc4_rm1 using 2 <;> omega)⟩
      · exact ⟨1, Or.inl (by convert hc2_r using 2 <;> omega)⟩
      · exact ⟨1, Or.inl (by convert hc2_rm2 using 2 <;> omega)⟩
    · rcases hdy' with rfl | rfl | rfl
      · refine ⟨0, ?_⟩
        rcases hc0_rm1 with hb | hg
        · exact Or.inl (by convert hb using 2 <;> omega)
        · exact Or.inr (Or.inl (by convert hg using 2 <;> omega))
      · exact ⟨2, Or.inl (by convert hc2_r using 2 <;> omega)⟩
      · exact ⟨2, Or.inl (by convert hc2_rm2 using 2 <;> omega)⟩
    · exact ⟨0, Or.inr (Or.inr (by omega))⟩
    · exact ⟨0, Or.inr (Or.inr (by omega))⟩
  · -- (3, 0)
    rcases four i with rfl | rfl | rfl | rfl
    · exact ⟨3, Or.inr (Or.inr (by omega))⟩
    · exact ⟨3, Or.inr (Or.inr (by omega))⟩
    · rcases hdy' with rfl | rfl | rfl
      · exact ⟨1, Or.inl (by simpa using hc2_0)⟩
      · exact ⟨0, Or.inr (Or.inr (by omega))⟩
      · exact ⟨3, Or.inr (Or.inr (by omega))⟩
    · rcases hdy' with rfl | rfl | rfl
      · exact ⟨2, Or.inl (by simpa using hc2_0)⟩
      · exact ⟨0, Or.inr (Or.inr (by omega))⟩
      · refine ⟨0, ?_⟩
        rcases hc0_3 with hb | hg
        · exact Or.inl (by convert hb using 2 <;> omega)
        · exact Or.inr (Or.inl (by convert hg using 2 <;> omega))
  · -- (3, 2d - 1)
    rcases four i with rfl | rfl | rfl | rfl
    · exact ⟨3, Or.inr (Or.inr (by omega))⟩
    · exact ⟨3, Or.inr (Or.inr (by omega))⟩
    · rcases hdy' with rfl | rfl | rfl
      · exact ⟨3, Or.inl (by convert hc4_rm1 using 2 <;> omega)⟩
      · exact ⟨1, Or.inl (by convert hc2_rm2 using 2 <;> omega)⟩
      · exact ⟨1, Or.inl (by convert hc2_r using 2 <;> omega)⟩
    · rcases hdy' with rfl | rfl | rfl
      · refine ⟨0, ?_⟩
        rcases hc0_rm1 with hb | hg
        · exact Or.inl (by convert hb using 2 <;> omega)
        · exact Or.inr (Or.inl (by convert hg using 2 <;> omega))
      · exact ⟨2, Or.inl (by convert hc2_rm2 using 2 <;> omega)⟩
      · exact ⟨2, Or.inl (by convert hc2_r using 2 <;> omega)⟩
  · -- (4, 0)
    rcases four i with rfl | rfl | rfl | rfl
    · exact ⟨3, Or.inr (Or.inr (by omega))⟩
    · exact ⟨3, Or.inr (Or.inr (by omega))⟩
    · exact ⟨3, Or.inr (Or.inr (by omega))⟩
    · rcases hdy' with rfl | rfl | rfl
      · exact ⟨1, Or.inl (by simpa using hc2_0)⟩
      · exact ⟨0, Or.inr (Or.inr (by omega))⟩
      · exact ⟨1, Or.inl (by simpa using hc2_2)⟩

private theorem common_white_safe {m d : Nat} {B : Board 5} (hC : Common m d B)
    (hnw : ¬ HasFour (2 * m) B .white) (hnb : ¬ HasFour (2 * m) B .black)
    {w : Fin 5} (hw : Legal (2 * m) B w) :
    ¬ HasFour (2 * m) (play B w .white) .white := by
  refine C4W5.LongThreat.no_white hw hnw hnb (common_ntr hC w hw)
    (common_dead hC (t := 0) (rho := 2 * m) (Q := fun _ => False) (Or.inl rfl)) ?_
  intro x y hg hwhite
  obtain ⟨c2, hx2, hy0, hyH, hst⟩ := cellAtInt_some hwhite
  rcases hg with ⟨q, rfl | hfalse, hqx, hlt, _⟩ | ⟨_, hge⟩
  · dsimp only at hlt
    have hc2 : c2 = 0 := Fin.ext (by omega)
    subst hc2
    have hlen := stone_bound _ _ _ hst
    rw [play_len] at hlen
    split_ifs at hlen <;> omega
  · exact hfalse.elim
  · omega

private theorem diag_win {m d : Nat} {B : Board 5} (hd3 : 3 ≤ d) (hdm : d < m)
    (h1 : stone (B 1) (2 * d - 3) = some .black)
    (h2 : stone (B 2) (2 * d - 2) = some .black)
    (h3 : stone (B 3) (2 * d - 1) = some .black)
    (h4 : stone (B 4) (2 * d) = some .black) :
    HasFour (2 * m) B .black := by
  refine Or.inr (Or.inr (Or.inl ⟨1, ((2 * d - 3 : Nat) : Int), ?_⟩))
  intro i
  rcases four i with rfl | rfl | rfl | rfl
  · convert common_cell_black (c := 1) (m := m) (r := 2 * d - 3) (by omega) h1 using 2 <;> omega
  · convert common_cell_black (c := 2) (m := m) (r := 2 * d - 2) (by omega) h2 using 2 <;> omega
  · convert common_cell_black (c := 3) (m := m) (r := 2 * d - 1) (by omega) h3 using 2 <;> omega
  · convert common_cell_black (c := 4) (m := m) (r := 2 * d) (by omega) h4 using 2 <;> omega

private theorem longThreat_exit {m d : Nat} {B : Board 5} (hC : Common m d B)
    (hnw : ¬ HasFour (2 * m) B .white)
    {t : Fin 5} {Q : Fin 5 → Prop}
    (ht13 : t = 1 ∨ t = 3)
    (h0Q : Q 0) (hnt : ¬ Q t)
    (hodd : (B t).length % 2 = 1) (hlt : (B t).length < 2 * d)
    (hqpar : ∀ q, Q q → (B q).length % 2 = 0)
    (hthreat : (t = 1 → stone (B 3) (2 * d) = some .black) ∧
               (t = 3 → stone (B 1) (2 * d) = some .black)) :
    HasFour (2 * m) B .black ∨ Safe (2 * m) B := by
  by_cases hwin : HasFour (2 * m) B .black
  · exact Or.inl hwin
  right
  have hd3 := hC.hd3
  have hdm := hC.hdm
  have hc2_r : cellAtInt (2 * m) B 2 ((2 * d : Nat) : Int) = some .black :=
    common_col2_black hC (r := 2 * d) (by omega) (by omega)
  have hc4_r : cellAtInt (2 * m) B 4 ((2 * d : Nat) : Int) = some .black :=
    common_cell_black (c := 4) (m := m) (r := 2 * d) (by omega) hC.b4_r
  have hhyp : C4W5.LongThreat.Hyp (2 * m) B t (2 * d) Q := {
    even := by omega
    valid := hC.valid
    not_mem := hnt
    odd := by have := hC.valid t; omega
    qpar := fun q hq => by have := hC.valid q; have := hqpar q hq; omega
    target_gt := hlt
    target_lt := by omega
    target_odd := by omega
    ntr := common_ntr hC
    threat := by
      rcases ht13 with rfl | rfl
      · refine ⟨1, ((2 * d : Nat) : Int), 0, 0, by simp, by decide, by simp, ?_⟩
        intro j hj
        rcases four j with rfl | rfl | rfl | rfl
        · exact absurd rfl hj
        · convert hc2_r using 2 <;> omega
        · have hs := hthreat.1 rfl
          convert common_cell_black (c := 3) (m := m) (r := 2 * d) (by omega) hs using 2 <;> omega
        · convert hc4_r using 2 <;> omega
      · refine ⟨1, ((2 * d : Nat) : Int), 0, 2, by simp, by decide, by simp, ?_⟩
        intro j hj
        rcases four j with rfl | rfl | rfl | rfl
        · have hs := hthreat.2 rfl
          convert common_cell_black (c := 1) (m := m) (r := 2 * d) (by omega) hs using 2 <;> omega
        · convert hc2_r using 2 <;> omega
        · exact absurd rfl hj
        · convert hc4_r using 2 <;> omega
    dead := common_dead hC (Or.inr h0Q)
  }
  exact C4W5.LongThreat.hyp_safe hhyp hC.tm hnw hwin

/-! ## 4. Four-phase invariant and complete step closure -/

private def Phase (m d : Nat) (B : Board 5) : Prop :=
  -- Phase u4: col 4 odd < 2m, cols 1 and 3 even ≤ 2d - 2
  ((B 4).length % 2 = 1 ∧ (B 4).length < 2 * m ∧
   (B 1).length % 2 = 0 ∧ (B 1).length ≤ 2 * d - 2 ∧
   (B 3).length % 2 = 0 ∧ (B 3).length ≤ 2 * d - 2) ∨
  -- Phase u1: col 1 odd in [2d - 1, 2m - 1], (1, 2d - 3) = B, (|1| ≥ 2d + 1 → (1, 2d) = B), cols 3, 4 even
  ((B 1).length % 2 = 1 ∧ 2 * d - 1 ≤ (B 1).length ∧ (B 1).length < 2 * m ∧
   stone (B 1) (2 * d - 3) = some .black ∧
   (2 * d + 1 ≤ (B 1).length → stone (B 1) (2 * d) = some .black) ∧
   (B 3).length % 2 = 0 ∧ (B 3).length ≤ 2 * d - 2 ∧
   (B 4).length % 2 = 0) ∨
  -- Phase u3a: col 3 odd ≤ 2d - 1, cols 1, 4 even, |1| ≤ 2d - 2
  ((B 3).length % 2 = 1 ∧ (B 3).length ≤ 2 * d - 1 ∧
   (B 1).length % 2 = 0 ∧ (B 1).length ≤ 2 * d - 2 ∧
   (B 4).length % 2 = 0) ∨
  -- Phase u3b: col 3 odd in [2d + 1, 2m - 1], (3, 2d) = B, cols 1, 4 even, |1| ≤ 2d - 2
  ((B 3).length % 2 = 1 ∧ 2 * d + 1 ≤ (B 3).length ∧ (B 3).length < 2 * m ∧
   stone (B 3) (2 * d) = some .black ∧
   (B 1).length % 2 = 0 ∧ (B 1).length ≤ 2 * d - 2 ∧
   (B 4).length % 2 = 0)

private structure Inv (m d : Nat) (B : Board 5) : Prop where
  common : Common m d B
  nw : ¬ HasFour (2 * m) B .white
  nb : ¬ HasFour (2 * m) B .black
  phase : Phase m d B

private theorem finish_inv {m d : Nat} {B' : Board 5}
    (hC' : Common m d B') (hnw' : ¬ HasFour (2 * m) B' .white) (hph' : Phase m d B') :
    HasFour (2 * m) B' .black ∨ Safe (2 * m) B' ∨ Inv m d B' := by
  by_cases hwin : HasFour (2 * m) B' .black
  · exact Or.inl hwin
  · exact Or.inr (Or.inr ⟨hC', hnw', hwin, hph'⟩)

private theorem finish_long {m d : Nat} {B' : Board 5}
    (h : HasFour (2 * m) B' .black ∨ Safe (2 * m) B') :
    HasFour (2 * m) B' .black ∨ Safe (2 * m) B' ∨ Inv m d B' := by
  rcases h with hw | hs
  · exact Or.inl hw
  · exact Or.inr (Or.inl hs)

/-- Helper: same-column cover `w = e` preserves `Common` whenever `w ∈ {0, 1, 3, 4}`. -/
private theorem common_cover {m d : Nat} {B : Board 5} (hC : Common m d B)
    {w : Fin 5} (hw : Legal (2 * m) B w) (he : Legal (2 * m) (play B w .white) w) :
    Common m d (play (play B w .white) w .black) := by
  have hw' : (B w).length < 2 * m := hw
  rcases Grand.Cross.five w with rfl | rfl | rfl | rfl | rfl
  · refine common_of_step hC hw he ?_ ?_ ?_ ?_
    · rw [play_eq, play_eq]; exact col0OK_cover hC.col0
    · rw [play_ne _ _ _ _ (by decide), play_ne _ _ _ _ (by decide)]; exact hC.col4
    · rw [play_ne _ _ _ _ (by decide), play_ne _ _ _ _ (by decide)]; exact hC.col1
    · rw [play_ne _ _ _ _ (by decide), play_ne _ _ _ _ (by decide)]; exact hC.col3
  · refine common_of_step hC hw he ?_ ?_ ?_ ?_
    · rw [play_ne _ _ _ _ (by decide), play_ne _ _ _ _ (by decide)]; exact hC.col0
    · rw [play_ne _ _ _ _ (by decide), play_ne _ _ _ _ (by decide)]; exact hC.col4
    · rw [play_eq, play_eq]; exact col13OK_cover hC.col1 hw'
    · rw [play_ne _ _ _ _ (by decide), play_ne _ _ _ _ (by decide)]; exact hC.col3
  · exfalso; have := hC.len2; omega
  · refine common_of_step hC hw he ?_ ?_ ?_ ?_
    · rw [play_ne _ _ _ _ (by decide), play_ne _ _ _ _ (by decide)]; exact hC.col0
    · rw [play_ne _ _ _ _ (by decide), play_ne _ _ _ _ (by decide)]; exact hC.col4
    · rw [play_ne _ _ _ _ (by decide), play_ne _ _ _ _ (by decide)]; exact hC.col1
    · rw [play_eq, play_eq]; exact col13OK_cover hC.col3 hw'
  · refine common_of_step hC hw he ?_ ?_ ?_ ?_
    · rw [play_ne _ _ _ _ (by decide), play_ne _ _ _ _ (by decide)]; exact hC.col0
    · rw [play_eq, play_eq]; exact col4OK_cover hC.col4 hw'
    · rw [play_ne _ _ _ _ (by decide), play_ne _ _ _ _ (by decide)]; exact hC.col1
    · rw [play_ne _ _ _ _ (by decide), play_ne _ _ _ _ (by decide)]; exact hC.col3

private theorem inv_step {m d : Nat} (R : Board 5) (inv : Inv m d R)
    (w : Fin 5) (hw : Legal (2 * m) R w) :
    ¬ HasFour (2 * m) (play R w .white) .white ∧
    (BoardFull (2 * m) (play R w .white) ∨ ∃ e, Legal (2 * m) (play R w .white) e ∧
      (HasFour (2 * m) (play (play R w .white) e .black) .black ∨
       Safe (2 * m) (play (play R w .white) e .black) ∨
       Inv m d (play (play R w .white) e .black))) := by
  have hC := inv.common
  have hd3 := hC.hd3
  have hdm := hC.hdm
  have hnw1 : ¬ HasFour (2 * m) (play R w .white) .white :=
    common_white_safe hC inv.nw inv.nb hw
  refine ⟨hnw1, Or.inr ?_⟩
  have mk_nw2 : ∀ e, ¬ HasFour (2 * m) (play (play R w .white) e .black) .white :=
    fun e hf => hnw1 (hasFour_play_other (by decide) hf)
  have hw_lt : (R w).length < 2 * m := hw
  rcases Grand.Cross.five w with rfl | rfl | rfl | rfl | rfl
  · -- w = 0: always cover immediately in every phase
    have he : Legal (2 * m) (play R 0 .white) 0 := by
      change (play R 0 .white 0).length < 2 * m
      rw [play_len]; simp; have := hC.col0.1; omega
    refine ⟨0, he, finish_inv (common_cover hC hw he) (mk_nw2 0) ?_⟩
    have e1 : play (play R 0 .white) 0 .black 1 = R 1 := by
      rw [play_ne _ _ _ _ (by decide), play_ne _ _ _ _ (by decide)]
    have e3 : play (play R 0 .white) 0 .black 3 = R 3 := by
      rw [play_ne _ _ _ _ (by decide), play_ne _ _ _ _ (by decide)]
    have e4 : play (play R 0 .white) 0 .black 4 = R 4 := by
      rw [play_ne _ _ _ _ (by decide), play_ne _ _ _ _ (by decide)]
    unfold Phase at *
    rw [e1, e3, e4]
    exact inv.phase
  · -- w = 1
    rcases inv.phase with
      ⟨h4o, h4lt, h1e, h1le, h3e, h3le⟩ |
      ⟨h1o, h1ge, h1lt, hb1m3, hb1r, h3e, h3le, h4e⟩ |
      ⟨h3o, h3le, h1e, h1le, h4e⟩ |
      ⟨h3o, h3ge, h3lt, hb3r, h1e, h1le, h4e⟩
    · -- Phase u4, w = 1
      by_cases h1eq : (R 1).length = 2 * d - 2
      · -- Switch: play col 4 -> Phase u1
        have he : Legal (2 * m) (play R 1 .white) 4 := by
          change (play R 1 .white 4).length < 2 * m
          rw [play_ne _ _ _ _ (by decide)]; exact h4lt
        have hb1m3 : stone (R 1) (2 * d - 3) = some .black := by
          have := hC.col1.2 hw_lt (by omega)
          rwa [h1eq] at this
        have hC' : Common m d (play (play R 1 .white) 4 .black) := by
          refine common_of_step hC hw he ?_ ?_ ?_ ?_
          · rw [play_ne _ _ _ _ (by decide), play_ne _ _ _ _ (by decide)]; exact hC.col0
          · rw [play_eq, play_ne _ _ _ _ (by decide)]; exact col4OK_black hC.col4
          · rw [play_ne _ _ _ _ (by decide), play_eq]
            exact col13OK_white hC.col1 hw_lt (by omega) (Or.inr (by omega))
          · rw [play_ne _ _ _ _ (by decide), play_ne _ _ _ _ (by decide)]; exact hC.col3
        refine ⟨4, he, finish_inv hC' (mk_nw2 4) (Or.inr (Or.inl ?_))⟩
        have l1 := play2_len R 1 4 1; simp at l1
        have l3 := play2_len R 1 4 3; simp at l3
        have l4 := play2_len R 1 4 4; simp at l4
        exact ⟨by omega, by omega, by omega, stone_play2_mono hb1m3,
          fun h => by omega, by omega, by omega, by omega⟩
      · -- Cover col 1 -> stay Phase u4
        have he : Legal (2 * m) (play R 1 .white) 1 := by
          change (play R 1 .white 1).length < 2 * m
          rw [play_len]; simp; omega
        refine ⟨1, he, finish_inv (common_cover hC hw he) (mk_nw2 1) (Or.inl ?_)⟩
        have l1 := play2_len R 1 1 1; simp at l1
        have l3 := play2_len R 1 1 3; simp at l3
        have l4 := play2_len R 1 1 4; simp at l4
        exact ⟨by omega, by omega, by omega, by omega, by omega, by omega⟩
    · -- Phase u1, w = 1
      by_cases hfull : (R 1).length + 1 = 2 * m
      · -- Col 1 filled! Play col 3 -> LongThreat at (3, 2d)
        have he : Legal (2 * m) (play R 1 .white) 3 := by
          change (play R 1 .white 3).length < 2 * m
          rw [play_ne _ _ _ _ (by decide)]; omega
        have hC' : Common m d (play (play R 1 .white) 3 .black) := by
          refine common_of_step hC hw he ?_ ?_ ?_ ?_
          · rw [play_ne _ _ _ _ (by decide), play_ne _ _ _ _ (by decide)]; exact hC.col0
          · rw [play_ne _ _ _ _ (by decide), play_ne _ _ _ _ (by decide)]; exact hC.col4
          · rw [play_ne _ _ _ _ (by decide), play_eq]
            exact col13OK_white hC.col1 hw_lt (by omega) (Or.inl hfull)
          · rw [play_eq, play_ne _ _ _ _ (by decide)]; exact col13OK_black hC.col3
        have hb1r' : stone (play (play R 1 .white) 3 .black 1) (2 * d) = some .black :=
          stone_play2_mono (hb1r (by omega))
        have l3 := play2_len R 1 3 3; simp at l3
        have l4 := play2_len R 1 3 4; simp at l4
        refine ⟨3, he, finish_long (longThreat_exit hC' (mk_nw2 3)
          (t := 3) (Q := fun q => q = 0 ∨ q = 4) (Or.inr rfl) (Or.inl rfl) (by decide)
          (by omega) (by omega)
          (fun q hq => by
            rcases hq with rfl | rfl
            · exact hC'.col0.1
            · omega)
          ⟨(by intro h; cases h), fun _ => hb1r'⟩)⟩
      · -- Cover col 1 -> stay Phase u1
        have he : Legal (2 * m) (play R 1 .white) 1 := by
          change (play R 1 .white 1).length < 2 * m
          rw [play_len]; simp; omega
        refine ⟨1, he, finish_inv (common_cover hC hw he) (mk_nw2 1) (Or.inr (Or.inl ?_))⟩
        have l1 := play2_len R 1 1 1; simp at l1
        have l3 := play2_len R 1 1 3; simp at l3
        have l4 := play2_len R 1 1 4; simp at l4
        refine ⟨by omega, by omega, by omega, stone_play2_mono hb1m3, ?_, by omega, by omega, by omega⟩
        intro _
        by_cases heq : (R 1).length = 2 * d - 1
        · rw [play_eq, play_eq]
          have er : 2 * d = (R 1).length + 1 := by omega
          rw [er, stone_append2_last]
        · exact stone_play2_mono (hb1r (by omega))
    · -- Phase u3a, w = 1
      by_cases h1eq : (R 1).length = 2 * d - 2
      · -- Play col 3: either wins at (3, 2d - 1) or switches to Phase u1!
        have he : Legal (2 * m) (play R 1 .white) 3 := by
          change (play R 1 .white 3).length < 2 * m
          rw [play_ne _ _ _ _ (by decide)]; omega
        have hb1m3 : stone (R 1) (2 * d - 3) = some .black := by
          have := hC.col1.2 hw_lt (by omega)
          rwa [h1eq] at this
        by_cases h3eq : (R 3).length = 2 * d - 1
        · -- Immediate diagonal win!
          refine ⟨3, he, Or.inl ?_⟩
          have hb3 : stone (play (play R 1 .white) 3 .black 3) (2 * d - 1) = some .black := by
            rw [play_eq, play_ne _ _ _ _ (by decide), ← h3eq, stone_append_last]
          have hb2 : stone (play (play R 1 .white) 3 .black 2) (2 * d - 2) = some .black := by
            have hs := hC.col2 (2 * d - 2) (by omega)
            rw [if_pos (by omega)] at hs
            exact stone_play2_mono hs
          exact diag_win hd3 hdm (stone_play2_mono hb1m3) hb2 hb3 (stone_play2_mono hC.b4_r)
        · -- Switch to Phase u1
          have hC' : Common m d (play (play R 1 .white) 3 .black) := by
            refine common_of_step hC hw he ?_ ?_ ?_ ?_
            · rw [play_ne _ _ _ _ (by decide), play_ne _ _ _ _ (by decide)]; exact hC.col0
            · rw [play_ne _ _ _ _ (by decide), play_ne _ _ _ _ (by decide)]; exact hC.col4
            · rw [play_ne _ _ _ _ (by decide), play_eq]
              exact col13OK_white hC.col1 hw_lt (by omega) (Or.inr (by omega))
            · rw [play_eq, play_ne _ _ _ _ (by decide)]; exact col13OK_black hC.col3
          refine ⟨3, he, finish_inv hC' (mk_nw2 3) (Or.inr (Or.inl ?_))⟩
          have l1 := play2_len R 1 3 1; simp at l1
          have l3 := play2_len R 1 3 3; simp at l3
          have l4 := play2_len R 1 3 4; simp at l4
          exact ⟨by omega, by omega, by omega, stone_play2_mono hb1m3,
            fun h => by omega, by omega, by omega, by omega⟩
      · -- Cover col 1 -> stay Phase u3a
        have he : Legal (2 * m) (play R 1 .white) 1 := by
          change (play R 1 .white 1).length < 2 * m
          rw [play_len]; simp; omega
        refine ⟨1, he, finish_inv (common_cover hC hw he) (mk_nw2 1) (Or.inr (Or.inr (Or.inl ?_)))⟩
        have l1 := play2_len R 1 1 1; simp at l1
        have l3 := play2_len R 1 1 3; simp at l3
        have l4 := play2_len R 1 1 4; simp at l4
        exact ⟨by omega, by omega, by omega, by omega, by omega⟩
    · -- Phase u3b, w = 1
      by_cases h1eq : (R 1).length = 2 * d - 2
      · -- Play col 3 -> LongThreat at (1, 2d) with Q = {0, 3, 4}
        have he : Legal (2 * m) (play R 1 .white) 3 := by
          change (play R 1 .white 3).length < 2 * m
          rw [play_ne _ _ _ _ (by decide)]; exact h3lt
        have hC' : Common m d (play (play R 1 .white) 3 .black) := by
          refine common_of_step hC hw he ?_ ?_ ?_ ?_
          · rw [play_ne _ _ _ _ (by decide), play_ne _ _ _ _ (by decide)]; exact hC.col0
          · rw [play_ne _ _ _ _ (by decide), play_ne _ _ _ _ (by decide)]; exact hC.col4
          · rw [play_ne _ _ _ _ (by decide), play_eq]
            exact col13OK_white hC.col1 hw_lt (by omega) (Or.inr (by omega))
          · rw [play_eq, play_ne _ _ _ _ (by decide)]; exact col13OK_black hC.col3
        have l1 := play2_len R 1 3 1; simp at l1
        have l3 := play2_len R 1 3 3; simp at l3
        have l4 := play2_len R 1 3 4; simp at l4
        refine ⟨3, he, finish_long (longThreat_exit hC' (mk_nw2 3)
          (t := 1) (Q := fun q => q = 0 ∨ q = 3 ∨ q = 4) (Or.inl rfl) (Or.inl rfl) (by decide)
          (by omega) (by omega)
          (fun q hq => by
            rcases hq with rfl | rfl | rfl
            · exact hC'.col0.1
            · omega
            · omega)
          ⟨fun _ => stone_play2_mono hb3r, (by intro h; cases h)⟩)⟩
      · -- Cover col 1 -> stay Phase u3b
        have he : Legal (2 * m) (play R 1 .white) 1 := by
          change (play R 1 .white 1).length < 2 * m
          rw [play_len]; simp; omega
        refine ⟨1, he, finish_inv (common_cover hC hw he) (mk_nw2 1) (Or.inr (Or.inr (Or.inr ?_)))⟩
        have l1 := play2_len R 1 1 1; simp at l1
        have l3 := play2_len R 1 1 3; simp at l3
        have l4 := play2_len R 1 1 4; simp at l4
        exact ⟨by omega, by omega, by omega, stone_play2_mono hb3r, by omega, by omega, by omega⟩
  · -- w = 2 (impossible: col 2 is full)
    exfalso; have := hC.len2; omega
  · -- w = 3
    rcases inv.phase with
      ⟨h4o, h4lt, h1e, h1le, h3e, h3le⟩ |
      ⟨h1o, h1ge, h1lt, hb1m3, hb1r, h3e, h3le, h4e⟩ |
      ⟨h3o, h3le, h1e, h1le, h4e⟩ |
      ⟨h3o, h3ge, h3lt, hb3r, h1e, h1le, h4e⟩
    · -- Phase u4, w = 3
      by_cases h3eq : (R 3).length = 2 * d - 2
      · by_cases h1eq : (R 1).length = 2 * d - 2
        · -- Immediate diagonal win at (3, 2d - 1)!
          have he : Legal (2 * m) (play R 3 .white) 3 := by
            change (play R 3 .white 3).length < 2 * m
            rw [play_len]; simp; omega
          refine ⟨3, he, Or.inl ?_⟩
          have hb1m3 : stone (R 1) (2 * d - 3) = some .black := by
            have := hC.col1.2 (by omega) (by omega)
            rwa [h1eq] at this
          have hb3 : stone (play (play R 3 .white) 3 .black 3) (2 * d - 1) = some .black := by
            rw [play_eq, play_eq]
            have er : 2 * d - 1 = (R 3).length + 1 := by omega
            rw [er, stone_append2_last]
          have hb2 : stone (play (play R 3 .white) 3 .black 2) (2 * d - 2) = some .black := by
            have hs := hC.col2 (2 * d - 2) (by omega)
            rw [if_pos (by omega)] at hs
            exact stone_play2_mono hs
          exact diag_win hd3 hdm (stone_play2_mono hb1m3) hb2 hb3 (stone_play2_mono hC.b4_r)
        · -- Switch: play col 4 -> Phase u3a
          have he : Legal (2 * m) (play R 3 .white) 4 := by
            change (play R 3 .white 4).length < 2 * m
            rw [play_ne _ _ _ _ (by decide)]; exact h4lt
          have hC' : Common m d (play (play R 3 .white) 4 .black) := by
            refine common_of_step hC hw he ?_ ?_ ?_ ?_
            · rw [play_ne _ _ _ _ (by decide), play_ne _ _ _ _ (by decide)]; exact hC.col0
            · rw [play_eq, play_ne _ _ _ _ (by decide)]; exact col4OK_black hC.col4
            · rw [play_ne _ _ _ _ (by decide), play_ne _ _ _ _ (by decide)]; exact hC.col1
            · rw [play_ne _ _ _ _ (by decide), play_eq]
              exact col13OK_white hC.col3 hw_lt (by omega) (Or.inr (by omega))
          refine ⟨4, he, finish_inv hC' (mk_nw2 4) (Or.inr (Or.inr (Or.inl ?_)))⟩
          have l1 := play2_len R 3 4 1; simp at l1
          have l3 := play2_len R 3 4 3; simp at l3
          have l4 := play2_len R 3 4 4; simp at l4
          exact ⟨by omega, by omega, by omega, by omega, by omega⟩
      · -- Cover col 3 -> stay Phase u4
        have he : Legal (2 * m) (play R 3 .white) 3 := by
          change (play R 3 .white 3).length < 2 * m
          rw [play_len]; simp; omega
        refine ⟨3, he, finish_inv (common_cover hC hw he) (mk_nw2 3) (Or.inl ?_)⟩
        have l1 := play2_len R 3 3 1; simp at l1
        have l3 := play2_len R 3 3 3; simp at l3
        have l4 := play2_len R 3 3 4; simp at l4
        exact ⟨by omega, by omega, by omega, by omega, by omega, by omega⟩
    · -- Phase u1, w = 3
      have he : Legal (2 * m) (play R 3 .white) 3 := by
        change (play R 3 .white 3).length < 2 * m
        rw [play_len]; simp; omega
      by_cases h3eq : (R 3).length = 2 * d - 2
      · -- Immediate diagonal win at (3, 2d - 1)!
        refine ⟨3, he, Or.inl ?_⟩
        have hb3 : stone (play (play R 3 .white) 3 .black 3) (2 * d - 1) = some .black := by
          rw [play_eq, play_eq]
          have er : 2 * d - 1 = (R 3).length + 1 := by omega
          rw [er, stone_append2_last]
        have hb2 : stone (play (play R 3 .white) 3 .black 2) (2 * d - 2) = some .black := by
          have hs := hC.col2 (2 * d - 2) (by omega)
          rw [if_pos (by omega)] at hs
          exact stone_play2_mono hs
        exact diag_win hd3 hdm (stone_play2_mono hb1m3) hb2 hb3 (stone_play2_mono hC.b4_r)
      · -- Cover col 3 -> stay Phase u1
        refine ⟨3, he, finish_inv (common_cover hC hw he) (mk_nw2 3) (Or.inr (Or.inl ?_))⟩
        have l1 := play2_len R 3 3 1; simp at l1
        have l3 := play2_len R 3 3 3; simp at l3
        have l4 := play2_len R 3 3 4; simp at l4
        exact ⟨by omega, by omega, by omega, stone_play2_mono hb1m3,
          fun h => stone_play2_mono (hb1r (by omega)), by omega, by omega, by omega⟩
    · -- Phase u3a, w = 3
      have he : Legal (2 * m) (play R 3 .white) 3 := by
        change (play R 3 .white 3).length < 2 * m
        rw [play_len]; simp; omega
      by_cases h3eq : (R 3).length = 2 * d - 1
      · -- Cover (3, 2d) = B -> enter Phase u3b!
        refine ⟨3, he, finish_inv (common_cover hC hw he) (mk_nw2 3) (Or.inr (Or.inr (Or.inr ?_)))⟩
        have l1 := play2_len R 3 3 1; simp at l1
        have l3 := play2_len R 3 3 3; simp at l3
        have l4 := play2_len R 3 3 4; simp at l4
        have hb3r : stone (play (play R 3 .white) 3 .black 3) (2 * d) = some .black := by
          rw [play_eq, play_eq]
          have er : 2 * d = (R 3).length + 1 := by omega
          rw [er, stone_append2_last]
        exact ⟨by omega, by omega, by omega, hb3r, by omega, by omega, by omega⟩
      · -- Cover col 3 -> stay Phase u3a
        refine ⟨3, he, finish_inv (common_cover hC hw he) (mk_nw2 3) (Or.inr (Or.inr (Or.inl ?_)))⟩
        have l1 := play2_len R 3 3 1; simp at l1
        have l3 := play2_len R 3 3 3; simp at l3
        have l4 := play2_len R 3 3 4; simp at l4
        exact ⟨by omega, by omega, by omega, by omega, by omega⟩
    · -- Phase u3b, w = 3
      by_cases hfull : (R 3).length + 1 = 2 * m
      · -- Col 3 filled! Play col 1 -> LongThreat at (1, 2d) with Q = {0, 4}
        have he : Legal (2 * m) (play R 3 .white) 1 := by
          change (play R 3 .white 1).length < 2 * m
          rw [play_ne _ _ _ _ (by decide)]; omega
        have hC' : Common m d (play (play R 3 .white) 1 .black) := by
          refine common_of_step hC hw he ?_ ?_ ?_ ?_
          · rw [play_ne _ _ _ _ (by decide), play_ne _ _ _ _ (by decide)]; exact hC.col0
          · rw [play_ne _ _ _ _ (by decide), play_ne _ _ _ _ (by decide)]; exact hC.col4
          · rw [play_eq, play_ne _ _ _ _ (by decide)]; exact col13OK_black hC.col1
          · rw [play_ne _ _ _ _ (by decide), play_eq]
            exact col13OK_white hC.col3 hw_lt (by omega) (Or.inl hfull)
        have l1 := play2_len R 3 1 1; simp at l1
        have l4 := play2_len R 3 1 4; simp at l4
        refine ⟨1, he, finish_long (longThreat_exit hC' (mk_nw2 1)
          (t := 1) (Q := fun q => q = 0 ∨ q = 4) (Or.inl rfl) (Or.inl rfl) (by decide)
          (by omega) (by omega)
          (fun q hq => by
            rcases hq with rfl | rfl
            · exact hC'.col0.1
            · omega)
          ⟨fun _ => stone_play2_mono hb3r, (by intro h; cases h)⟩)⟩
      · -- Cover col 3 -> stay Phase u3b
        have he : Legal (2 * m) (play R 3 .white) 3 := by
          change (play R 3 .white 3).length < 2 * m
          rw [play_len]; simp; omega
        refine ⟨3, he, finish_inv (common_cover hC hw he) (mk_nw2 3) (Or.inr (Or.inr (Or.inr ?_)))⟩
        have l1 := play2_len R 3 3 1; simp at l1
        have l3 := play2_len R 3 3 3; simp at l3
        have l4 := play2_len R 3 3 4; simp at l4
        exact ⟨by omega, by omega, by omega, stone_play2_mono hb3r, by omega, by omega, by omega⟩
  · -- w = 4
    rcases inv.phase with
      ⟨h4o, h4lt, h1e, h1le, h3e, h3le⟩ |
      ⟨h1o, h1ge, h1lt, hb1m3, hb1r, h3e, h3le, h4e⟩ |
      ⟨h3o, h3le, h1e, h1le, h4e⟩ |
      ⟨h3o, h3ge, h3lt, hb3r, h1e, h1le, h4e⟩
    · -- Phase u4, w = 4
      by_cases hfull : (R 4).length + 1 = 2 * m
      · -- Col 4 filled!
        by_cases h1eq : (R 1).length = 2 * d - 2
        · -- Play col 1 -> Phase u1
          have he : Legal (2 * m) (play R 4 .white) 1 := by
            change (play R 4 .white 1).length < 2 * m
            rw [play_ne _ _ _ _ (by decide)]; omega
          have hb1m3 : stone (R 1) (2 * d - 3) = some .black := by
            have := hC.col1.2 (by omega) (by omega)
            rwa [h1eq] at this
          have hC' : Common m d (play (play R 4 .white) 1 .black) := by
            refine common_of_step hC hw he ?_ ?_ ?_ ?_
            · rw [play_ne _ _ _ _ (by decide), play_ne _ _ _ _ (by decide)]; exact hC.col0
            · rw [play_ne _ _ _ _ (by decide), play_eq]
              exact col4OK_fillW hC.col4 hfull
            · rw [play_eq, play_ne _ _ _ _ (by decide)]; exact col13OK_black hC.col1
            · rw [play_ne _ _ _ _ (by decide), play_ne _ _ _ _ (by decide)]; exact hC.col3
          refine ⟨1, he, finish_inv hC' (mk_nw2 1) (Or.inr (Or.inl ?_))⟩
          have l1 := play2_len R 4 1 1; simp at l1
          have l3 := play2_len R 4 1 3; simp at l3
          have l4 := play2_len R 4 1 4; simp at l4
          exact ⟨by omega, by omega, by omega, stone_play2_mono hb1m3,
            fun h => by omega, by omega, by omega, by omega⟩
        · -- Play col 3 -> Phase u3a
          have he : Legal (2 * m) (play R 4 .white) 3 := by
            change (play R 4 .white 3).length < 2 * m
            rw [play_ne _ _ _ _ (by decide)]; omega
          have hC' : Common m d (play (play R 4 .white) 3 .black) := by
            refine common_of_step hC hw he ?_ ?_ ?_ ?_
            · rw [play_ne _ _ _ _ (by decide), play_ne _ _ _ _ (by decide)]; exact hC.col0
            · rw [play_ne _ _ _ _ (by decide), play_eq]
              exact col4OK_fillW hC.col4 hfull
            · rw [play_ne _ _ _ _ (by decide), play_ne _ _ _ _ (by decide)]; exact hC.col1
            · rw [play_eq, play_ne _ _ _ _ (by decide)]; exact col13OK_black hC.col3
          refine ⟨3, he, finish_inv hC' (mk_nw2 3) (Or.inr (Or.inr (Or.inl ?_)))⟩
          have l1 := play2_len R 4 3 1; simp at l1
          have l3 := play2_len R 4 3 3; simp at l3
          have l4 := play2_len R 4 3 4; simp at l4
          exact ⟨by omega, by omega, by omega, by omega, by omega⟩
      · -- Cover col 4 -> stay Phase u4
        have he : Legal (2 * m) (play R 4 .white) 4 := by
          change (play R 4 .white 4).length < 2 * m
          rw [play_len]; simp; omega
        refine ⟨4, he, finish_inv (common_cover hC hw he) (mk_nw2 4) (Or.inl ?_)⟩
        have l1 := play2_len R 4 4 1; simp at l1
        have l3 := play2_len R 4 4 3; simp at l3
        have l4 := play2_len R 4 4 4; simp at l4
        exact ⟨by omega, by omega, by omega, by omega, by omega, by omega⟩
    · -- Phase u1, w = 4 (even -> always cover col 4)
      have he : Legal (2 * m) (play R 4 .white) 4 := by
        change (play R 4 .white 4).length < 2 * m
        rw [play_len]; simp; omega
      refine ⟨4, he, finish_inv (common_cover hC hw he) (mk_nw2 4) (Or.inr (Or.inl ?_))⟩
      have l1 := play2_len R 4 4 1; simp at l1
      have l3 := play2_len R 4 4 3; simp at l3
      have l4 := play2_len R 4 4 4; simp at l4
      exact ⟨by omega, by omega, by omega, stone_play2_mono hb1m3,
        fun h => stone_play2_mono (hb1r (by omega)), by omega, by omega, by omega⟩
    · -- Phase u3a, w = 4 (even -> always cover col 4)
      have he : Legal (2 * m) (play R 4 .white) 4 := by
        change (play R 4 .white 4).length < 2 * m
        rw [play_len]; simp; omega
      refine ⟨4, he, finish_inv (common_cover hC hw he) (mk_nw2 4) (Or.inr (Or.inr (Or.inl ?_)))⟩
      have l1 := play2_len R 4 4 1; simp at l1
      have l3 := play2_len R 4 4 3; simp at l3
      have l4 := play2_len R 4 4 4; simp at l4
      exact ⟨by omega, by omega, by omega, by omega, by omega⟩
    · -- Phase u3b, w = 4 (even -> always cover col 4)
      have he : Legal (2 * m) (play R 4 .white) 4 := by
        change (play R 4 .white 4).length < 2 * m
        rw [play_len]; simp; omega
      refine ⟨4, he, finish_inv (common_cover hC hw he) (mk_nw2 4) (Or.inr (Or.inr (Or.inr ?_)))⟩
      have l1 := play2_len R 4 4 1; simp at l1
      have l3 := play2_len R 4 4 3; simp at l3
      have l4 := play2_len R 4 4 4; simp at l4
      exact ⟨by omega, by omega, by omega, stone_play2_mono hb3r, by omega, by omega, by omega⟩

private theorem inv_safe {m d : Nat} {R : Board 5} (inv : Inv m d R) : Safe (2 * m) R :=
  safe_of_inv2_exit (Inv m d) (fun _ h => ⟨h.common.tm, h.nw⟩) inv_step R inv

/-! ## 5. Initial seed `capped m s` and opening move `B: 4` -/

private theorem capped_stone (m : Nat) (s : Seed) (c : Fin 5) (r : Nat)
    (hr : r < (capped m s c).length) :
    stone (capped m s c) r = some (if (c.val = 2) ↔ (r % 2 = 0) then .black else .white) := by
  simp only [capped, Grand.Passive.board, Grand.Passive.word_length] at hr
  change stone (Grand.Passive.word s c.val (Grand.Passive.base s m c)) r = _
  rw [Grand.Passive.stone_word s c.val (Grand.Passive.base s m c) r hr]
  congr 1
  unfold Grand.Passive.ink Grand.Passive.colorB Grand.Passive.band
  rcases Grand.Cross.five c with rfl | rfl | rfl | rfl | rfl <;>
    simp [Grand.Passive.base, Grand.Passive.side] at hr ⊢ <;>
    (split_ifs <;> first | rfl | omega)

private theorem capped_no_white_dir (m : Nat) (s : Seed) (x y dx dy : Int)
    (dir : (dx = 0 ∧ dy = 1) ∨ (dx = 1 ∧ (dy = 0 ∨ dy = 1 ∨ dy = -1))) :
    ¬ HasFourDir (2 * m) (capped m s) .white x y dx dy := by
  intro hd
  have get : ∀ i : Fin 4, ∃ c : Fin 5,
      x + (i : Int) * dx = (c.val : Int) ∧ 0 ≤ y + (i : Int) * dy ∧
      ¬ ((c.val = 2) ↔ ((y + (i : Int) * dy).toNat % 2 = 0)) := by
    intro i
    obtain ⟨c, hx, hy0, _, hst⟩ := cellAtInt_some (hd i)
    have hlt := stone_bound _ _ _ hst
    rw [capped_stone m s c _ hlt] at hst
    refine ⟨c, hx, hy0, ?_⟩
    intro hiff
    rw [if_pos hiff] at hst
    cases hst
  obtain ⟨c0, hx0, hy0, hp0⟩ := get 0
  obtain ⟨c1, hx1, hy1, hp1⟩ := get 1
  obtain ⟨c2, hx2, hy2, hp2⟩ := get 2
  obtain ⟨c3, hx3, hy3, hp3⟩ := get 3
  have e0 : ((0 : Fin 4) : Int) = 0 := rfl
  have e1 : ((1 : Fin 4) : Int) = 1 := rfl
  have e2 : ((2 : Fin 4) : Int) = 2 := rfl
  have e3 : ((3 : Fin 4) : Int) = 3 := rfl
  rw [e0] at hx0 hy0 hp0
  rw [e1] at hx1 hy1 hp1
  rw [e2] at hx2 hy2 hp2
  rw [e3] at hx3 hy3 hp3
  have hc0 := c0.isLt; have hc3 := c3.isLt
  rcases dir with ⟨rfl, rfl⟩ | ⟨rfl, rfl | rfl | rfl⟩
  · have : c0.val = c1.val := by omega
    have : (y + 1 * 1).toNat = (y + 0 * 1).toNat + 1 := by omega
    omega
  · have : c1.val = c0.val + 1 := by omega
    have : c2.val = c0.val + 2 := by omega
    have : (y + 0 * 0).toNat = (y + 1 * 0).toNat := by omega
    have : (y + 1 * 0).toNat = (y + 2 * 0).toNat := by omega
    have : (y + 2 * 0).toNat = (y + 3 * 0).toNat := by omega
    have : c0.val = 0 ∨ c0.val = 1 := by omega
    rcases this with h | h <;> omega
  · have : c1.val = c0.val + 1 := by omega
    have : c2.val = c0.val + 2 := by omega
    have : c3.val = c0.val + 3 := by omega
    have : (y + 1 * 1).toNat = (y + 0 * 1).toNat + 1 := by omega
    have : (y + 3 * 1).toNat = (y + 2 * 1).toNat + 1 := by omega
    have : c0.val = 0 ∨ c0.val = 1 := by omega
    rcases this with h | h <;> omega
  · have : c1.val = c0.val + 1 := by omega
    have : c2.val = c0.val + 2 := by omega
    have : c3.val = c0.val + 3 := by omega
    have : (y + 0 * -1).toNat = (y + 1 * -1).toNat + 1 := by omega
    have : (y + 2 * -1).toNat = (y + 3 * -1).toNat + 1 := by omega
    have : c0.val = 0 ∨ c0.val = 1 := by omega
    rcases this with h | h <;> omega

private theorem capped_no_white_four (m : Nat) (s : Seed) :
    ¬ HasFour (2 * m) (capped m s) .white := by
  rintro (⟨x, y, hd⟩ | ⟨x, y, hd⟩ | ⟨x, y, hd⟩ | ⟨x, y, hd⟩)
  all_goals exact capped_no_white_dir m s x y _ _ (by decide) hd

/-- **Main Theorem (`GroupBLt` Analytic Safety)**:
    For every `m ≥ 4` and every bounded `GroupBLt` seed `s = (a, b, c, d)`
    (`a ≤ 1`, `2 ≤ b < d < m`, `c = 1 ∨ (c = 2 ∧ a = 1 ∧ 3 ≤ d)`),
    Black avoids loss from `capped m s` on the `5 × (2m)` board. -/
theorem bltd_safe {m : Nat} (hm : 4 ≤ m) {s : Seed} (hb : bounded m s)
    (h : s.a ≤ 1 ∧ 2 ≤ s.b ∧ s.b < s.d ∧ s.d < m ∧
         (s.c = 1 ∨ (s.c = 2 ∧ s.a = 1 ∧ 3 ≤ s.d))) :
    CanAvoidLoss (2 * m) .black (capped m s) := by
  have _ := hm
  rcases hb with ⟨ha_m, hb_m, hc_m, hd_m⟩
  rcases h with ⟨ha1, hb2, hbd, hdm, hc_cases⟩
  have hd3 : 3 ≤ s.d := by omega
  have hc1 : 1 ≤ s.c := by rcases hc_cases with h | ⟨h, _, _⟩ <;> omega
  have hc2 : s.c ≤ 2 := by rcases hc_cases with h | ⟨h, _, _⟩ <;> omega
  have hlen0 : (capped m s 0).length = 2 * s.a := by
    simp [capped, Grand.Passive.board, Grand.Passive.base, Grand.Passive.side]
  have hlen1 : (capped m s 1).length = 2 * s.b := by
    simp [capped, Grand.Passive.board, Grand.Passive.base, Grand.Passive.side]
  have hlen2 : (capped m s 2).length = 2 * m := by
    simp [capped, Grand.Passive.board, Grand.Passive.base]
  have hlen3 : (capped m s 3).length = 2 * s.c := by
    simp [capped, Grand.Passive.board, Grand.Passive.base, Grand.Passive.side]
  have hlen4 : (capped m s 4).length = 2 * s.d := by
    simp [capped, Grand.Passive.board, Grand.Passive.base, Grand.Passive.side]
  have hval0 : Valid (2 * m) (capped m s) := by
    intro c
    rcases Grand.Cross.five c with rfl | rfl | rfl | rfl | rfl <;>
      simp [hlen0, hlen1, hlen2, hlen3, hlen4] <;> omega
  have htm0 : toMove (capped m s) = .black := by
    have htot : totalStones (capped m s) = 2 * (s.a + s.b + m + s.c + s.d) := by
      simp [totalStones, Fin.sum_univ_five, hlen0, hlen1, hlen2, hlen3, hlen4]; omega
    simp [toMove, htot]
  have hl4 : Legal (2 * m) (capped m s) 4 := by
    change (capped m s 4).length < 2 * m; omega
  apply safe_black_step htm0 hl4
  let B1 := play (capped m s) 4 .black
  have hnw1 : ¬ HasFour (2 * m) B1 .white :=
    fun hf => capped_no_white_four m s (hasFour_play_other (by decide) hf)
  by_cases hwin1 : HasFour (2 * m) B1 .black
  · exact fun k => safeFor_of_blackFour hnw1 hwin1 k
  have hside_st : ∀ (c : Fin 5) (r : Nat), c ≠ 2 → r < (capped m s c).length →
      stone (capped m s c) r = some (if r % 2 = 0 then .white else .black) := by
    intro c r hc2' hr
    rw [capped_stone m s c r hr]
    have hne : c.val ≠ 2 := fun hv => hc2' (Fin.ext hv)
    by_cases hev : r % 2 = 0 <;> simp [hne, hev]
  have hC1 : Common m s.d B1 := {
    hd3 := hd3
    hdm := hdm
    valid := play_valid hval0 hl4
    tm := toMove_play_black htm0 4
    len2 := by dsimp [B1]; rw [play_ne _ _ _ _ (by decide)]; exact hlen2
    col2 := by
      intro r hr
      dsimp [B1]; rw [play_ne _ _ _ _ (by decide)]
      have hs := capped_stone m s 2 r (by rw [hlen2]; exact hr)
      simpa using hs
    col0 := by
      dsimp [B1]; rw [play_ne _ _ _ _ (by decide)]
      exact ⟨by omega, fun r hr => hside_st 0 r (by decide) hr⟩
    len4 := by dsimp [B1]; rw [play_len]; simp [hlen4]
    b4_1 := by
      dsimp [B1]; rw [play_eq, stone_append_old (by omega)]
      simpa using hside_st 4 1 (by decide) (by omega)
    b4_3 := by
      dsimp [B1]; rw [play_eq, stone_append_old (by omega)]
      simpa using hside_st 4 3 (by decide) (by omega)
    b4_rm1 := by
      dsimp [B1]; rw [play_eq, stone_append_old (by omega)]
      have hs := hside_st 4 (2 * s.d - 1) (by decide) (by omega)
      rw [if_neg (by omega)] at hs; exact hs
    b4_r := by
      dsimp [B1]; rw [play_eq, ← hlen4, stone_append_last]
    col4 := by
      dsimp [B1]; rw [play_eq]
      refine col4OK_black ⟨?_, ?_⟩
      · intro r hr ⟨h1, h2⟩
        have hs1 := hside_st 4 r (by decide) (by omega)
        have hs2 := hside_st 4 (r + 1) (by decide) hr
        rw [hs1] at h1; rw [hs2] at h2
        split_ifs at h1 h2 <;> first | omega | exact absurd h1 (by decide) | exact absurd h2 (by decide)
      · intro _
        have hs := hside_st 4 ((capped m s 4).length - 1) (by decide) (by omega)
        rw [if_neg (by omega)] at hs; exact hs
    len1 := by dsimp [B1]; rw [play_ne _ _ _ _ (by decide)]; omega
    b1_1 := by
      dsimp [B1]; rw [play_ne _ _ _ _ (by decide)]
      simpa using hside_st 1 1 (by decide) (by omega)
    b1_3 := by
      dsimp [B1]; rw [play_ne _ _ _ _ (by decide)]
      simpa using hside_st 1 3 (by decide) (by omega)
    col1 := by
      dsimp [B1]; rw [play_ne _ _ _ _ (by decide)]
      refine ⟨?_, ?_⟩
      · intro r hr h1 h2
        have hs1 := hside_st 1 r (by decide) (by omega)
        have hs2 := hside_st 1 (r + 1) (by decide) hr
        rw [hs1] at h1; rw [hs2] at h2
        split_ifs at h1 h2 <;> first | omega | exact absurd h1 (by decide) | exact absurd h2 (by decide)
      · intro _ _
        have hs := hside_st 1 ((capped m s 1).length - 1) (by decide) (by omega)
        rw [if_neg (by omega)] at hs; exact hs
    len3 := by dsimp [B1]; rw [play_ne _ _ _ _ (by decide)]; omega
    b3_1 := by
      dsimp [B1]; rw [play_ne _ _ _ _ (by decide)]
      simpa using hside_st 3 1 (by decide) (by omega)
    col3 := by
      dsimp [B1]; rw [play_ne _ _ _ _ (by decide)]
      refine ⟨?_, ?_⟩
      · intro r hr h1 h2
        have hs1 := hside_st 3 r (by decide) (by omega)
        have hs2 := hside_st 3 (r + 1) (by decide) hr
        rw [hs1] at h1; rw [hs2] at h2
        split_ifs at h1 h2 <;> first | omega | exact absurd h1 (by decide) | exact absurd h2 (by decide)
      · intro _ _
        have hs := hside_st 3 ((capped m s 3).length - 1) (by decide) (by omega)
        rw [if_neg (by omega)] at hs; exact hs
  }
  have hph1 : Phase m s.d B1 := by
    left
    have l1 : (B1 1).length = 2 * s.b := by dsimp [B1]; rw [play_ne _ _ _ _ (by decide)]; exact hlen1
    have l3 : (B1 3).length = 2 * s.c := by dsimp [B1]; rw [play_ne _ _ _ _ (by decide)]; exact hlen3
    have l4 : (B1 4).length = 2 * s.d + 1 := by dsimp [B1]; rw [play_len]; simp [hlen4]
    exact ⟨by omega, by omega, by omega, by omega, by omega, by omega⟩
  exact inv_safe ⟨hC1, hnw1, hwin1, hph1⟩

#print axioms bltd_safe
end Grand.Obstructions
