import C4W5.Edge.ObstructionCount
import C4W5.Theory.ClaimStretch
import LongThreat
import Mathlib.Tactic.FinCases

/-!
# Analytic Safety of `SmallB2` and `GroupBGt` Obstruction Roots (`ObstructionBGtD`)

Proves analytically for all heights `2 * m` (zero tables, zero `sorry`, zero `native_decide`,
strictly standard axioms `[propext, Classical.choice, Quot.sound]`):
1. `Grand.Obstructions.small_b2_safe` for `m ≥ 3` and `s ∈ {(0,2,1,1), (1,2,1,1)}`.
2. `Grand.Obstructions.bgtd_safe` for `m ≥ 4` and all bounded `GroupBGt` seeds
   `a ≤ 1`, `3 ≤ b < m`, `1 ≤ d < b`, `c = 1 ∨ (c = 2 ∧ a = 1 ∧ 3 ≤ d)`.
-/

namespace Grand.Obstructions
open Connect4 (Player opponent)
open Connect4.NarrowBoards
open C4W5
open C4W5.LongThreat
open Grand.Passive (Seed side)
set_option maxHeartbeats 4000000
set_option linter.deprecated false

private theorem four (i : Fin 4) : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by
  fin_cases i <;> decide

/-! ## 1. Invariant principles and board/stone helpers -/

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

private theorem safe_white_step2 {H : Nat} {R : Board 5}
    (htm : toMove R = .white) (hnw : ¬ HasFour H R .white)
    (hstep : ∀ c, Legal H R c →
      ¬ HasFour H (play R c .white) .white ∧
      (BoardFull H (play R c .white) ∨ ∃ e, Legal H (play R c .white) e ∧
        (HasFour H (play (play R c .white) e .black) .black ∨
         Safe H (play (play R c .white) e .black)))) :
    Safe H R := by
  apply safe_white_step htm hnw
  intro c hc
  obtain ⟨hnw1, hrest⟩ := hstep c hc
  rcases hrest with hfull | ⟨e, he, hout⟩
  · intro k
    cases k with
    | zero => exact hnw1
    | succ k => exact ⟨hnw1, Or.inr (Or.inl hfull)⟩
  · apply safe_black_step (toMove_play_white htm c) he
    have hnw2 : ¬ HasFour H (play (play R c .white) e .black) .white :=
      fun hf => hnw1 (hasFour_play_other (by decide) hf)
    rcases hout with hwin | hsafe
    · exact fun k => safeFor_of_blackFour hnw2 hwin k
    · exact hsafe

private theorem stone_append_old {L : List Player} {p : Player} {r : Nat}
    (hr : r < L.length) : stone (L ++ [p]) r = stone L r := by
  rw [stone_append, if_pos hr]

private theorem stone_append_last (L : List Player) (p : Player) :
    stone (L ++ [p]) L.length = some p := by
  rw [stone_append, if_neg (Nat.lt_irrefl _), if_pos rfl]

private theorem stone_append_last_eq {L : List Player} {p : Player} {r : Nat}
    (hr : r = L.length) : stone (L ++ [p]) r = some p := by
  subst hr; exact stone_append_last L p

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

private theorem stone_append2_last_eq {L : List Player} {p q : Player} {r : Nat}
    (hr : r = L.length + 1) : stone ((L ++ [p]) ++ [q]) r = some q := by
  subst hr; exact stone_append2_last L p q

private theorem stone_play_mono {B : Board 5} {c d : Fin 5} {p q : Player} {r : Nat}
    (hs : stone (B d) r = some q) : stone (play B c p d) r = some q := by
  by_cases h : d = c
  · subst h; rw [play_eq, stone_append_old (stone_bound _ _ _ hs)]; exact hs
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

private theorem cell_black {H : Nat} {B : Board 5} {c : Fin 5} {r : Nat}
    (hr : r < H) (hs : stone (B c) r = some .black) :
    cellAtInt H B (c.val : Int) (r : Int) = some .black := by
  rw [cellAtInt_fin B c (r : Int) (by omega) (by omega)]
  simpa using hs

private theorem cell_black_ne_white {H : Nat} {B : Board 5} {c w : Fin 5} {r : Nat}
    (hr : r < H) (hs : stone (B c) r = some .black) :
    cellAtInt H (play B w .white) (c.val : Int) (r : Int) ≠ some .white := by
  intro hw
  have hb := cell_play_mono (cell_black hr hs) w .white
  rw [hb] at hw; cases hw

private theorem cell_above_ne_white {H : Nat} {B : Board 5} {c w : Fin 5} {r : Nat}
    (hgt : (B c).length < r ∨ (c ≠ w ∧ (B c).length ≤ r)) :
    cellAtInt H (play B w .white) (c.val : Int) (r : Int) ≠ some .white := by
  intro hw
  obtain ⟨c2, hx2, _, _, hst⟩ := cellAtInt_some hw
  have hc2 : c2 = c := Fin.ext (by omega)
  subst hc2
  have hlt := stone_bound _ _ _ hst
  rw [play_len] at hlt
  rcases hgt with h | ⟨hne, hle⟩
  · split_ifs at hlt <;> omega
  · rw [if_neg hne] at hlt; omega

private theorem win_horiz {H : Nat} {B : Board 5} {x : Fin 2} {r : Nat} (hr : r < H)
    (h0 : stone (B ⟨x.val, by omega⟩) r = some .black)
    (h1 : stone (B ⟨x.val + 1, by omega⟩) r = some .black)
    (h2 : stone (B ⟨x.val + 2, by omega⟩) r = some .black)
    (h3 : stone (B ⟨x.val + 3, by omega⟩) r = some .black) :
    HasFour H B .black := by
  refine Or.inr (Or.inl ⟨(x.val : Int), (r : Int), ?_⟩)
  intro i
  rcases four i with rfl | rfl | rfl | rfl
  · convert cell_black hr h0 using 2 <;> simp
  · convert cell_black hr h1 using 2 <;> simp
  · convert cell_black hr h2 using 2 <;> simp
  · convert cell_black hr h3 using 2 <;> simp

private theorem win_diag_up {H : Nat} {B : Board 5} {x : Fin 2} {y : Nat} (hy : y + 3 < H)
    (h0 : stone (B ⟨x.val, by omega⟩) y = some .black)
    (h1 : stone (B ⟨x.val + 1, by omega⟩) (y + 1) = some .black)
    (h2 : stone (B ⟨x.val + 2, by omega⟩) (y + 2) = some .black)
    (h3 : stone (B ⟨x.val + 3, by omega⟩) (y + 3) = some .black) :
    HasFour H B .black := by
  refine Or.inr (Or.inr (Or.inl ⟨(x.val : Int), (y : Int), ?_⟩))
  intro i
  rcases four i with rfl | rfl | rfl | rfl
  · convert cell_black (H := H) (r := y) (by omega) h0 using 2 <;> simp
  · convert cell_black (H := H) (r := y + 1) (by omega) h1 using 2 <;> simp
  · convert cell_black (H := H) (r := y + 2) (by omega) h2 using 2 <;> simp
  · convert cell_black (H := H) (r := y + 3) (by omega) h3 using 2 <;> simp

private theorem win_diag_dn {H : Nat} {B : Board 5} {x : Fin 2} {y : Nat}
    (hy3 : 3 ≤ y) (hyH : y < H)
    (h0 : stone (B ⟨x.val, by omega⟩) y = some .black)
    (h1 : stone (B ⟨x.val + 1, by omega⟩) (y - 1) = some .black)
    (h2 : stone (B ⟨x.val + 2, by omega⟩) (y - 2) = some .black)
    (h3 : stone (B ⟨x.val + 3, by omega⟩) (y - 3) = some .black) :
    HasFour H B .black := by
  refine Or.inr (Or.inr (Or.inr ⟨(x.val : Int), (y : Int), ?_⟩))
  intro i
  rcases four i with rfl | rfl | rfl | rfl
  · convert cell_black (H := H) (r := y) (by omega) h0 using 2 <;> simp
  · convert cell_black (H := H) (r := y - 1) (by omega) h1 using 2 <;> (simp; try omega)
  · convert cell_black (H := H) (r := y - 2) (by omega) h2 using 2 <;> (simp; try omega)
  · convert cell_black (H := H) (r := y - 3) (by omega) h3 using 2 <;> (simp; try omega)

private theorem win_vert {H : Nat} {B : Board 5} {c : Fin 5} {y : Nat} (hy : y + 3 < H)
    (h0 : stone (B c) y = some .black)
    (h1 : stone (B c) (y + 1) = some .black)
    (h2 : stone (B c) (y + 2) = some .black)
    (h3 : stone (B c) (y + 3) = some .black) :
    HasFour H B .black := by
  refine Or.inl ⟨(c.val : Int), (y : Int), ?_⟩
  intro i
  rcases four i with rfl | rfl | rfl | rfl
  · convert cell_black (H := H) (r := y) (by omega) h0 using 2 <;> omega
  · convert cell_black (H := H) (r := y + 1) (by omega) h1 using 2 <;> omega
  · convert cell_black (H := H) (r := y + 2) (by omega) h2 using 2 <;> omega
  · convert cell_black (H := H) (r := y + 3) (by omega) h3 using 2 <;> omega

/-! ## 2. Supported-White Engine (`no_white_G`, `SuppCol`, `Base`, `ordinary_safe`) -/

private def LineDeadG (H : Nat) (R : Board 5) (G : Int → Int → Prop) (x y dy : Int) : Prop :=
  ∃ j : Fin 4,
    cellAtInt H R (x + (j : Int) * 1) (y + (j : Int) * dy) = some .black ∨
    G (x + (j : Int) * 1) (y + (j : Int) * dy) ∨
    ¬ (0 ≤ x + (j : Int) * 1 ∧ x + (j : Int) * 1 < 5 ∧
       0 ≤ y + (j : Int) * dy ∧ y + (j : Int) * dy < (H : Int))

private def DeadG (H : Nat) (R : Board 5) (G : Int → Int → Prop) (c : Fin 5) (r : Nat) : Prop :=
  ∀ dy ∈ ([0, 1, -1] : List Int), ∀ i : Fin 4,
    LineDeadG H R G ((c.val : Int) - (i : Int) * 1) ((r : Int) - (i : Int) * dy) dy

private theorem no_white_G {H : Nat} {R : Board 5} {c : Fin 5} (hl : Legal H R c)
    (hnw : ¬ HasFour H R .white) (hnb : ¬ HasFour H R .black) (hntr : ¬ TopThree R c)
    {G : Int → Int → Prop}
    (dead : ∀ d r, Exceptional R d r ∨ PotExc H R d r → DeadG H R G d r)
    (guard : ∀ x y, G x y → cellAtInt H (play R c .white) x y ≠ some .white) :
    ¬ HasFour H (play R c .white) .white := by
  intro hf
  obtain ⟨d, hd, x, y, hdir⟩ := exists_dir hf
  have hnb1 : ¬ HasFour H (play R c .white) .black :=
    fun h => hnb (hasFour_play_other (by decide) h)
  by_cases hd0 : d = 0
  · subst hd0
    have hdir' : ∀ i : Fin 4, cellAtInt H (play R c .white) x (y + (i.val : Int)) = some .white := by
      intro i; have := hdir i; simpa [dxI, dyI] using this
    have hy00 : 0 ≤ y := by
      obtain ⟨_, -, h, -, -⟩ := cellAtInt_some (hdir' 0); simpa using h
    by_cases hnew : x = (c.val : Int) ∧ y + 3 = ((R c).length : Int)
    · obtain ⟨hx, hy⟩ := hnew
      apply hntr
      have get : ∀ i : Fin 4, i.val < 3 → stone (R c) (y.toNat + i.val) = some .white := by
        intro i hi
        have h1 := hdir' i
        obtain ⟨c2, hx2, hy0, _, hst⟩ := cellAtInt_some h1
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
      have e1 : (R c).length - 1 = y.toNat + 2 := by omega
      have e2 : (R c).length - 2 = y.toNat + 1 := by omega
      have e3 : (R c).length - 3 = y.toNat := by omega
      exact ⟨by omega, by rw [e1]; exact g2, by rw [e2]; exact g1, by rw [e3]; exact g0⟩
    · apply hnw
      apply hasFour_of_dir 0 (by omega) (x := x) (y := y)
      intro i
      have hgoal : cellAtInt H R x (y + (i.val : Int)) = some .white := by
        apply cell_play_old (hdir' i)
        rintro ⟨hx, hy⟩
        have hi := i.isLt
        have h3 := hdir' 3
        obtain ⟨c2, hx2, hy0, _, hst⟩ := cellAtInt_some h3
        have : c2 = c := Fin.ext (by omega)
        subst this
        have hb := stone_bound _ _ _ hst
        rw [play_eq] at hb
        simp only [List.length_append, List.length_cons, List.length_nil] at hb
        have : ((3 : Fin 4).val : Int) = 3 := rfl
        apply hnew
        refine ⟨hx, ?_⟩
        omega
      simpa [dxI, dyI] using hgoal
  · have hdx : dxI d = 1 := by simp [dxI, hd0]
    have hdy : dyI d = 0 ∨ dyI d = 1 ∨ dyI d = -1 := by
      have hd' : d = 1 ∨ d = 2 ∨ d = 3 := by omega
      rcases hd' with rfl | rfl | rfl <;> simp [dyI]
    have hdirs : (dxI d = 0 ∧ dyI d = 1) ∨ (dxI d = 1 ∧ dyI d = 0) ∨
        (dxI d = 1 ∧ dyI d = 1) ∨ (dxI d = 1 ∧ dyI d = -1) := by
      rcases hdy with h | h | h
      · exact Or.inr (Or.inl ⟨hdx, h⟩)
      · exact Or.inr (Or.inr (Or.inl ⟨hdx, h⟩))
      · exact Or.inr (Or.inr (Or.inr ⟨hdx, h⟩))
    obtain ⟨i, c', hx, hexc⟩ := exists_exceptional_in_line hdirs hnb1 hdir
    obtain ⟨_, -, hy0, -, -⟩ := cellAtInt_some (hdir i)
    have hcell : Exceptional R c' (y + (i : Int) * dyI d).toNat ∨
        PotExc H R c' (y + (i : Int) * dyI d).toNat := by
      rcases exceptional_play hexc with h | ⟨rfl, hr, -, htop⟩
      · exact Or.inl h
      · exact Or.inr ⟨hr, hl, htop⟩
    have hdead := dead c' _ hcell (dyI d) (by
      rcases hdy with h | h | h <;> rw [h] <;> simp) i
    have ex : (c'.val : Int) - (i : Int) * 1 = x := by rw [hdx] at hx; omega
    have ey : (((y + (i : Int) * dyI d).toNat : Nat) : Int) - (i : Int) * dyI d = y := by
      rw [Int.toNat_of_nonneg hy0]; exact Int.add_sub_cancel _ _
    obtain ⟨j, hj⟩ := hdead
    have ex' : (↑c'.val : Int) - (i : Int) * 1 + (j : Int) * 1 = x + (j : Int) * 1 :=
      congrArg (· + (j : Int) * 1) ex
    have ey' : (↑((y + (i : Int) * dyI d).toNat) : Int) - (i : Int) * dyI d + (j : Int) * dyI d =
        y + (j : Int) * dyI d := congrArg (· + (j : Int) * dyI d) ey
    rw [ex', ey'] at hj
    rw [hdx] at hdir
    rcases hj with hb | hg | ho
    · have hw := hdir j
      rw [cell_play_mono hb c .white] at hw
      cases hw
    · exact guard _ _ hg (hdir j)
    · obtain ⟨c2, hx2, hy0', hyH', -⟩ := cellAtInt_some (hdir j)
      have := c2.isLt
      exact ho ⟨by omega, by omega, hy0', hyH'⟩

/-- Column `0` stays even and strictly `(W, B)^*`. -/
private def Col0OK (L : List Player) : Prop :=
  L.length % 2 = 0 ∧
  ∀ r, r < L.length → stone L r = some (if r % 2 = 0 then .white else .black)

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
      subst heq2; rw [stone_append2_last, if_neg (by omega)]

private theorem col0OK_black {L : List Player} (h0 : Col0OK L) {r : Nat}
    (hr : r < L.length) (hodd : r % 2 = 1) : stone L r = some .black := by
  have hs := h0.2 r hr
  rw [if_neg (by omega)] at hs
  exact hs

private theorem col0_odd_ne_white {H : Nat} {B : Board 5} (h0 : Col0OK (B 0))
    {w : Fin 5} {r : Nat} (hr : r < H) (hodd : r % 2 = 1) :
    cellAtInt H (play B w .white) 0 (r : Int) ≠ some .white := by
  by_cases hlt : r < (B 0).length
  · have hs := h0.2 r hlt
    rw [if_neg (by omega)] at hs
    exact cell_black_ne_white (c := 0) hr hs
  · have hev := h0.1
    exact cell_above_ne_white (c := 0) (Or.inl (by omega))

/-- Column-level support discipline with allowed exception set `Allow`. -/
private def SuppCol (H : Nat) (Allow : Fin 5 → Nat → Prop) (B : Board 5) (c : Fin 5) : Prop :=
  (∀ r, r + 1 < (B c).length → stone (B c) r = some .white → stone (B c) (r + 1) = some .white →
    Allow c (r + 1)) ∧
  ((B c).length < H → (B c).length ≠ 0 → stone (B c) ((B c).length - 1) = some .white →
    Allow c (B c).length) ∧
  ((B c).length < H → ¬ TopThree B c)

private def Supp (H : Nat) (Allow : Fin 5 → Nat → Prop) (B : Board 5) : Prop :=
  ∀ c : Fin 5, c ≠ 2 → SuppCol H Allow B c

private theorem suppCol_mono {H : Nat} {A1 A2 : Fin 5 → Nat → Prop} {B : Board 5} {c : Fin 5}
    (hsub : ∀ r, A1 c r → A2 c r) (h : SuppCol H A1 B c) : SuppCol H A2 B c :=
  ⟨fun r hr h1 h2 => hsub _ (h.1 r hr h1 h2),
   fun hlt hne htop => hsub _ (h.2.1 hlt hne htop),
   h.2.2⟩

private theorem supp_mono {H : Nat} {A1 A2 : Fin 5 → Nat → Prop} {B : Board 5}
    (hsub : ∀ c r, c ≠ 2 → A1 c r → A2 c r) (h : Supp H A1 B) : Supp H A2 B :=
  fun c hc => suppCol_mono (hsub c · hc) (h c hc)

private theorem suppCol_eq {H : Nat} {A : Fin 5 → Nat → Prop} {B1 B2 : Board 5} {c : Fin 5}
    (heq : B2 c = B1 c) (h : SuppCol H A B1 c) : SuppCol H A B2 c := by
  rcases h with ⟨h1, h2, h3⟩
  refine ⟨?_, ?_, ?_⟩
  · simpa [heq] using h1
  · simpa [heq] using h2
  · intro hlt ht
    apply h3 (by rw [← heq]; exact hlt)
    simpa [TopThree, heq] using ht

private theorem suppCol_cover {H : Nat} {A : Fin 5 → Nat → Prop} {B : Board 5} {c : Fin 5}
    (h : SuppCol H A B c) (hlt : (B c).length < H) :
    SuppCol H A (play (play B c .white) c .black) c := by
  have heq : play (play B c .white) c .black c = ((B c) ++ [.white]) ++ [.black] := by
    rw [play_eq, play_eq]
  refine ⟨?_, ?_, ?_⟩
  · intro r hr h1 h2
    rw [heq] at hr h1 h2
    simp only [List.length_append, List.length_singleton] at hr
    by_cases hlt' : r + 1 < (B c).length
    · rw [stone_append2_old (by omega)] at h1
      rw [stone_append2_old hlt'] at h2
      exact h.1 r hlt' h1 h2
    · by_cases heq' : r + 1 = (B c).length
      · have hr' : r = (B c).length - 1 := by omega
        rw [hr', stone_append2_old (by omega)] at h1
        have := h.2.1 hlt (by omega) h1
        rwa [← heq'] at this
      · have hr' : r + 1 = (B c).length + 1 := by omega
        rw [hr', stone_append2_last] at h2
        cases h2
  · intro _ _ htop
    rw [heq] at htop
    have e : (((B c) ++ [Player.white]) ++ [Player.black]).length - 1 = (B c).length + 1 := by simp
    rw [e, stone_append2_last] at htop
    cases htop
  · intro _ ⟨_, ht1, _, _⟩
    rw [heq] at ht1
    have e : (((B c) ++ [Player.white]) ++ [Player.black]).length - 1 = (B c).length + 1 := by simp
    rw [e, stone_append2_last] at ht1
    cases ht1

private theorem suppCol_black {H : Nat} {A : Fin 5 → Nat → Prop} {B : Board 5} {c : Fin 5}
    (h : SuppCol H A B c) : SuppCol H A (play B c .black) c := by
  have heq : play B c .black c = (B c) ++ [.black] := play_eq B c .black
  refine ⟨?_, ?_, ?_⟩
  · intro r hr h1 h2
    rw [heq] at hr h1 h2
    simp only [List.length_append, List.length_singleton] at hr
    by_cases hlt' : r + 1 < (B c).length
    · rw [stone_append_old (by omega)] at h1
      rw [stone_append_old hlt'] at h2
      exact h.1 r hlt' h1 h2
    · have hr' : r + 1 = (B c).length := by omega
      rw [hr', stone_append_last] at h2
      cases h2
  · intro _ _ htop
    rw [heq] at htop
    have e : ((B c) ++ [Player.black]).length - 1 = (B c).length := by simp
    rw [e, stone_append_last] at htop
    cases htop
  · intro _ ⟨_, ht1, _, _⟩
    rw [heq] at ht1
    have e : ((B c) ++ [Player.black]).length - 1 = (B c).length := by simp
    rw [e, stone_append_last] at ht1
    cases ht1

private theorem suppCol_white {H : Nat} {A : Fin 5 → Nat → Prop} {B : Board 5} {c : Fin 5}
    (h : SuppCol H A B c) (hlt : (B c).length < H)
    (hallow : (B c).length + 1 < H → A c ((B c).length + 1))
    (hnt3 : (B c).length + 1 < H →
      (B c).length < 2 ∨ stone (B c) ((B c).length - 1) ≠ some .white ∨
      stone (B c) ((B c).length - 2) ≠ some .white) :
    SuppCol H A (play B c .white) c := by
  have heq : play B c .white c = (B c) ++ [.white] := play_eq B c .white
  refine ⟨?_, ?_, ?_⟩
  · intro r hr h1 h2
    rw [heq] at hr h1 h2
    simp only [List.length_append, List.length_singleton] at hr
    by_cases hlt' : r + 1 < (B c).length
    · rw [stone_append_old (by omega)] at h1
      rw [stone_append_old hlt'] at h2
      exact h.1 r hlt' h1 h2
    · have hr' : r + 1 = (B c).length := by omega
      have hr0 : r = (B c).length - 1 := by omega
      rw [hr0, stone_append_old (by omega)] at h1
      have := h.2.1 hlt (by omega) h1
      rwa [← hr'] at this
  · intro hlt' _ _
    rw [heq] at hlt' ⊢
    simp only [List.length_append, List.length_singleton] at hlt' ⊢
    exact hallow hlt'
  · intro hlt' ⟨hl3, _, ht2, ht3⟩
    rw [heq] at hlt' hl3 ht2 ht3
    simp only [List.length_append, List.length_singleton] at hlt' hl3
    have e2 : ((B c) ++ [Player.white]).length - 2 = (B c).length - 1 := by simp
    have e3 : ((B c) ++ [Player.white]).length - 3 = (B c).length - 2 := by simp
    rw [e2, stone_append_old (by omega)] at ht2
    rw [e3, stone_append_old (by omega)] at ht3
    rcases hnt3 hlt' with h2 | hne1 | hne2
    · omega
    · exact hne1 ht2
    · exact hne2 ht3

private theorem suppCol_of_col0OK {H : Nat} {A : Fin 5 → Nat → Prop} {B : Board 5}
    (h0 : Col0OK (B 0)) : SuppCol H A B 0 := by
  refine ⟨?_, ?_, ?_⟩
  · intro r hr h1 h2
    have s1 := h0.2 r (by omega)
    have s2 := h0.2 (r + 1) hr
    rw [s1] at h1; rw [s2] at h2
    split_ifs at h1 h2 <;> first | omega | exact absurd h1 (by decide) | exact absurd h2 (by decide)
  · intro _ hne htop
    have s := h0.2 ((B 0).length - 1) (by omega)
    have hev := h0.1
    rw [s, if_neg (by omega)] at htop
    cases htop
  · intro _ ⟨hl3, ht1, ht2, _⟩
    have s1 := h0.2 ((B 0).length - 1) (by omega)
    have s2 := h0.2 ((B 0).length - 2) (by omega)
    rw [s1] at ht1; rw [s2] at ht2
    split_ifs at ht1 ht2 <;> first | omega | exact absurd ht1 (by decide) | exact absurd ht2 (by decide)

private theorem supp_cover {H : Nat} {A : Fin 5 → Nat → Prop} {B : Board 5}
    (hS : Supp H A B) {w : Fin 5} (hw2 : w ≠ 2) (hlt : (B w).length < H) :
    Supp H A (play (play B w .white) w .black) := by
  intro c hc2
  by_cases hcw : c = w
  · subst hcw; exact suppCol_cover (hS c hc2) hlt
  · exact suppCol_eq (by rw [play_ne _ _ _ _ hcw, play_ne _ _ _ _ hcw]) (hS c hc2)

private theorem supp_step_diff {H : Nat} {A : Fin 5 → Nat → Prop} {B : Board 5}
    (hS : Supp H A B) {w e : Fin 5} (hwe : w ≠ e) (hw2 : w ≠ 2) (he2 : e ≠ 2)
    (hltw : (B w).length < H)
    (hallow : (B w).length + 1 < H → A w ((B w).length + 1))
    (hnt3 : (B w).length + 1 < H →
      (B w).length < 2 ∨ stone (B w) ((B w).length - 1) ≠ some .white ∨
      stone (B w) ((B w).length - 2) ≠ some .white) :
    Supp H A (play (play B w .white) e .black) := by
  intro c hc2
  by_cases hce : c = e
  · subst hce
    have h1 : SuppCol H A (play B w .white) c :=
      suppCol_eq (play_ne B w c .white hwe.symm) (hS c hc2)
    exact suppCol_black h1
  · by_cases hcw : c = w
    · subst hcw
      have h1 : SuppCol H A (play B c .white) c := suppCol_white (hS c hc2) hltw hallow hnt3
      exact suppCol_eq (play_ne (play B c .white) e c .black hwe) h1
    · exact suppCol_eq (by rw [play_ne _ _ _ _ hce, play_ne _ _ _ _ hcw]) (hS c hc2)

private theorem suppCol_black_clear {H : Nat} {A A' : Fin 5 → Nat → Prop} {B : Board 5} {c : Fin 5}
    (h : SuppCol H A B c)
    (hkeep : ∀ r, r < (B c).length → A c r → A' c r) :
    SuppCol H A' (play B c .black) c := by
  have heq : play B c .black c = (B c) ++ [.black] := play_eq B c .black
  refine ⟨?_, ?_, ?_⟩
  · intro r hr h1 h2
    rw [heq] at hr h1 h2
    simp only [List.length_append, List.length_singleton] at hr
    by_cases hlt' : r + 1 < (B c).length
    · rw [stone_append_old (by omega)] at h1
      rw [stone_append_old hlt'] at h2
      exact hkeep (r + 1) hlt' (h.1 r hlt' h1 h2)
    · have hr' : r + 1 = (B c).length := by omega
      rw [hr', stone_append_last] at h2
      cases h2
  · intro _ _ htop
    rw [heq] at htop
    have e : ((B c) ++ [Player.black]).length - 1 = (B c).length := by simp
    rw [e, stone_append_last] at htop
    cases htop
  · intro _ ⟨_, ht1, _, _⟩
    rw [heq] at ht1
    have e : ((B c) ++ [Player.black]).length - 1 = (B c).length := by simp
    rw [e, stone_append_last] at ht1
    cases ht1

private theorem supp_step_diff_clear {H : Nat} {A A' : Fin 5 → Nat → Prop} {B : Board 5}
    (hS : Supp H A B) {w e : Fin 5} (hwe : w ≠ e) (hw2 : w ≠ 2) (he2 : e ≠ 2)
    (hltw : (B w).length < H)
    (hother : ∀ c r, c ≠ 2 → c ≠ e → A c r → A' c r)
    (hkeep : ∀ r, r < (B e).length → A e r → A' e r)
    (hallow : (B w).length + 1 < H → A' w ((B w).length + 1))
    (hnt3 : (B w).length + 1 < H →
      (B w).length < 2 ∨ stone (B w) ((B w).length - 1) ≠ some .white ∨
      stone (B w) ((B w).length - 2) ≠ some .white) :
    Supp H A' (play (play B w .white) e .black) := by
  intro c hc2
  by_cases hce : c = e
  · subst hce
    have h1 : SuppCol H A (play B w .white) c :=
      suppCol_eq (play_ne B w c .white hwe.symm) (hS c hc2)
    refine suppCol_black_clear h1 ?_
    intro r hr ha
    rw [play_ne B w c .white hwe.symm] at hr
    exact hkeep r hr ha
  · by_cases hcw : c = w
    · subst hcw
      have h1 : SuppCol H A' (play B c .white) c :=
        suppCol_white (suppCol_mono (fun r ha => hother c r hc2 hce ha) (hS c hc2)) hltw hallow hnt3
      exact suppCol_eq (play_ne (play B c .white) e c .black hwe) h1
    · exact suppCol_eq (by rw [play_ne _ _ _ _ hce, play_ne _ _ _ _ hcw])
        (suppCol_mono (fun r ha => hother c r hc2 hce ha) (hS c hc2))

private theorem suppCol_top_ne_white {H : Nat} {A : Fin 5 → Nat → Prop} {B : Board 5} {c : Fin 5}
    (hS : SuppCol H A B c) (hlt : (B c).length < H) (hna : ¬ A c (B c).length) :
    (B c).length < 2 ∨ stone (B c) ((B c).length - 1) ≠ some .white ∨
    stone (B c) ((B c).length - 2) ≠ some .white := by
  by_cases hz : (B c).length = 0
  · exact Or.inl (by omega)
  · right; left; intro hw; exact hna (hS.2.1 hlt hz hw)

private theorem suppCol_top_black {H : Nat} {A : Fin 5 → Nat → Prop} {B : Board 5} {c : Fin 5}
    (hS : SuppCol H A B c) (hlt : (B c).length < H) (hne : (B c).length ≠ 0)
    (hna : ¬ A c (B c).length) :
    stone (B c) ((B c).length - 1) = some .black := by
  obtain ⟨p, hp⟩ := stone_some_of_lt (B c) ((B c).length - 1) (by omega)
  cases p
  · exact hp
  · exact absurd (hS.2.1 hlt hne hp) hna

/-- Common monotone base facts holding across all `SmallB2` and `GroupBGt` positions. -/
private structure Base (m : Nat) (B : Board 5) : Prop where
  hm : 3 ≤ m
  valid : Valid (2 * m) B
  tm : toMove B = .white
  nw : ¬ HasFour (2 * m) B .white
  nb : ¬ HasFour (2 * m) B .black
  len2 : (B 2).length = 2 * m
  col2 : ∀ r, r < 2 * m → stone (B 2) r = some (if r % 2 = 0 then .black else .white)
  b1_1 : stone (B 1) 1 = some .black
  b1_3 : stone (B 1) 3 = some .black
  b3_1 : stone (B 3) 1 = some .black
  b4_1 : stone (B 4) 1 = some .black
  len1 : 4 ≤ (B 1).length
  len3 : 2 ≤ (B 3).length
  len4 : 2 ≤ (B 4).length

private theorem base_col2_black {m : Nat} {B : Board 5} (hB : Base m B)
    {r : Nat} (hr : r < 2 * m) (hev : r % 2 = 0) :
    cellAtInt (2 * m) B 2 (r : Int) = some .black := by
  have hs := hB.col2 r hr
  rw [if_pos hev] at hs
  exact cell_black (c := 2) hr hs

private theorem base_step2 {m : Nat} {B : Board 5} (hB : Base m B)
    {w e : Fin 5} (hw : Legal (2 * m) B w) (he : Legal (2 * m) (play B w .white) e)
    (hnw1 : ¬ HasFour (2 * m) (play B w .white) .white)
    (hnb2 : ¬ HasFour (2 * m) (play (play B w .white) e .black) .black) :
    Base m (play (play B w .white) e .black) := by
  have hw2 : w ≠ 2 := by rintro rfl; change (B 2).length < 2 * m at hw; have := hB.len2; omega
  have he2 : e ≠ 2 := by
    rintro rfl; change (play B w .white 2).length < 2 * m at he
    rw [play_ne _ _ _ _ hw2.symm] at he; have := hB.len2; omega
  have hcol2eq : play (play B w .white) e .black 2 = B 2 := by
    rw [play_ne _ _ _ _ he2.symm, play_ne _ _ _ _ hw2.symm]
  exact {
    hm := hB.hm
    valid := play_valid (play_valid hB.valid hw) he
    tm := toMove_play_black (toMove_play_white hB.tm w) e
    nw := fun hf => hnw1 (hasFour_play_other (by decide) hf)
    nb := hnb2
    len2 := by rw [hcol2eq]; exact hB.len2
    col2 := by rw [hcol2eq]; exact hB.col2
    b1_1 := stone_play2_mono hB.b1_1
    b1_3 := stone_play2_mono hB.b1_3
    b3_1 := stone_play2_mono hB.b3_1
    b4_1 := stone_play2_mono hB.b4_1
    len1 := le_trans hB.len1 (len_play2_ge B w e 1)
    len3 := le_trans hB.len3 (len_play2_ge B w e 3)
    len4 := le_trans hB.len4 (len_play2_ge B w e 4)
  }

private theorem base_exc_cases {m : Nat} {A : Fin 5 → Nat → Prop} {B : Board 5}
    (hB : Base m B) (hS : Supp (2 * m) A B)
    {c : Fin 5} {r : Nat} (hcell : Exceptional B c r ∨ PotExc (2 * m) B c r) :
    (c ≠ 2 ∧ r = 0) ∨ (c ≠ 2 ∧ A c r) := by
  by_cases hc2 : c = 2
  · subst hc2; exfalso
    rcases hcell with ⟨h1, rfl | h2⟩ | ⟨_, hlt, _⟩
    · have hs := hB.col2 0 (by have := hB.hm; omega)
      rw [hs] at h1; cases h1
    · have hr := stone_bound _ _ _ h1
      rw [hB.len2] at hr
      by_cases hz : r = 0
      · subst hz; have hs := hB.col2 0 (by have := hB.hm; omega); rw [hs] at h1; cases h1
      · have hs1 := hB.col2 r hr
        have hs2 := hB.col2 (r - 1) (by omega)
        rw [hs1] at h1; rw [hs2] at h2
        split_ifs at h1 h2 <;> first | omega | exact absurd h1 (by decide) | exact absurd h2 (by decide)
    · have := hB.len2; omega
  · have hSc := hS c hc2
    rcases hcell with ⟨h1, rfl | h2⟩ | ⟨rfl, hlt, hz | htop⟩
    · exact Or.inl ⟨hc2, rfl⟩
    · by_cases hz : r = 0
      · exact Or.inl ⟨hc2, hz⟩
      · have hr := stone_bound _ _ _ h1
        have e : r - 1 + 1 = r := by omega
        have ha := hSc.1 (r - 1) (by omega) h2 (by rw [e]; exact h1)
        exact Or.inr ⟨hc2, by rwa [e] at ha⟩
    · exact Or.inl ⟨hc2, hz⟩
    · by_cases hz : (B c).length = 0
      · exact Or.inl ⟨hc2, hz⟩
      · exact Or.inr ⟨hc2, hSc.2.1 hlt hz htop⟩

/-! ### Reusable `DeadG` geometric lemmas -/

private theorem deadG_row0_core {m : Nat} {B : Board 5} (hB : Base m B) {G : Int → Int → Prop}
    (hDL : G 0 3)
    (hDR : G 4 3 ∨ cellAtInt (2 * m) B 3 2 = some .black ∨ G 3 2)
    {c : Fin 5} (hc2 : c ≠ 2) : DeadG (2 * m) B G c 0 := by
  have hm := hB.hm
  have hc2_0 : cellAtInt (2 * m) B 2 0 = some .black := base_col2_black hB (r := 0) (by omega) (by decide)
  have hc2_2 : cellAtInt (2 * m) B 2 2 = some .black := base_col2_black hB (r := 2) (by omega) (by decide)
  have hc1_1 : cellAtInt (2 * m) B 1 1 = some .black := cell_black (c := 1) (r := 1) (by omega) hB.b1_1
  intro dy hdy i
  have hdy' : dy = 0 ∨ dy = 1 ∨ dy = -1 := by simpa using hdy
  rcases Grand.Cross.five c with rfl | rfl | rfl | rfl | rfl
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
      · rcases hDR with h4 | h3 | h3g
        · exact ⟨3, Or.inr (Or.inl (by convert h4 using 1 <;> omega))⟩
        · exact ⟨2, Or.inl (by convert h3 using 2 <;> omega)⟩
        · exact ⟨2, Or.inr (Or.inl (by convert h3g using 1 <;> omega))⟩
      · exact ⟨1, Or.inr (Or.inr (by omega))⟩
    · rcases hdy' with rfl | rfl | rfl
      · exact ⟨2, Or.inl (by simpa using hc2_0)⟩
      · exact ⟨0, Or.inr (Or.inr (by omega))⟩
      · exact ⟨3, Or.inr (Or.inr (by omega))⟩
    · exact ⟨0, Or.inr (Or.inr (by omega))⟩
    · exact ⟨0, Or.inr (Or.inr (by omega))⟩
  · exact absurd rfl hc2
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
      · exact ⟨0, Or.inr (Or.inl (by convert hDL using 1 <;> omega))⟩
  · -- (4, 0)
    rcases four i with rfl | rfl | rfl | rfl
    · exact ⟨3, Or.inr (Or.inr (by omega))⟩
    · exact ⟨3, Or.inr (Or.inr (by omega))⟩
    · exact ⟨3, Or.inr (Or.inr (by omega))⟩
    · rcases hdy' with rfl | rfl | rfl
      · exact ⟨1, Or.inl (by simpa using hc2_0)⟩
      · exact ⟨0, Or.inr (Or.inr (by omega))⟩
      · exact ⟨1, Or.inl (by simpa using hc2_2)⟩

private theorem deadG_row0 {m : Nat} {B : Board 5} (hB : Base m B) {G : Int → Int → Prop}
    (hDL : G 0 3)
    (hDR : G 4 3 ∨ cellAtInt (2 * m) B 3 2 = some .black)
    {c : Fin 5} (hc2 : c ≠ 2) : DeadG (2 * m) B G c 0 :=
  deadG_row0_core hB hDL (hDR.imp id Or.inl) hc2

/-- Any odd cell `(1, r)` whose horizontal is blocked at col 3 has all non-vertical lines dead. -/
private theorem deadG_col1_odd {m : Nat} {B : Board 5} (hB : Base m B) {G : Int → Int → Prop}
    {r : Nat} (hr : r < 2 * m) (hodd : r % 2 = 1)
    (hhoriz : cellAtInt (2 * m) B 3 (r : Int) = some .black ∨ G 3 (r : Int)) :
    DeadG (2 * m) B G 1 r := by
  have hm := hB.hm
  have hc2m : cellAtInt (2 * m) B 2 ((r - 1 : Nat) : Int) = some .black :=
    base_col2_black hB (by omega) (by omega)
  intro dy hdy i
  have hdy' : dy = 0 ∨ dy = 1 ∨ dy = -1 := by simpa using hdy
  rcases four i with rfl | rfl | rfl | rfl
  · rcases hdy' with rfl | rfl | rfl
    · rcases hhoriz with hb | hg
      · exact ⟨2, Or.inl (by convert hb using 2 <;> omega)⟩
      · exact ⟨2, Or.inr (Or.inl (by convert hg using 1 <;> omega))⟩
    · by_cases hup : r + 1 < 2 * m
      · exact ⟨1, Or.inl (by convert base_col2_black hB hup (by omega) using 2 <;> omega)⟩
      · exact ⟨1, Or.inr (Or.inr (by omega))⟩
    · exact ⟨1, Or.inl (by convert hc2m using 2 <;> omega)⟩
  · rcases hdy' with rfl | rfl | rfl
    · rcases hhoriz with hb | hg
      · exact ⟨3, Or.inl (by convert hb using 2 <;> omega)⟩
      · exact ⟨3, Or.inr (Or.inl (by convert hg using 1 <;> omega))⟩
    · by_cases hup : r + 1 < 2 * m
      · exact ⟨2, Or.inl (by convert base_col2_black hB hup (by omega) using 2 <;> omega)⟩
      · exact ⟨2, Or.inr (Or.inr (by omega))⟩
    · exact ⟨2, Or.inl (by convert hc2m using 2 <;> omega)⟩
  · exact ⟨0, Or.inr (Or.inr (by omega))⟩
  · exact ⟨0, Or.inr (Or.inr (by omega))⟩

/-- Any odd cell `(3, r)` whose horizontal is blocked at col 1 has all non-vertical lines dead. -/
private theorem deadG_col3_odd {m : Nat} {B : Board 5} (hB : Base m B) {G : Int → Int → Prop}
    {r : Nat} (hr : r < 2 * m) (hodd : r % 2 = 1)
    (hhoriz : cellAtInt (2 * m) B 1 (r : Int) = some .black ∨ G 1 (r : Int)) :
    DeadG (2 * m) B G 3 r := by
  have hm := hB.hm
  have hc2m : cellAtInt (2 * m) B 2 ((r - 1 : Nat) : Int) = some .black :=
    base_col2_black hB (by omega) (by omega)
  intro dy hdy i
  have hdy' : dy = 0 ∨ dy = 1 ∨ dy = -1 := by simpa using hdy
  rcases four i with rfl | rfl | rfl | rfl
  · exact ⟨3, Or.inr (Or.inr (by omega))⟩
  · exact ⟨3, Or.inr (Or.inr (by omega))⟩
  · rcases hdy' with rfl | rfl | rfl
    · rcases hhoriz with hb | hg
      · exact ⟨0, Or.inl (by convert hb using 2 <;> omega)⟩
      · exact ⟨0, Or.inr (Or.inl (by convert hg using 1 <;> omega))⟩
    · exact ⟨1, Or.inl (by convert hc2m using 2 <;> omega)⟩
    · by_cases hup : r + 1 < 2 * m
      · exact ⟨1, Or.inl (by convert base_col2_black hB hup (by omega) using 2 <;> omega)⟩
      · exact ⟨1, Or.inr (Or.inr (by omega))⟩
  · rcases hdy' with rfl | rfl | rfl
    · rcases hhoriz with hb | hg
      · exact ⟨1, Or.inl (by convert hb using 2 <;> omega)⟩
      · exact ⟨1, Or.inr (Or.inl (by convert hg using 1 <;> omega))⟩
    · exact ⟨2, Or.inl (by convert hc2m using 2 <;> omega)⟩
    · by_cases hup : r + 1 < 2 * m
      · exact ⟨2, Or.inl (by convert base_col2_black hB hup (by omega) using 2 <;> omega)⟩
      · exact ⟨2, Or.inr (Or.inr (by omega))⟩

/-- Any even cell in outer column `0` or `4` has all non-vertical lines dead via column 2. -/
private theorem deadG_outer_even {m : Nat} {B : Board 5} (hB : Base m B) {G : Int → Int → Prop}
    {c : Fin 5} (hc : c = 0 ∨ c = 4) {r : Nat} (hr : r < 2 * m) (hev : r % 2 = 0) :
    DeadG (2 * m) B G c r := by
  have hc2r : cellAtInt (2 * m) B 2 (r : Int) = some .black := base_col2_black hB hr hev
  intro dy hdy i
  have hdy' : dy = 0 ∨ dy = 1 ∨ dy = -1 := by simpa using hdy
  rcases hc with rfl | rfl
  · rcases four i with rfl | rfl | rfl | rfl
    · rcases hdy' with rfl | rfl | rfl
      · exact ⟨2, Or.inl (by convert hc2r using 2 <;> omega)⟩
      · by_cases hup : r + 2 < 2 * m
        · exact ⟨2, Or.inl (by convert base_col2_black hB hup (by omega) using 2 <;> omega)⟩
        · exact ⟨2, Or.inr (Or.inr (by omega))⟩
      · by_cases hdn : 2 ≤ r
        · exact ⟨2, Or.inl (by convert base_col2_black hB (r := r - 2) (by omega) (by omega) using 2 <;> omega)⟩
        · exact ⟨2, Or.inr (Or.inr (by omega))⟩
    · exact ⟨0, Or.inr (Or.inr (by omega))⟩
    · exact ⟨0, Or.inr (Or.inr (by omega))⟩
    · exact ⟨0, Or.inr (Or.inr (by omega))⟩
  · rcases four i with rfl | rfl | rfl | rfl
    · exact ⟨3, Or.inr (Or.inr (by omega))⟩
    · exact ⟨3, Or.inr (Or.inr (by omega))⟩
    · exact ⟨3, Or.inr (Or.inr (by omega))⟩
    · rcases hdy' with rfl | rfl | rfl
      · exact ⟨1, Or.inl (by convert hc2r using 2 <;> omega)⟩
      · by_cases hdn : 2 ≤ r
        · exact ⟨1, Or.inl (by convert base_col2_black hB (r := r - 2) (by omega) (by omega) using 2 <;> omega)⟩
        · exact ⟨1, Or.inr (Or.inr (by omega))⟩
      · by_cases hup : r + 2 < 2 * m
        · exact ⟨1, Or.inl (by convert base_col2_black hB hup (by omega) using 2 <;> omega)⟩
        · exact ⟨1, Or.inr (Or.inr (by omega))⟩

/-- Audit of an odd cell `(4, r)` in column 4: horizontal, lower diagonal, upper diagonal. -/
private theorem deadG_col4_odd {m : Nat} {B : Board 5} (_hB : Base m B) {G : Int → Int → Prop}
    {r : Nat} (hr : r < 2 * m) (hodd : r % 2 = 1)
    (hhoriz : cellAtInt (2 * m) B 1 (r : Int) = some .black ∨ G 1 (r : Int) ∨
              cellAtInt (2 * m) B 3 (r : Int) = some .black ∨ G 3 (r : Int))
    (hlow : r < 3 ∨
            cellAtInt (2 * m) B 3 ((r - 1 : Nat) : Int) = some .black ∨ G 3 ((r - 1 : Nat) : Int) ∨
            G 4 (r : Int))
    (hup : 2 * m ≤ r + 3 ∨
           cellAtInt (2 * m) B 3 ((r + 1 : Nat) : Int) = some .black ∨ G 3 ((r + 1 : Nat) : Int) ∨
           cellAtInt (2 * m) B 1 ((r + 3 : Nat) : Int) = some .black ∨ G 1 ((r + 3 : Nat) : Int) ∨
           G 4 (r : Int)) :
    DeadG (2 * m) B G 4 r := by
  intro dy hdy i
  have hdy' : dy = 0 ∨ dy = 1 ∨ dy = -1 := by simpa using hdy
  rcases four i with rfl | rfl | rfl | rfl
  · exact ⟨3, Or.inr (Or.inr (by omega))⟩
  · exact ⟨3, Or.inr (Or.inr (by omega))⟩
  · exact ⟨3, Or.inr (Or.inr (by omega))⟩
  · rcases hdy' with rfl | rfl | rfl
    · rcases hhoriz with hb1 | hg1 | hb3 | hg3
      · exact ⟨0, Or.inl (by convert hb1 using 2 <;> omega)⟩
      · exact ⟨0, Or.inr (Or.inl (by convert hg1 using 1 <;> omega))⟩
      · exact ⟨2, Or.inl (by convert hb3 using 2 <;> omega)⟩
      · exact ⟨2, Or.inr (Or.inl (by convert hg3 using 1 <;> omega))⟩
    · rcases hlow with hlt | hb3 | hg3 | hg4
      · exact ⟨0, Or.inr (Or.inr (by omega))⟩
      · exact ⟨2, Or.inl (by convert hb3 using 2 <;> omega)⟩
      · exact ⟨2, Or.inr (Or.inl (by convert hg3 using 1 <;> omega))⟩
      · exact ⟨3, Or.inr (Or.inl (by convert hg4 using 1 <;> omega))⟩
    · rcases hup with hge | hb3 | hg3 | hb1 | hg1 | hg4
      · exact ⟨0, Or.inr (Or.inr (by omega))⟩
      · exact ⟨2, Or.inl (by convert hb3 using 2 <;> omega)⟩
      · exact ⟨2, Or.inr (Or.inl (by convert hg3 using 1 <;> omega))⟩
      · exact ⟨0, Or.inl (by convert hb1 using 2 <;> omega)⟩
      · exact ⟨0, Or.inr (Or.inl (by convert hg1 using 1 <;> omega))⟩
      · exact ⟨3, Or.inr (Or.inl (by convert hg4 using 1 <;> omega))⟩

/-- Audit of an odd cell `(0, r)` in column 0: horizontal, lower diagonal, upper diagonal. -/
private theorem deadG_col0_odd {m : Nat} {B : Board 5} (_hB : Base m B) {G : Int → Int → Prop}
    {r : Nat} (hr : r < 2 * m) (hodd : r % 2 = 1)
    (hhoriz : cellAtInt (2 * m) B 1 (r : Int) = some .black ∨ G 1 (r : Int))
    (hup : 2 * m ≤ r + 3 ∨
           cellAtInt (2 * m) B 1 ((r + 1 : Nat) : Int) = some .black ∨ G 1 ((r + 1 : Nat) : Int))
    (hlow : r < 3 ∨
            cellAtInt (2 * m) B 3 ((r - 3 : Nat) : Int) = some .black ∨ G 3 ((r - 3 : Nat) : Int)) :
    DeadG (2 * m) B G 0 r := by
  intro dy hdy i
  have hdy' : dy = 0 ∨ dy = 1 ∨ dy = -1 := by simpa using hdy
  rcases four i with rfl | rfl | rfl | rfl
  · rcases hdy' with rfl | rfl | rfl
    · rcases hhoriz with hb | hg
      · exact ⟨1, Or.inl (by convert hb using 2 <;> omega)⟩
      · exact ⟨1, Or.inr (Or.inl (by convert hg using 1 <;> omega))⟩
    · rcases hup with hge | hb | hg
      · exact ⟨3, Or.inr (Or.inr (by omega))⟩
      · exact ⟨1, Or.inl (by convert hb using 2 <;> omega)⟩
      · exact ⟨1, Or.inr (Or.inl (by convert hg using 1 <;> omega))⟩
    · by_cases h3 : 3 ≤ r
      · rcases hlow with hlt | hb | hg
        · exact ⟨3, Or.inr (Or.inr (by omega))⟩
        · exact ⟨3, Or.inl (by convert hb using 2 <;> omega)⟩
        · exact ⟨3, Or.inr (Or.inl (by convert hg using 1 <;> omega))⟩
      · exact ⟨3, Or.inr (Or.inr (by omega))⟩
  · exact ⟨0, Or.inr (Or.inr (by omega))⟩
  · exact ⟨0, Or.inr (Or.inr (by omega))⟩
  · exact ⟨0, Or.inr (Or.inr (by omega))⟩

/-! ### `DLGuarded`, `DRGuarded`, and `ordinary_safe` -/

private def DLGuarded (A : Fin 5 → Nat → Prop) (B : Board 5) : Prop :=
  stone (B 0) 3 = some .black ∨
  (stone (B 3) 5 = some .black ∧ ¬ A 0 3)

private def DRGuarded (A : Fin 5 → Nat → Prop) (B : Board 5) : Prop :=
  stone (B 4) 3 = some .black ∨
  stone (B 3) 2 = some .black ∨
  (stone (B 1) 5 = some .black ∧ stone (B 3) 3 = some .black ∧ ¬ A 4 3)

private theorem dlGuarded_mono {A : Fin 5 → Nat → Prop} {B : Board 5} {w e : Fin 5}
    (h : DLGuarded A B) : DLGuarded A (play (play B w .white) e .black) := by
  rcases h with h0 | ⟨h3, hna⟩
  · exact Or.inl (stone_play2_mono h0)
  · exact Or.inr ⟨stone_play2_mono h3, hna⟩

private theorem drGuarded_mono {A : Fin 5 → Nat → Prop} {B : Board 5} {w e : Fin 5}
    (h : DRGuarded A B) : DRGuarded A (play (play B w .white) e .black) := by
  rcases h with h4 | h3 | ⟨h1, h3, hna⟩
  · exact Or.inl (stone_play2_mono h4)
  · exact Or.inr (Or.inl (stone_play2_mono h3))
  · exact Or.inr (Or.inr ⟨stone_play2_mono h1, stone_play2_mono h3, hna⟩)

private theorem dl_ne_white {m : Nat} {A : Fin 5 → Nat → Prop} {B : Board 5}
    (hB : Base m B) (hS : Supp (2 * m) A B) (hDL : DLGuarded A B) (w : Fin 5) :
    cellAtInt (2 * m) (play B w .white) 0 3 ≠ some .white := by
  have hm := hB.hm
  rcases hDL with hb03 | ⟨hb35, hna⟩
  · exact cell_black_ne_white (c := 0) (r := 3) (by omega) hb03
  · intro hw
    have hS0 := hS 0 (by decide)
    obtain ⟨c2, hx2, _, _, hst⟩ := cellAtInt_some hw
    have hc2 : c2 = 0 := Fin.ext (by omega)
    subst hc2
    change stone (play B w .white 0) 3 = some .white at hst
    have hlt := stone_bound _ _ _ hst
    have hnoB2 : stone (B 0) 2 ≠ some .black := by
      intro hb02
      apply hB.nb
      have hb24 : stone (B 2) 4 = some .black := by
        have := hB.col2 4 (by omega); simpa using this
      exact win_diag_up (x := 0) (y := 2) (by omega) hb02 hB.b1_3 hb24 hb35
    by_cases hlt3 : 3 < (B 0).length
    · have hs3 : stone (B 0) 3 = some .white := by
        by_cases hw0 : w = 0
        · subst hw0; rw [play_eq, stone_append_old hlt3] at hst; exact hst
        · rw [play_ne _ _ _ _ (Ne.symm hw0)] at hst; exact hst
      obtain ⟨p2, hp2⟩ := stone_some_of_lt (B 0) 2 (by omega)
      cases p2
      · exact hnoB2 hp2
      · exact hna (hS0.1 2 hlt3 hp2 hs3)
    · have hge3 : (B 0).length = 3 := by
        rw [play_len] at hlt
        split_ifs at hlt <;> omega
      obtain ⟨p2, hp2⟩ := stone_some_of_lt (B 0) 2 (by omega)
      cases p2
      · exact hnoB2 hp2
      · have := hS0.2.1 (by omega) (by omega) (by rw [hge3]; exact hp2)
        rw [hge3] at this; exact hna this

private theorem dr_dead {m : Nat} {A : Fin 5 → Nat → Prop} {B : Board 5}
    (hB : Base m B) (hS : Supp (2 * m) A B) (hDR : DRGuarded A B) (w : Fin 5) :
    cellAtInt (2 * m) (play B w .white) 4 3 ≠ some .white ∨
    cellAtInt (2 * m) B 3 2 = some .black := by
  have hm := hB.hm
  rcases hDR with hb43 | hb32 | ⟨hb15, hb33, hna⟩
  · exact Or.inl (cell_black_ne_white (c := 4) (r := 3) (by omega) hb43)
  · exact Or.inr (cell_black (c := 3) (r := 2) (by omega) hb32)
  · left; intro hw
    have hS4 := hS 4 (by decide)
    obtain ⟨c2, hx2, _, _, hst⟩ := cellAtInt_some hw
    have hc2 : c2 = 4 := Fin.ext (by omega)
    subst hc2
    change stone (play B w .white 4) 3 = some .white at hst
    have hlt := stone_bound _ _ _ hst
    have hnoB2 : stone (B 4) 2 ≠ some .black := by
      intro hb42
      apply hB.nb
      have hb24 : stone (B 2) 4 = some .black := by
        have := hB.col2 4 (by omega); simpa using this
      exact win_diag_dn (x := 1) (y := 5) (by decide) (by omega) hb15 hb24 hb33 hb42
    by_cases hlt3 : 3 < (B 4).length
    · have hs3 : stone (B 4) 3 = some .white := by
        by_cases hw4 : w = 4
        · subst hw4; rw [play_eq, stone_append_old hlt3] at hst; exact hst
        · rw [play_ne _ _ _ _ (Ne.symm hw4)] at hst; exact hst
      obtain ⟨p2, hp2⟩ := stone_some_of_lt (B 4) 2 (by omega)
      cases p2
      · exact hnoB2 hp2
      · exact hna (hS4.1 2 hlt3 hp2 hs3)
    · have hge3 : (B 4).length = 3 := by
        rw [play_len] at hlt
        split_ifs at hlt <;> omega
      obtain ⟨p2, hp2⟩ := stone_some_of_lt (B 4) 2 (by omega)
      cases p2
      · exact hnoB2 hp2
      · have := hS4.2.1 (by omega) (by omega) (by rw [hge3]; exact hp2)
        rw [hge3] at this; exact hna this

private theorem deadG_static_mono {H : Nat} {B : Board 5} {w e : Fin 5} {c : Fin 5} {r : Nat}
    (hd : DeadG H B (fun _ _ => False) c r) :
    DeadG H (play (play B w .white) e .black) (fun _ _ => False) c r := by
  intro dy hdy i
  obtain ⟨j, hb | hf | ho⟩ := hd dy hdy i
  · exact ⟨j, Or.inl (cell_play_mono (cell_play_mono hb w .white) e .black)⟩
  · exact hf.elim
  · exact ⟨j, Or.inr (Or.inr ho)⟩

private theorem deadG_weaken {H : Nat} {B : Board 5} {G1 G2 : Int → Int → Prop} {c : Fin 5} {r : Nat}
    (himp : ∀ x y, G1 x y → G2 x y) (hd : DeadG H B G1 c r) : DeadG H B G2 c r := by
  intro dy hdy i
  obtain ⟨j, hb | hg | ho⟩ := hd dy hdy i
  · exact ⟨j, Or.inl hb⟩
  · exact ⟨j, Or.inr (Or.inl (himp _ _ hg))⟩
  · exact ⟨j, Or.inr (Or.inr ho)⟩

private theorem not_full_exists_legal {H : Nat} {B : Board 5} (hval : Valid H B)
    (hnf : ¬ BoardFull H B) : ∃ c : Fin 5, Legal H B c := by
  by_contra h
  push Not at h
  apply hnf
  intro c
  have h1 := hval c
  have h2 := h c
  change ¬ (B c).length < H at h2
  omega

/-- **Reusable Engine 1 (`ordinary_safe`)**:
    Whenever `D_L` and `D_R` are guarded and every allowed exception in `A` is statically dead
    (via existing Black stones or out-of-bounds), ordinary covers never lose. -/
private theorem ordinary_safe {m : Nat} {A : Fin 5 → Nat → Prop} {B : Board 5}
    (hB : Base m B) (hS : Supp (2 * m) A B)
    (hDL : DLGuarded A B) (hDR : DRGuarded A B)
    (hA : ∀ c r, c ≠ 2 → A c r → DeadG (2 * m) B (fun _ _ => False) c r) :
    Safe (2 * m) B := by
  let Inv : Board 5 → Prop := fun R =>
    Base m R ∧ Supp (2 * m) A R ∧ DLGuarded A R ∧ DRGuarded A R ∧
    (∀ c r, c ≠ 2 → A c r → DeadG (2 * m) R (fun _ _ => False) c r)
  refine safe_of_inv2_exit Inv (fun _ h => ⟨h.1.tm, h.1.nw⟩) ?_ B ⟨hB, hS, hDL, hDR, hA⟩
  intro R ⟨hBR, hSR, hDLR, hDRR, hAR⟩ w hw
  have hw2 : w ≠ 2 := by rintro rfl; change (R 2).length < 2 * m at hw; have := hBR.len2; omega
  have hnw1 : ¬ HasFour (2 * m) (play R w .white) .white := by
    refine no_white_G hw hBR.nw hBR.nb ((hSR w hw2).2.2 hw)
      (G := fun x y => cellAtInt (2 * m) (play R w .white) x y ≠ some .white) ?_ (fun _ _ h => h)
    intro d r hcell
    rcases base_exc_cases hBR hSR hcell with ⟨hd2, rfl⟩ | ⟨hd2, ha⟩
    · exact deadG_row0 hBR (dl_ne_white hBR hSR hDLR w) (dr_dead hBR hSR hDRR w) hd2
    · exact deadG_weaken (fun _ _ hf => hf.elim) (hAR d r hd2 ha)
  refine ⟨hnw1, ?_⟩
  by_cases hfull : BoardFull (2 * m) (play R w .white)
  · exact Or.inl hfull
  right
  by_cases hwfill : (R w).length + 1 < 2 * m
  · have he : Legal (2 * m) (play R w .white) w := by
      change (play R w .white w).length < 2 * m; rw [play_len]; simp; exact hwfill
    refine ⟨w, he, ?_⟩
    by_cases hwin : HasFour (2 * m) (play (play R w .white) w .black) .black
    · exact Or.inl hwin
    exact Or.inr (Or.inr ⟨base_step2 hBR hw he hnw1 hwin, supp_cover hSR hw2 hw,
      dlGuarded_mono hDLR, drGuarded_mono hDRR,
      fun c r hc ha => deadG_static_mono (hAR c r hc ha)⟩)
  · obtain ⟨e, he⟩ := not_full_exists_legal (play_valid hBR.valid hw) hfull
    have hwe : w ≠ e := by
      rintro rfl; change (play R w .white w).length < 2 * m at he
      rw [play_len] at he; simp at he; omega
    have he2 : e ≠ 2 := by
      rintro rfl; change (play R w .white 2).length < 2 * m at he
      rw [play_ne _ _ _ _ hw2.symm] at he; have := hBR.len2; omega
    refine ⟨e, he, ?_⟩
    by_cases hwin : HasFour (2 * m) (play (play R w .white) e .black) .black
    · exact Or.inl hwin
    exact Or.inr (Or.inr ⟨base_step2 hBR hw he hnw1 hwin,
      supp_step_diff hSR hwe hw2 he2 hw (fun h => by omega) (fun h => by omega),
      dlGuarded_mono hDLR, drGuarded_mono hDRR,
      fun c r hc ha => deadG_static_mono (hAR c r hc ha)⟩)

/-- **Reusable Engine 2 (`common_col3_finish`)**:
    When `B_1(2b - 3)`, `B_1(2b)`, `B_4(2b)` are all present, column `0` is `Col0OK`,
    `D_R` is guarded, `¬ A 3 (2b)`, and every exception in `A` is dead using existing Black stones
    or odd rows of column `0`, Black never loses (keeping column `0` paired and spending free moves in column `3`). -/
private theorem common_col3_finish {m b : Nat} {A : Fin 5 → Nat → Prop} {B : Board 5}
    (hb3 : 3 ≤ b) (hbm : b < m) (hna3 : ¬ A 3 (2 * b))
    (hB : Base m B) (h0 : Col0OK (B 0)) (hS : Supp (2 * m) A B) (hDR : DRGuarded A B)
    (hb1m3 : stone (B 1) (2 * b - 3) = some .black)
    (hb1n : stone (B 1) (2 * b) = some .black)
    (hb4n : stone (B 4) (2 * b) = some .black)
    (hA : ∀ c r, c ≠ 2 → A c r →
      DeadG (2 * m) B (fun x y => x = 0 ∧ 0 ≤ y ∧ y < (2 * m : Int) ∧ y.toNat % 2 = 1) c r) :
    Safe (2 * m) B := by
  let G0 : Int → Int → Prop := fun x y => x = 0 ∧ 0 ≤ y ∧ y < (2 * m : Int) ∧ y.toNat % 2 = 1
  let Inv : Board 5 → Prop := fun R =>
    Base m R ∧ Col0OK (R 0) ∧ Supp (2 * m) A R ∧ DRGuarded A R ∧
    stone (R 1) (2 * b - 3) = some .black ∧ stone (R 1) (2 * b) = some .black ∧
    stone (R 4) (2 * b) = some .black ∧
    (∀ c r, c ≠ 2 → A c r → DeadG (2 * m) R G0 c r)
  have deadG0_mono : ∀ {R : Board 5} {w e c : Fin 5} {r : Nat},
      DeadG (2 * m) R G0 c r → DeadG (2 * m) (play (play R w .white) e .black) G0 c r := by
    intro R w e c r hd dy hdy i
    obtain ⟨j, hb | hg | ho⟩ := hd dy hdy i
    · exact ⟨j, Or.inl (cell_play_mono (cell_play_mono hb w .white) e .black)⟩
    · exact ⟨j, Or.inr (Or.inl hg)⟩
    · exact ⟨j, Or.inr (Or.inr ho)⟩
  refine safe_of_inv2_exit Inv (fun _ h => ⟨h.1.tm, h.1.nw⟩) ?_ B
    ⟨hB, h0, hS, hDR, hb1m3, hb1n, hb4n, hA⟩
  intro R ⟨hBR, h0R, hSR, hDRR, h1m3, h1n, h4n, hAR⟩ w hw
  have hm := hBR.hm
  have hw2 : w ≠ 2 := by rintro rfl; change (R 2).length < 2 * m at hw; have := hBR.len2; omega
  have hnw1 : ¬ HasFour (2 * m) (play R w .white) .white := by
    refine no_white_G hw hBR.nw hBR.nb ((hSR w hw2).2.2 hw)
      (G := fun x y => cellAtInt (2 * m) (play R w .white) x y ≠ some .white) ?_ (fun _ _ h => h)
    intro d r hcell
    rcases base_exc_cases hBR hSR hcell with ⟨hd2, rfl⟩ | ⟨hd2, ha⟩
    · exact deadG_row0 hBR (col0_odd_ne_white h0R (r := 3) (by omega) (by decide))
        (dr_dead hBR hSR hDRR w) hd2
    · refine deadG_weaken ?_ (hAR d r hd2 ha)
      rintro x y ⟨rfl, hy0, hyH, hodd⟩
      have heq : (y.toNat : Int) = y := Int.toNat_of_nonneg hy0
      rw [← heq]
      exact col0_odd_ne_white h0R (r := y.toNat) (by omega) hodd
  -- Deduce (R 3).length ≤ 2 * b - 1 from ¬ HasFour R .black and ¬ A 3 (2 * b)
  have hlen3 : (R 3).length ≤ 2 * b - 1 := by
    by_contra hgt
    have hge : 2 * b ≤ (R 3).length := by omega
    have hno3m1 : stone (R 3) (2 * b - 1) ≠ some .black := by
      intro hb3
      apply hBR.nb
      have hb2 : stone (R 2) (2 * b - 2) = some .black := by
        have := hBR.col2 (2 * b - 2) (by omega); rw [if_pos (by omega)] at this; exact this
      have e1 : (2 * b - 3) + 1 = 2 * b - 2 := by omega
      have e2 : (2 * b - 3) + 2 = 2 * b - 1 := by omega
      have e3 : (2 * b - 3) + 3 = 2 * b := by omega
      exact win_diag_up (x := 1) (y := 2 * b - 3) (by omega) h1m3
        (by rwa [e1]) (by rwa [e2]) (by rwa [e3])
    have hno3n : stone (R 3) (2 * b) ≠ some .black := by
      intro hb3
      apply hBR.nb
      have hb2 : stone (R 2) (2 * b) = some .black := by
        have := hBR.col2 (2 * b) (by omega); rw [if_pos (by omega)] at this; exact this
      exact win_horiz (x := 1) (r := 2 * b) (by omega) h1n hb2 hb3 h4n
    obtain ⟨pm, hpm⟩ := stone_some_of_lt (R 3) (2 * b - 1) (by omega)
    cases pm
    · exact hno3m1 hpm
    · by_cases hgt2 : 2 * b < (R 3).length
      · obtain ⟨pn, hpn⟩ := stone_some_of_lt (R 3) (2 * b) hgt2
        cases pn
        · exact hno3n hpn
        · have e : (2 * b - 1) + 1 = 2 * b := by omega
          have ha := (hSR 3 (by decide)).1 (2 * b - 1) (by omega) hpm (by rw [e]; exact hpn)
          rw [e] at ha; exact hna3 ha
      · have heq : (R 3).length = 2 * b := by omega
        have ha := (hSR 3 (by decide)).2.1 (by omega) (by omega) (by rw [heq]; exact hpm)
        rw [heq] at ha; exact hna3 ha
  refine ⟨hnw1, Or.inr ?_⟩
  by_cases hw0 : w = 0
  · subst hw0
    have hw_lt : (R 0).length < 2 * m := hw
    have he : Legal (2 * m) (play R 0 .white) 0 := by
      change (play R 0 .white 0).length < 2 * m; rw [play_len]; simp; have := h0R.1; omega
    refine ⟨0, he, ?_⟩
    by_cases hwin : HasFour (2 * m) (play (play R 0 .white) 0 .black) .black
    · exact Or.inl hwin
    exact Or.inr (Or.inr ⟨base_step2 hBR hw he hnw1 hwin,
      by rw [play_eq, play_eq]; exact col0OK_cover h0R,
      supp_cover hSR (by decide) hw, drGuarded_mono hDRR,
      stone_play2_mono h1m3, stone_play2_mono h1n, stone_play2_mono h4n,
      fun c r hc ha => deadG0_mono (hAR c r hc ha)⟩)
  · by_cases hwfill : (R w).length + 1 < 2 * m
    · have he : Legal (2 * m) (play R w .white) w := by
        change (play R w .white w).length < 2 * m; rw [play_len]; simp; exact hwfill
      refine ⟨w, he, ?_⟩
      by_cases hwin : HasFour (2 * m) (play (play R w .white) w .black) .black
      · exact Or.inl hwin
      exact Or.inr (Or.inr ⟨base_step2 hBR hw he hnw1 hwin,
        by rw [play_ne _ _ _ _ (Ne.symm hw0), play_ne _ _ _ _ (Ne.symm hw0)]; exact h0R,
        supp_cover hSR hw2 hw, drGuarded_mono hDRR,
        stone_play2_mono h1m3, stone_play2_mono h1n, stone_play2_mono h4n,
        fun c r hc ha => deadG0_mono (hAR c r hc ha)⟩)
    · -- White filled w ≠ 0, 2, 3 -> play free move e = 3!
      have hw3 : w ≠ 3 := by rintro rfl; omega
      have he : Legal (2 * m) (play R w .white) 3 := by
        change (play R w .white 3).length < 2 * m; rw [play_ne _ _ _ _ hw3.symm]; omega
      refine ⟨3, he, ?_⟩
      by_cases hwin : HasFour (2 * m) (play (play R w .white) 3 .black) .black
      · exact Or.inl hwin
      exact Or.inr (Or.inr ⟨base_step2 hBR hw he hnw1 hwin,
        by rw [play_ne _ _ _ _ (by decide), play_ne _ _ _ _ (Ne.symm hw0)]; exact h0R,
        supp_step_diff hSR hw3 hw2 (by decide) hw (fun h => by omega) (fun h => by omega),
        drGuarded_mono hDRR,
        stone_play2_mono h1m3, stone_play2_mono h1n, stone_play2_mono h4n,
        fun c r hc ha => deadG0_mono (hAR c r hc ha)⟩)

/-! ## 3. Initial board `capped m s` facts -/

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
    intro hiff; rw [if_pos hiff] at hst; cases hst
  obtain ⟨c0, hx0, hy0, hp0⟩ := get 0
  obtain ⟨c1, hx1, hy1, hp1⟩ := get 1
  obtain ⟨c2, hx2, hy2, hp2⟩ := get 2
  obtain ⟨c3, hx3, hy3, hp3⟩ := get 3
  have e0 : ((0 : Fin 4) : Int) = 0 := rfl
  have e1 : ((1 : Fin 4) : Int) = 1 := rfl
  have e2 : ((2 : Fin 4) : Int) = 2 := rfl
  have e3 : ((3 : Fin 4) : Int) = 3 := rfl
  rw [e0] at hx0 hy0 hp0; rw [e1] at hx1 hy1 hp1
  rw [e2] at hx2 hy2 hp2; rw [e3] at hx3 hy3 hp3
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

private theorem capped_side_stone (m : Nat) (s : Seed) (c : Fin 5) (r : Nat)
    (hc2 : c ≠ 2) (hr : r < (capped m s c).length) :
    stone (capped m s c) r = some (if r % 2 = 0 then .white else .black) := by
  rw [capped_stone m s c r hr]
  have hne : c.val ≠ 2 := fun hv => hc2 (Fin.ext hv)
  by_cases hev : r % 2 = 0 <;> simp [hne, hev]

private theorem capped_suppCol (m : Nat) (s : Seed) (A : Fin 5 → Nat → Prop) (c : Fin 5)
    (hc2 : c ≠ 2) (heven : (capped m s c).length % 2 = 0) :
    SuppCol (2 * m) A (capped m s) c := by
  refine ⟨?_, ?_, ?_⟩
  · intro r hr h1 h2
    have s1 := capped_side_stone m s c r hc2 (by omega)
    have s2 := capped_side_stone m s c (r + 1) hc2 hr
    rw [s1] at h1; rw [s2] at h2
    split_ifs at h1 h2 <;> first | omega | exact absurd h1 (by decide) | exact absurd h2 (by decide)
  · intro _ hne htop
    have s := capped_side_stone m s c ((capped m s c).length - 1) hc2 (by omega)
    rw [s, if_neg (by omega)] at htop; cases htop
  · intro _ ⟨hl3, ht1, ht2, _⟩
    have s1 := capped_side_stone m s c ((capped m s c).length - 1) hc2 (by omega)
    have s2 := capped_side_stone m s c ((capped m s c).length - 2) hc2 (by omega)
    rw [s1] at ht1; rw [s2] at ht2
    split_ifs at ht1 ht2 <;> first | omega | exact absurd ht1 (by decide)

/-! ## 4. Analytic proof of `small_b2_safe` (`s = (0,2,1,1)` or `(1,2,1,1)`, all `m ≥ 3`) -/

/-- Branch `PRESERVE_1_TO_6`: `|1| = 5` sole odd, `|4| ≥ 4` even, `B_3(2), B_3(5), B_4(1)` present,
    `Allow = {(4, 3), (4, 4)}`. Covers everything until `B_1(6)` is placed -> `ordinary_safe`. -/
private theorem small_b2_preserve_1_to_6 {m : Nat} {B : Board 5}
    (hB : Base m B)
    (hA : Supp (2 * m) (fun c r => c = 4 ∧ (r = 3 ∨ r = 4)) B)
    (hb32 : stone (B 3) 2 = some .black) (hb35 : stone (B 3) 5 = some .black)
    (h1len : (B 1).length = 5)
    (h0ev : (B 0).length % 2 = 0) (h3ev : (B 3).length % 2 = 0) (h4ev : (B 4).length % 2 = 0) :
    Safe (2 * m) B := by
  have hm := hB.hm
  let A : Fin 5 → Nat → Prop := fun c r => c = 4 ∧ (r = 3 ∨ r = 4)
  by_cases hm3 : m = 3
  · -- At H = 6, (1, 6) is out of bounds, so (4, 3) and (4, 4) are already statically dead!
    refine ordinary_safe hB hA (Or.inr ⟨hb35, by simp⟩) (Or.inr (Or.inl hb32)) ?_
    rintro c r _ ⟨rfl, rfl | rfl⟩
    · exact deadG_col4_odd hB (by omega) (by decide)
        (Or.inl (cell_black (c := 1) (by omega) hB.b1_3))
        (Or.inr (Or.inl (cell_black (c := 3) (by omega) hb32)))
        (Or.inl (by omega))
    · exact deadG_outer_even hB (Or.inr rfl) (by omega) (by decide)
  · -- m ≥ 4 (H ≥ 8): col 1 is sole odd at height 5; cover until W_1(5) -> B_1(6) -> ordinary_safe!
    have hm4 : 4 ≤ m := by omega
    let Inv : Board 5 → Prop := fun R =>
      Base m R ∧ Supp (2 * m) A R ∧ stone (R 3) 2 = some .black ∧ stone (R 3) 5 = some .black ∧
      (R 1).length = 5 ∧ (R 0).length % 2 = 0 ∧ (R 3).length % 2 = 0 ∧ (R 4).length % 2 = 0
    refine safe_of_inv2_exit Inv (fun _ h => ⟨h.1.tm, h.1.nw⟩) ?_ B
      ⟨hB, hA, hb32, hb35, h1len, h0ev, h3ev, h4ev⟩
    intro R ⟨hBR, hSR, h32, h35, h1l, h0e, h3e, h4e⟩ w hw
    have hw2 : w ≠ 2 := by rintro rfl; change (R 2).length < 2 * m at hw; have := hBR.len2; omega
    have hnw1 : ¬ HasFour (2 * m) (play R w .white) .white := by
      refine no_white_G hw hBR.nw hBR.nb ((hSR w hw2).2.2 hw)
        (G := fun x y => cellAtInt (2 * m) (play R w .white) x y ≠ some .white) ?_ (fun _ _ h => h)
      intro d r hcell
      rcases base_exc_cases hBR hSR hcell with ⟨hd2, rfl⟩ | ⟨_, rfl, rfl | rfl⟩
      · exact deadG_row0 hBR (dl_ne_white hBR hSR (Or.inr ⟨h35, by simp [A]⟩) w)
          (Or.inr (cell_black (c := 3) (r := 2) (by omega) h32)) hd2
      · exact deadG_col4_odd hBR (by omega) (by decide)
          (Or.inl (cell_black (c := 1) (by omega) hBR.b1_3))
          (Or.inr (Or.inl (cell_black (c := 3) (by omega) h32)))
          (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (cell_above_ne_white (c := 1) (Or.inl (by omega))))))))
      · exact deadG_outer_even hBR (Or.inr rfl) (by omega) (by decide)
    refine ⟨hnw1, Or.inr ?_⟩
    have hwfill : (R w).length + 1 < 2 * m := by
      rcases Grand.Cross.five w with rfl | rfl | rfl | rfl | rfl <;>
        (change (R _).length < 2 * m at hw; omega)
    have he : Legal (2 * m) (play R w .white) w := by
      change (play R w .white w).length < 2 * m; rw [play_len]; simp; exact hwfill
    refine ⟨w, he, ?_⟩
    by_cases hwin : HasFour (2 * m) (play (play R w .white) w .black) .black
    · exact Or.inl hwin
    have hBR' := base_step2 hBR hw he hnw1 hwin
    have hSR' := supp_cover hSR hw2 hw
    have h32' := stone_play2_mono (w := w) (e := w) h32
    have h35' := stone_play2_mono (w := w) (e := w) h35
    by_cases hw1 : w = 1
    · subst hw1
      have hb16 : stone (play (play R 1 .white) 1 .black 1) 6 = some .black := by
        rw [play_eq, play_eq]; have e : (6 : Nat) = (R 1).length + 1 := by omega
        rw [e, stone_append2_last]
      refine Or.inr (Or.inl (ordinary_safe hBR' hSR' (Or.inr ⟨h35', by simp [A]⟩)
        (Or.inr (Or.inl h32')) ?_))
      rintro c r _ ⟨rfl, rfl | rfl⟩
      · exact deadG_col4_odd hBR' (by omega) (by decide)
          (Or.inl (cell_black (c := 1) (by omega) hBR'.b1_3))
          (Or.inr (Or.inl (cell_black (c := 3) (by omega) h32')))
          (Or.inr (Or.inr (Or.inr (Or.inl (cell_black (c := 1) (by omega) hb16)))))
      · exact deadG_outer_even hBR' (Or.inr rfl) (by omega) (by decide)
    · refine Or.inr (Or.inr ⟨hBR', hSR', h32', h35', ?_, ?_, ?_, ?_⟩)
      · rw [play2_len]; simp [Ne.symm hw1, h1l]
      · rw [play2_len]; split_ifs <;> omega
      · rw [play2_len]; split_ifs <;> omega
      · rw [play2_len]; split_ifs <;> omega

/-- Branch `WAIT_1_OR_4`: after `B_3(2), W_4(2), B_3(3), W_3(4), B_3(5)`.
    `|4| = 3` sole odd (`B_4(1), W_4(2)`), `|1| = 4`, `|3| ≥ 6` even, `|0|` even. -/
private theorem small_b2_wait_1_or_4 {m : Nat} {B : Board 5}
    (hB : Base m B)
    (hA : Supp (2 * m) (fun c r => c = 4 ∧ r = 3) B)
    (hb32 : stone (B 3) 2 = some .black) (hb35 : stone (B 3) 5 = some .black)
    (h1len : (B 1).length = 4) (h4len : (B 4).length = 3)
    (h0ev : (B 0).length % 2 = 0) (h3ev : (B 3).length % 2 = 0) :
    Safe (2 * m) B := by
  have hm := hB.hm
  let A : Fin 5 → Nat → Prop := fun c r => c = 4 ∧ r = 3
  let Inv : Board 5 → Prop := fun R =>
    Base m R ∧ Supp (2 * m) A R ∧ stone (R 3) 2 = some .black ∧ stone (R 3) 5 = some .black ∧
    (R 1).length = 4 ∧ (R 4).length = 3 ∧ (R 0).length % 2 = 0 ∧ (R 3).length % 2 = 0
  refine safe_of_inv2_exit Inv (fun _ h => ⟨h.1.tm, h.1.nw⟩) ?_ B
    ⟨hB, hA, hb32, hb35, h1len, h4len, h0ev, h3ev⟩
  intro R ⟨hBR, hSR, h32, h35, h1l, h4l, h0e, h3e⟩ w hw
  have hw2 : w ≠ 2 := by rintro rfl; change (R 2).length < 2 * m at hw; have := hBR.len2; omega
  have hnw1 : ¬ HasFour (2 * m) (play R w .white) .white := by
    refine no_white_G hw hBR.nw hBR.nb ((hSR w hw2).2.2 hw)
      (G := fun x y => cellAtInt (2 * m) (play R w .white) x y ≠ some .white) ?_ (fun _ _ h => h)
    intro d r hcell
    rcases base_exc_cases hBR hSR hcell with ⟨hd2, rfl⟩ | ⟨_, rfl, rfl⟩
    · exact deadG_row0 hBR (dl_ne_white hBR hSR (Or.inr ⟨h35, by simp [A]⟩) w)
        (Or.inr (cell_black (c := 3) (r := 2) (by omega) h32)) hd2
    · exact deadG_col4_odd hBR (by omega) (by decide)
        (Or.inl (cell_black (c := 1) (by omega) hBR.b1_3))
        (Or.inr (Or.inl (cell_black (c := 3) (by omega) h32)))
        (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (cell_above_ne_white (c := 1) (Or.inl (by omega))))))))
  refine ⟨hnw1, Or.inr ?_⟩
  rcases Grand.Cross.five w with rfl | rfl | rfl | rfl | rfl
  · -- w = 0: cover 0
    have hw_lt : (R 0).length < 2 * m := hw
    have he : Legal (2 * m) (play R 0 .white) 0 := by
      change (play R 0 .white 0).length < 2 * m; rw [play_len]; simp; omega
    refine ⟨0, he, ?_⟩
    by_cases hwin : HasFour (2 * m) (play (play R 0 .white) 0 .black) .black
    · exact Or.inl hwin
    refine Or.inr (Or.inr ⟨base_step2 hBR hw he hnw1 hwin, supp_cover hSR (by decide) hw,
      stone_play2_mono h32, stone_play2_mono h35, ?_, ?_, ?_, ?_⟩)
    all_goals rw [play2_len]; simp; omega
  · -- w = 1: W_1(4) -> play B_4(3), removing (4,3) and leaving harmless (1,5) -> ordinary_safe!
    have he : Legal (2 * m) (play R 1 .white) 4 := by
      change (play R 1 .white 4).length < 2 * m; rw [play_ne _ _ _ _ (by decide)]; omega
    refine ⟨4, he, ?_⟩
    by_cases hwin : HasFour (2 * m) (play (play R 1 .white) 4 .black) .black
    · exact Or.inl hwin
    have hBR' := base_step2 hBR hw he hnw1 hwin
    have h32' := stone_play2_mono (w := 1) (e := 4) h32
    have h35' := stone_play2_mono (w := 1) (e := 4) h35
    let A' : Fin 5 → Nat → Prop := fun c r => c = 1 ∧ r = 5
    have hSR' : Supp (2 * m) A' (play (play R 1 .white) 4 .black) := by
      intro c hc2
      rcases Grand.Cross.five c with rfl | rfl | rfl | rfl | rfl
      · exact suppCol_eq (by rw [play_ne _ _ _ _ (by decide), play_ne _ _ _ _ (by decide)])
          (suppCol_mono (by intro r h; simp [A] at h) (hSR 0 (by decide)))
      · have h1' : SuppCol (2 * m) A' (play R 1 .white) 1 := by
          refine suppCol_white (suppCol_mono (by intro r h; simp [A] at h) (hSR 1 (by decide))) hw
            (fun _ => ⟨rfl, by omega⟩) (fun _ => Or.inr (Or.inl ?_))
          have e : (R 1).length - 1 = 3 := by omega
          rw [e, hBR.b1_3]; decide
        exact suppCol_eq (play_ne _ _ _ _ (by decide)) h1'
      · exact absurd rfl hc2
      · exact suppCol_eq (by rw [play_ne _ _ _ _ (by decide), play_ne _ _ _ _ (by decide)])
          (suppCol_mono (by intro r h; simp [A] at h) (hSR 3 (by decide)))
      · -- col 4 gets B_4(3) on top of W_4(2), so no WW in col 4 and B-top!
        have heq4 : play (play R 1 .white) 4 .black 4 = (R 4) ++ [.black] := by
          rw [play_eq, play_ne _ _ _ _ (by decide)]
        refine ⟨?_, ?_, ?_⟩
        · intro r hr h1 h2
          rw [heq4] at hr h1 h2
          simp only [List.length_append, List.length_singleton] at hr
          by_cases hlt' : r + 1 < (R 4).length
          · rw [stone_append_old (by omega)] at h1; rw [stone_append_old hlt'] at h2
            have ha := (hSR 4 (by decide)).1 r hlt' h1 h2
            simp [A] at ha; omega
          · have hr' : r + 1 = (R 4).length := by omega
            rw [hr', stone_append_last] at h2; cases h2
        · intro _ _ htop
          rw [heq4] at htop
          have e : ((R 4) ++ [Player.black]).length - 1 = (R 4).length := by simp
          rw [e, stone_append_last] at htop; cases htop
        · intro _ ⟨_, ht1, _, _⟩
          rw [heq4] at ht1
          have e : ((R 4) ++ [Player.black]).length - 1 = (R 4).length := by simp
          rw [e, stone_append_last] at ht1; cases ht1
    refine Or.inr (Or.inl (ordinary_safe hBR' hSR' (Or.inr ⟨h35', by simp [A']⟩)
      (Or.inr (Or.inl h32')) ?_))
    rintro c r _ ⟨rfl, rfl⟩
    exact deadG_col1_odd hBR' (by omega) (by decide)
      (Or.inl (cell_black (c := 3) (by omega) h35'))
  · exact absurd rfl hw2
  · -- w = 3: cover 3
    have hw_lt : (R 3).length < 2 * m := hw
    have he : Legal (2 * m) (play R 3 .white) 3 := by
      change (play R 3 .white 3).length < 2 * m; rw [play_len]; simp; omega
    refine ⟨3, he, ?_⟩
    by_cases hwin : HasFour (2 * m) (play (play R 3 .white) 3 .black) .black
    · exact Or.inl hwin
    refine Or.inr (Or.inr ⟨base_step2 hBR hw he hnw1 hwin, supp_cover hSR (by decide) hw,
      stone_play2_mono h32, stone_play2_mono h35, ?_, ?_, ?_, ?_⟩)
    all_goals rw [play2_len]; simp; omega
  · -- w = 4: W_4(3) -> play B_1(4), enter PRESERVE_1_TO_6!
    have he : Legal (2 * m) (play R 4 .white) 1 := by
      change (play R 4 .white 1).length < 2 * m; rw [play_ne _ _ _ _ (by decide)]; omega
    refine ⟨1, he, ?_⟩
    by_cases hwin : HasFour (2 * m) (play (play R 4 .white) 1 .black) .black
    · exact Or.inl hwin
    have hBR' := base_step2 hBR hw he hnw1 hwin
    have hSR' : Supp (2 * m) (fun c r => c = 4 ∧ (r = 3 ∨ r = 4)) (play (play R 4 .white) 1 .black) := by
      refine supp_step_diff (supp_mono (by intro c r _ ⟨h1, h2⟩; exact ⟨h1, Or.inl h2⟩) hSR)
        (by decide) (by decide) (by decide) hw (fun _ => ⟨rfl, Or.inr (by omega)⟩) ?_
      intro _; right; right
      have e : (R 4).length - 2 = 1 := by omega
      rw [e, hBR.b4_1]; decide
    refine Or.inr (Or.inl (small_b2_preserve_1_to_6 hBR' hSR'
      (stone_play2_mono h32) (stone_play2_mono h35)
      (by rw [play2_len]; simp; omega) (by rw [play2_len]; simp; omega)
      (by rw [play2_len]; simp; omega) (by rw [play2_len]; simp; omega)))

/-- Branch `ROW4_FINISH`: `B_1(4), B_3(2), B_3(4)` present, `|4| = 3` sole odd, `Col0OK`,
    `Allow = {(3, 6), (4, 3)}`. Covers everything until `W_4(3)` -> `B_4(4)` wins horizontally! -/
private theorem small_b2_row4_finish {m : Nat} {B : Board 5}
    (hB : Base m B) (h0 : Col0OK (B 0))
    (hS : Supp (2 * m) (fun c r => (c = 3 ∧ r = 6) ∨ (c = 4 ∧ r = 3)) B)
    (hb14 : stone (B 1) 4 = some .black) (hb32 : stone (B 3) 2 = some .black)
    (hb34 : stone (B 3) 4 = some .black)
    (h1ev : (B 1).length % 2 = 0) (h3ev : (B 3).length % 2 = 0) (h4len : (B 4).length = 3) :
    Safe (2 * m) B := by
  have hm := hB.hm
  let A : Fin 5 → Nat → Prop := fun c r => (c = 3 ∧ r = 6) ∨ (c = 4 ∧ r = 3)
  let Inv : Board 5 → Prop := fun R =>
    Base m R ∧ Col0OK (R 0) ∧ Supp (2 * m) A R ∧
    stone (R 1) 4 = some .black ∧ stone (R 3) 2 = some .black ∧ stone (R 3) 4 = some .black ∧
    (R 1).length % 2 = 0 ∧ (R 3).length % 2 = 0 ∧ (R 4).length = 3
  refine safe_of_inv2_exit Inv (fun _ h => ⟨h.1.tm, h.1.nw⟩) ?_ B
    ⟨hB, h0, hS, hb14, hb32, hb34, h1ev, h3ev, h4len⟩
  intro R ⟨hBR, h0R, hSR, h14, h32, h34, h1e, h3e, h4l⟩ w hw
  have hw2 : w ≠ 2 := by rintro rfl; change (R 2).length < 2 * m at hw; have := hBR.len2; omega
  have hnw1 : ¬ HasFour (2 * m) (play R w .white) .white := by
    refine no_white_G hw hBR.nw hBR.nb ((hSR w hw2).2.2 hw)
      (G := fun x y => cellAtInt (2 * m) (play R w .white) x y ≠ some .white) ?_ (fun _ _ h => h)
    intro d r hcell
    rcases base_exc_cases hBR hSR hcell with ⟨hd2, rfl⟩ | ⟨_, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
    · exact deadG_row0 hBR (col0_odd_ne_white h0R (r := 3) (by omega) (by decide))
        (Or.inr (cell_black (c := 3) (r := 2) (by omega) h32)) hd2
    · -- (3, 6)
      intro dy hdy i
      have hdy' : dy = 0 ∨ dy = 1 ∨ dy = -1 := by simpa using hdy
      rcases four i with rfl | rfl | rfl | rfl
      · exact ⟨3, Or.inr (Or.inr (by omega))⟩
      · exact ⟨3, Or.inr (Or.inr (by omega))⟩
      · rcases hdy' with rfl | rfl | rfl
        · by_cases h6 : 6 < 2 * m
          · exact ⟨1, Or.inl (by convert base_col2_black hBR (r := 6) h6 (by decide) using 2 <;> omega)⟩
          · exact ⟨1, Or.inr (Or.inr (by omega))⟩
        · exact ⟨0, Or.inl (by convert cell_black (H := 2 * m) (c := 1) (r := 4) (by omega) h14 using 2 <;> omega)⟩
        · have h45 : cellAtInt (2 * m) (play R w .white) 4 5 ≠ some .white :=
            cell_above_ne_white (c := 4) (w := w) (r := 5) (Or.inl (by omega))
          exact ⟨3, Or.inr (Or.inl (by convert h45 using 1 <;> omega))⟩
      · rcases hdy' with rfl | rfl | rfl
        · by_cases h6 : 6 < 2 * m
          · exact ⟨2, Or.inl (by convert base_col2_black hBR (r := 6) h6 (by decide) using 2 <;> omega)⟩
          · exact ⟨2, Or.inr (Or.inr (by omega))⟩
        · exact ⟨1, Or.inl (by convert cell_black (H := 2 * m) (c := 1) (r := 4) (by omega) h14 using 2 <;> omega)⟩
        · by_cases h9 : 9 < 2 * m
          · exact ⟨0, Or.inr (Or.inl (by convert col0_odd_ne_white h0R (w := w) (r := 9) h9 (by decide) using 1 <;> omega))⟩
          · exact ⟨0, Or.inr (Or.inr (by omega))⟩
    · -- (4, 3)
      exact deadG_col4_odd hBR (by omega) (by decide)
        (Or.inl (cell_black (c := 1) (by omega) hBR.b1_3))
        (Or.inr (Or.inl (cell_black (c := 3) (by omega) h32)))
        (Or.inr (Or.inl (cell_black (c := 3) (by omega) h34)))
  refine ⟨hnw1, Or.inr ?_⟩
  by_cases hw4 : w = 4
  · subst hw4
    have he : Legal (2 * m) (play R 4 .white) 4 := by
      change (play R 4 .white 4).length < 2 * m; rw [play_len]; simp; omega
    refine ⟨4, he, Or.inl ?_⟩
    have hb24 : stone (play (play R 4 .white) 4 .black 2) 4 = some .black := by
      have := hBR.col2 4 (by omega); rw [if_pos (by decide)] at this; exact stone_play2_mono this
    have hb44 : stone (play (play R 4 .white) 4 .black 4) 4 = some .black := by
      rw [play_eq, play_eq]; exact stone_append2_last_eq (by omega)
    exact win_horiz (x := 1) (r := 4) (by omega) (stone_play2_mono h14) hb24 (stone_play2_mono h34) hb44
  · have hwfill : (R w).length + 1 < 2 * m := by
      rcases Grand.Cross.five w with rfl | rfl | rfl | rfl | rfl
      · have := h0R.1; change (R 0).length < 2 * m at hw; omega
      · change (R 1).length < 2 * m at hw; omega
      · exact absurd rfl hw2
      · change (R 3).length < 2 * m at hw; omega
      · exact absurd rfl hw4
    have he : Legal (2 * m) (play R w .white) w := by
      change (play R w .white w).length < 2 * m; rw [play_len]; simp; exact hwfill
    refine ⟨w, he, ?_⟩
    by_cases hwin : HasFour (2 * m) (play (play R w .white) w .black) .black
    · exact Or.inl hwin
    refine Or.inr (Or.inr ⟨base_step2 hBR hw he hnw1 hwin, ?_, supp_cover hSR hw2 hw,
      stone_play2_mono h14, stone_play2_mono h32, stone_play2_mono h34, ?_, ?_, ?_⟩)
    · by_cases hw0 : w = 0
      · subst hw0; rw [play_eq, play_eq]; exact col0OK_cover h0R
      · rw [play_ne _ _ _ _ (Ne.symm hw0), play_ne _ _ _ _ (Ne.symm hw0)]; exact h0R
    · rw [play2_len]; split_ifs <;> omega
    · rw [play2_len]; split_ifs <;> omega
    · rw [play2_len]; simp [Ne.symm hw4, h4l]

/-- Branch `ROW4_CHASE`: `B_1(4), B_3(2), B_3(4)` present, `|1| ≥ 5` odd, `|3| ≥ 6` even, `|4| = 2`,
    `Col0OK`, `Allow = {(3, 6)}`. Waits for `W_4(2)` or col 1 full -> `ROW4_FINISH`. -/
private theorem small_b2_row4_chase {m : Nat} {B : Board 5}
    (hB : Base m B) (h0 : Col0OK (B 0))
    (hS : Supp (2 * m) (fun c r => c = 3 ∧ r = 6) B)
    (hb14 : stone (B 1) 4 = some .black) (hb32 : stone (B 3) 2 = some .black)
    (hb34 : stone (B 3) 4 = some .black)
    (h1odd : (B 1).length % 2 = 1) (h1lt : (B 1).length < 2 * m)
    (h3ev : (B 3).length % 2 = 0) (h4len : (B 4).length = 2) :
    Safe (2 * m) B := by
  have hm := hB.hm
  let A : Fin 5 → Nat → Prop := fun c r => c = 3 ∧ r = 6
  let Inv : Board 5 → Prop := fun R =>
    Base m R ∧ Col0OK (R 0) ∧ Supp (2 * m) A R ∧
    stone (R 1) 4 = some .black ∧ stone (R 3) 2 = some .black ∧ stone (R 3) 4 = some .black ∧
    (R 1).length % 2 = 1 ∧ (R 1).length < 2 * m ∧ (R 3).length % 2 = 0 ∧ (R 4).length = 2
  refine safe_of_inv2_exit Inv (fun _ h => ⟨h.1.tm, h.1.nw⟩) ?_ B
    ⟨hB, h0, hS, hb14, hb32, hb34, h1odd, h1lt, h3ev, h4len⟩
  intro R ⟨hBR, h0R, hSR, h14, h32, h34, h1o, h1l, h3e, h4l⟩ w hw
  have hw2 : w ≠ 2 := by rintro rfl; change (R 2).length < 2 * m at hw; have := hBR.len2; omega
  have hnw1 : ¬ HasFour (2 * m) (play R w .white) .white := by
    refine no_white_G hw hBR.nw hBR.nb ((hSR w hw2).2.2 hw)
      (G := fun x y => cellAtInt (2 * m) (play R w .white) x y ≠ some .white) ?_ (fun _ _ h => h)
    intro d r hcell
    rcases base_exc_cases hBR hSR hcell with ⟨hd2, rfl⟩ | ⟨_, rfl, rfl⟩
    · exact deadG_row0 hBR (col0_odd_ne_white h0R (r := 3) (by omega) (by decide))
        (Or.inr (cell_black (c := 3) (r := 2) (by omega) h32)) hd2
    · intro dy hdy i
      have hdy' : dy = 0 ∨ dy = 1 ∨ dy = -1 := by simpa using hdy
      rcases four i with rfl | rfl | rfl | rfl
      · exact ⟨3, Or.inr (Or.inr (by omega))⟩
      · exact ⟨3, Or.inr (Or.inr (by omega))⟩
      · rcases hdy' with rfl | rfl | rfl
        · by_cases h6 : 6 < 2 * m
          · exact ⟨1, Or.inl (by convert base_col2_black hBR (r := 6) h6 (by decide) using 2 <;> omega)⟩
          · exact ⟨1, Or.inr (Or.inr (by omega))⟩
        · exact ⟨0, Or.inl (by convert cell_black (H := 2 * m) (c := 1) (r := 4) (by omega) h14 using 2 <;> omega)⟩
        · have h45 : cellAtInt (2 * m) (play R w .white) 4 5 ≠ some .white :=
            cell_above_ne_white (c := 4) (w := w) (r := 5) (Or.inl (by omega))
          exact ⟨3, Or.inr (Or.inl (by convert h45 using 1 <;> omega))⟩
      · rcases hdy' with rfl | rfl | rfl
        · by_cases h6 : 6 < 2 * m
          · exact ⟨2, Or.inl (by convert base_col2_black hBR (r := 6) h6 (by decide) using 2 <;> omega)⟩
          · exact ⟨2, Or.inr (Or.inr (by omega))⟩
        · exact ⟨1, Or.inl (by convert cell_black (H := 2 * m) (c := 1) (r := 4) (by omega) h14 using 2 <;> omega)⟩
        · by_cases h9 : 9 < 2 * m
          · exact ⟨0, Or.inr (Or.inl (by convert col0_odd_ne_white h0R (w := w) (r := 9) h9 (by decide) using 1 <;> omega))⟩
          · exact ⟨0, Or.inr (Or.inr (by omega))⟩
  refine ⟨hnw1, Or.inr ?_⟩
  rcases Grand.Cross.five w with rfl | rfl | rfl | rfl | rfl
  · -- w = 0: cover 0
    have hw_lt : (R 0).length < 2 * m := hw
    have he : Legal (2 * m) (play R 0 .white) 0 := by
      change (play R 0 .white 0).length < 2 * m; rw [play_len]; simp; have := h0R.1; omega
    refine ⟨0, he, ?_⟩
    by_cases hwin : HasFour (2 * m) (play (play R 0 .white) 0 .black) .black
    · exact Or.inl hwin
    refine Or.inr (Or.inr ⟨base_step2 hBR hw he hnw1 hwin,
      by rw [play_eq, play_eq]; exact col0OK_cover h0R,
      supp_cover hSR (by decide) hw,
      stone_play2_mono h14, stone_play2_mono h32, stone_play2_mono h34, ?_, ?_, ?_, ?_⟩)
    all_goals rw [play2_len]; simp; omega
  · -- w = 1: either fill 1 -> open col 4 -> ROW4_FINISH, or cover 1!
    by_cases hfull : (R 1).length + 1 = 2 * m
    · have he : Legal (2 * m) (play R 1 .white) 4 := by
        change (play R 1 .white 4).length < 2 * m; rw [play_ne _ _ _ _ (by decide)]; omega
      refine ⟨4, he, ?_⟩
      by_cases hwin : HasFour (2 * m) (play (play R 1 .white) 4 .black) .black
      · exact Or.inl hwin
      have hBR' := base_step2 hBR hw he hnw1 hwin
      have hSR' : Supp (2 * m) (fun c r => (c = 3 ∧ r = 6) ∨ (c = 4 ∧ r = 3))
          (play (play R 1 .white) 4 .black) :=
        supp_step_diff (supp_mono (by intro c r _ h; exact Or.inl h) hSR)
          (by decide) (by decide) (by decide) hw (fun h => by omega) (fun h => by omega)
      refine Or.inr (Or.inl (small_b2_row4_finish hBR'
        (by rw [play_ne _ _ _ _ (by decide), play_ne _ _ _ _ (by decide)]; exact h0R)
        hSR' (stone_play2_mono h14) (stone_play2_mono h32) (stone_play2_mono h34)
        (by rw [play2_len]; simp; omega) (by rw [play2_len]; simp; omega)
        (by rw [play2_len]; simp; omega)))
    · have hw_lt : (R 1).length < 2 * m := hw
      have he : Legal (2 * m) (play R 1 .white) 1 := by
        change (play R 1 .white 1).length < 2 * m; rw [play_len]; simp; omega
      refine ⟨1, he, ?_⟩
      by_cases hwin : HasFour (2 * m) (play (play R 1 .white) 1 .black) .black
      · exact Or.inl hwin
      refine Or.inr (Or.inr ⟨base_step2 hBR hw he hnw1 hwin,
        by rw [play_ne _ _ _ _ (by decide), play_ne _ _ _ _ (by decide)]; exact h0R,
        supp_cover hSR (by decide) hw,
        stone_play2_mono h14, stone_play2_mono h32, stone_play2_mono h34, ?_, ?_, ?_, ?_⟩)
      all_goals rw [play2_len]; simp; omega
  · exact absurd rfl hw2
  · -- w = 3: cover 3
    have hw_lt : (R 3).length < 2 * m := hw
    have he : Legal (2 * m) (play R 3 .white) 3 := by
      change (play R 3 .white 3).length < 2 * m; rw [play_len]; simp; omega
    refine ⟨3, he, ?_⟩
    by_cases hwin : HasFour (2 * m) (play (play R 3 .white) 3 .black) .black
    · exact Or.inl hwin
    refine Or.inr (Or.inr ⟨base_step2 hBR hw he hnw1 hwin,
      by rw [play_ne _ _ _ _ (by decide), play_ne _ _ _ _ (by decide)]; exact h0R,
      supp_cover hSR (by decide) hw,
      stone_play2_mono h14, stone_play2_mono h32, stone_play2_mono h34, ?_, ?_, ?_, ?_⟩)
    all_goals rw [play2_len]; simp; omega
  · -- w = 4: W_4(2) -> skip cover and play col 1 -> ROW4_FINISH!
    have he : Legal (2 * m) (play R 4 .white) 1 := by
      change (play R 4 .white 1).length < 2 * m; rw [play_ne _ _ _ _ (by decide)]; exact h1l
    refine ⟨1, he, ?_⟩
    by_cases hwin : HasFour (2 * m) (play (play R 4 .white) 1 .black) .black
    · exact Or.inl hwin
    have hBR' := base_step2 hBR hw he hnw1 hwin
    have hSR' : Supp (2 * m) (fun c r => (c = 3 ∧ r = 6) ∨ (c = 4 ∧ r = 3))
        (play (play R 4 .white) 1 .black) := by
      refine supp_step_diff (supp_mono (by intro c r _ h; exact Or.inl h) hSR)
        (by decide) (by decide) (by decide) hw (fun _ => Or.inr ⟨rfl, by omega⟩) ?_
      intro _; right; left
      have e : (R 4).length - 1 = 1 := by omega
      rw [e, hBR.b4_1]; decide
    refine Or.inr (Or.inl (small_b2_row4_finish hBR'
      (by rw [play_ne _ _ _ _ (by decide), play_ne _ _ _ _ (by decide)]; exact h0R)
      hSR' (stone_play2_mono h14) (stone_play2_mono h32) (stone_play2_mono h34)
      (by rw [play2_len]; simp; omega) (by rw [play2_len]; simp; omega)
      (by rw [play2_len]; simp; omega)))

/-- Branch `AFTER_3_4`: `|3| = 5` (`B_3(2), B_3(4)`), `|1| = 4`, `|4| = 2`, `Col0OK`, `Allow = False`. -/
private theorem small_b2_after_3_4 {m : Nat} {B : Board 5}
    (hB : Base m B) (h0 : Col0OK (B 0)) (hS : Supp (2 * m) (fun _ _ => False) B)
    (hb32 : stone (B 3) 2 = some .black) (hb34 : stone (B 3) 4 = some .black)
    (h1len : (B 1).length = 4) (h3len : (B 3).length = 5) (h4len : (B 4).length = 2) :
    Safe (2 * m) B := by
  have hm := hB.hm
  let Inv : Board 5 → Prop := fun R =>
    Base m R ∧ Col0OK (R 0) ∧ Supp (2 * m) (fun _ _ => False) R ∧
    stone (R 3) 2 = some .black ∧ stone (R 3) 4 = some .black ∧
    (R 1).length = 4 ∧ (R 3).length = 5 ∧ (R 4).length = 2
  refine safe_of_inv2_exit Inv (fun _ h => ⟨h.1.tm, h.1.nw⟩) ?_ B
    ⟨hB, h0, hS, hb32, hb34, h1len, h3len, h4len⟩
  intro R ⟨hBR, h0R, hSR, h32, h34, h1l, h3l, h4l⟩ w hw
  have hw2 : w ≠ 2 := by rintro rfl; change (R 2).length < 2 * m at hw; have := hBR.len2; omega
  have hnw1 : ¬ HasFour (2 * m) (play R w .white) .white := by
    refine no_white_G hw hBR.nw hBR.nb ((hSR w hw2).2.2 hw)
      (G := fun x y => cellAtInt (2 * m) (play R w .white) x y ≠ some .white) ?_ (fun _ _ h => h)
    intro d r hcell
    rcases base_exc_cases hBR hSR hcell with ⟨hd2, rfl⟩ | ⟨_, hf⟩
    · exact deadG_row0 hBR (col0_odd_ne_white h0R (r := 3) (by omega) (by decide))
        (Or.inr (cell_black (c := 3) (r := 2) (by omega) h32)) hd2
    · exact hf.elim
  refine ⟨hnw1, Or.inr ?_⟩
  rcases Grand.Cross.five w with rfl | rfl | rfl | rfl | rfl
  · -- w = 0: cover 0 (stays Inv!)
    have hw_lt : (R 0).length < 2 * m := hw
    have he : Legal (2 * m) (play R 0 .white) 0 := by
      change (play R 0 .white 0).length < 2 * m; rw [play_len]; simp; have := h0R.1; omega
    refine ⟨0, he, ?_⟩
    by_cases hwin : HasFour (2 * m) (play (play R 0 .white) 0 .black) .black
    · exact Or.inl hwin
    refine Or.inr (Or.inr ⟨base_step2 hBR hw he hnw1 hwin,
      by rw [play_eq, play_eq]; exact col0OK_cover h0R,
      supp_cover hSR (by decide) hw, stone_play2_mono h32, stone_play2_mono h34, ?_, ?_, ?_⟩)
    all_goals rw [play2_len]; simp; omega
  · -- w = 1: W_1(4) -> play B_3(5) -> ordinary_safe with Allow = {(1, 5)}!
    have he : Legal (2 * m) (play R 1 .white) 3 := by
      change (play R 1 .white 3).length < 2 * m; rw [play_ne _ _ _ _ (by decide)]; omega
    refine ⟨3, he, ?_⟩
    by_cases hwin : HasFour (2 * m) (play (play R 1 .white) 3 .black) .black
    · exact Or.inl hwin
    have hBR' := base_step2 hBR hw he hnw1 hwin
    have h35' : stone (play (play R 1 .white) 3 .black 3) 5 = some .black := by
      rw [play_eq, play_ne _ _ _ _ (by decide)]; exact stone_append_last_eq (by omega)
    have hSR' : Supp (2 * m) (fun c r => c = 1 ∧ r = 5) (play (play R 1 .white) 3 .black) := by
      refine supp_step_diff (supp_mono (fun _ _ _ h => h.elim) hSR)
        (by decide) (by decide) (by decide) hw (fun _ => ⟨rfl, by omega⟩) ?_
      intro _; right; left
      have e : (R 1).length - 1 = 3 := by omega
      rw [e, hBR.b1_3]; decide
    refine Or.inr (Or.inl (ordinary_safe hBR' hSR' (Or.inr ⟨h35', by simp⟩)
      (Or.inr (Or.inl (stone_play2_mono h32))) ?_))
    rintro c r _ ⟨rfl, rfl⟩
    exact deadG_col1_odd hBR' (by omega) (by decide) (Or.inl (cell_black (c := 3) (by omega) h35'))
  · exact absurd rfl hw2
  · -- w = 3: W_3(5) -> play B_1(4) -> ROW4_CHASE!
    have he : Legal (2 * m) (play R 3 .white) 1 := by
      change (play R 3 .white 1).length < 2 * m; rw [play_ne _ _ _ _ (by decide)]; omega
    refine ⟨1, he, ?_⟩
    by_cases hwin : HasFour (2 * m) (play (play R 3 .white) 1 .black) .black
    · exact Or.inl hwin
    have hBR' := base_step2 hBR hw he hnw1 hwin
    have hb14' : stone (play (play R 3 .white) 1 .black 1) 4 = some .black := by
      rw [play_eq, play_ne _ _ _ _ (by decide)]; exact stone_append_last_eq (by omega)
    have hSR' : Supp (2 * m) (fun c r => c = 3 ∧ r = 6) (play (play R 3 .white) 1 .black) := by
      refine supp_step_diff (supp_mono (fun _ _ _ h => h.elim) hSR)
        (by decide) (by decide) (by decide) hw (fun _ => ⟨rfl, by omega⟩) ?_
      intro _; right; left
      have e : (R 3).length - 1 = 4 := by omega
      rw [e, h34]; decide
    refine Or.inr (Or.inl (small_b2_row4_chase hBR'
      (by rw [play_ne _ _ _ _ (by decide), play_ne _ _ _ _ (by decide)]; exact h0R)
      hSR' hb14' (stone_play2_mono h32) (stone_play2_mono h34)
      (by rw [play2_len]; simp; omega) (by rw [play2_len]; simp; omega)
      (by rw [play2_len]; simp; omega) (by rw [play2_len]; simp; omega)))
  · -- w = 4: W_4(2) -> play B_3(5) -> ordinary_safe with Allow = {(4, 3)}!
    have he : Legal (2 * m) (play R 4 .white) 3 := by
      change (play R 4 .white 3).length < 2 * m; rw [play_ne _ _ _ _ (by decide)]; omega
    refine ⟨3, he, ?_⟩
    by_cases hwin : HasFour (2 * m) (play (play R 4 .white) 3 .black) .black
    · exact Or.inl hwin
    have hBR' := base_step2 hBR hw he hnw1 hwin
    have h35' : stone (play (play R 4 .white) 3 .black 3) 5 = some .black := by
      rw [play_eq, play_ne _ _ _ _ (by decide)]; exact stone_append_last_eq (by omega)
    have h32' := stone_play2_mono (w := 4) (e := 3) h32
    have h34' := stone_play2_mono (w := 4) (e := 3) h34
    have hSR' : Supp (2 * m) (fun c r => c = 4 ∧ r = 3) (play (play R 4 .white) 3 .black) := by
      refine supp_step_diff (supp_mono (fun _ _ _ h => h.elim) hSR)
        (by decide) (by decide) (by decide) hw (fun _ => ⟨rfl, by omega⟩) ?_
      intro _; right; left
      have e : (R 4).length - 1 = 1 := by omega
      rw [e, hBR.b4_1]; decide
    refine Or.inr (Or.inl (ordinary_safe hBR' hSR' (Or.inr ⟨h35', by simp⟩)
      (Or.inr (Or.inl h32')) ?_))
    rintro c r _ ⟨rfl, rfl⟩
    exact deadG_col4_odd hBR' (by omega) (by decide)
      (Or.inl (cell_black (c := 1) (by omega) hBR'.b1_3))
      (Or.inr (Or.inl (cell_black (c := 3) (by omega) h32')))
      (Or.inr (Or.inl (cell_black (c := 3) (by omega) h34')))

/-- **Main Theorem 1 (`SmallB2` Analytic Safety)**:
    For every `m ≥ 3` and `s ∈ {(0, 2, 1, 1), (1, 2, 1, 1)}`, Black avoids loss from `capped m s`. -/
theorem small_b2_safe {m : Nat} (hm : 3 ≤ m) {s : Seed}
    (h : s = ⟨0, 2, 1, 1⟩ ∨ s = ⟨1, 2, 1, 1⟩) :
    CanAvoidLoss (2 * m) .black (capped m s) := by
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
  have ha1 : s.a ≤ 1 := by rcases h with rfl | rfl <;> decide
  have hb2 : s.b = 2 := by rcases h with rfl | rfl <;> rfl
  have hc1 : s.c = 1 := by rcases h with rfl | rfl <;> rfl
  have hd1 : s.d = 1 := by rcases h with rfl | rfl <;> rfl
  have hval0 : Valid (2 * m) (capped m s) := by
    intro c
    rcases Grand.Cross.five c with rfl | rfl | rfl | rfl | rfl <;>
      simp [hlen0, hlen1, hlen2, hlen3, hlen4] <;> omega
  have htm0 : toMove (capped m s) = .black := by
    have htot : totalStones (capped m s) = 2 * (s.a + s.b + m + s.c + s.d) := by
      simp [totalStones, Fin.sum_univ_five, hlen0, hlen1, hlen2, hlen3, hlen4]; omega
    simp [toMove, htot]
  have hl3 : Legal (2 * m) (capped m s) 3 := by
    change (capped m s 3).length < 2 * m; omega
  apply safe_black_step htm0 hl3
  let B1 := play (capped m s) 3 .black
  have hnw1 : ¬ HasFour (2 * m) B1 .white :=
    fun hf => capped_no_white_four m s (hasFour_play_other (by decide) hf)
  by_cases hwin1 : HasFour (2 * m) B1 .black
  · exact fun k => safeFor_of_blackFour hnw1 hwin1 k
  have hB1 : Base m B1 := {
    hm := hm
    valid := play_valid hval0 hl3
    tm := toMove_play_black htm0 3
    nw := hnw1
    nb := hwin1
    len2 := by dsimp [B1]; rw [play_ne _ _ _ _ (by decide)]; exact hlen2
    col2 := by
      intro r hr; dsimp [B1]; rw [play_ne _ _ _ _ (by decide)]
      simpa using capped_stone m s 2 r (by rw [hlen2]; exact hr)
    b1_1 := by
      dsimp [B1]; rw [play_ne _ _ _ _ (by decide)]
      simpa using capped_side_stone m s 1 1 (by decide) (by omega)
    b1_3 := by
      dsimp [B1]; rw [play_ne _ _ _ _ (by decide)]
      simpa using capped_side_stone m s 1 3 (by decide) (by omega)
    b3_1 := by
      dsimp [B1]; rw [play_eq, stone_append_old (by omega)]
      simpa using capped_side_stone m s 3 1 (by decide) (by omega)
    b4_1 := by
      dsimp [B1]; rw [play_ne _ _ _ _ (by decide)]
      simpa using capped_side_stone m s 4 1 (by decide) (by omega)
    len1 := by dsimp [B1]; rw [play_ne _ _ _ _ (by decide)]; omega
    len3 := by dsimp [B1]; rw [play_len]; simp; omega
    len4 := by dsimp [B1]; rw [play_ne _ _ _ _ (by decide)]; omega
  }
  have h01 : Col0OK (B1 0) := by
    dsimp [B1]; rw [play_ne _ _ _ _ (by decide)]
    exact ⟨by omega, fun r hr => capped_side_stone m s 0 r (by decide) hr⟩
  have hS1 : Supp (2 * m) (fun _ _ => False) B1 := by
    intro c hc2
    by_cases hc3 : c = 3
    · subst hc3; exact suppCol_black (capped_suppCol m s _ 3 (by decide) (by omega))
    · exact suppCol_eq (play_ne _ _ _ _ hc3)
        (capped_suppCol m s _ c hc2 (by
          rcases Grand.Cross.five c with rfl | rfl | rfl | rfl | rfl <;>
            first | exact absurd rfl hc2 | exact absurd rfl hc3 | omega))
  have hb32 : stone (B1 3) 2 = some .black := by
    dsimp [B1]; rw [play_eq]; have e : (2 : Nat) = (capped m s 3).length := by omega
    rw [e, stone_append_last]
  -- Opening loop: pair col 0 until W plays 1, 3, or 4!
  let OpenInv : Board 5 → Prop := fun R =>
    Base m R ∧ Col0OK (R 0) ∧ Supp (2 * m) (fun _ _ => False) R ∧
    stone (R 3) 2 = some .black ∧ (R 1).length = 4 ∧ (R 3).length = 3 ∧ (R 4).length = 2
  refine safe_of_inv2_exit OpenInv (fun _ h => ⟨h.1.tm, h.1.nw⟩) ?_ B1
    ⟨hB1, h01, hS1, hb32,
      by dsimp [B1]; rw [play_ne _ _ _ _ (by decide)]; omega,
      by dsimp [B1]; rw [play_len]; simp; omega,
      by dsimp [B1]; rw [play_ne _ _ _ _ (by decide)]; omega⟩
  intro R ⟨hBR, h0R, hSR, h32, h1l, h3l, h4l⟩ w hw
  have hw2 : w ≠ 2 := by rintro rfl; change (R 2).length < 2 * m at hw; have := hBR.len2; omega
  have hnw : ¬ HasFour (2 * m) (play R w .white) .white := by
    refine no_white_G hw hBR.nw hBR.nb ((hSR w hw2).2.2 hw)
      (G := fun x y => cellAtInt (2 * m) (play R w .white) x y ≠ some .white) ?_ (fun _ _ h => h)
    intro d r hcell
    rcases base_exc_cases hBR hSR hcell with ⟨hd2, rfl⟩ | ⟨_, hf⟩
    · exact deadG_row0 hBR (col0_odd_ne_white h0R (r := 3) (by omega) (by decide))
        (Or.inr (cell_black (c := 3) (r := 2) (by omega) h32)) hd2
    · exact hf.elim
  refine ⟨hnw, Or.inr ?_⟩
  rcases Grand.Cross.five w with rfl | rfl | rfl | rfl | rfl
  · -- w = 0: cover 0 -> stays OpenInv!
    have hw_lt : (R 0).length < 2 * m := hw
    have he : Legal (2 * m) (play R 0 .white) 0 := by
      change (play R 0 .white 0).length < 2 * m; rw [play_len]; simp; have := h0R.1; omega
    refine ⟨0, he, ?_⟩
    by_cases hwin : HasFour (2 * m) (play (play R 0 .white) 0 .black) .black
    · exact Or.inl hwin
    refine Or.inr (Or.inr ⟨base_step2 hBR hw he hnw hwin,
      by rw [play_eq, play_eq]; exact col0OK_cover h0R,
      supp_cover hSR (by decide) hw, stone_play2_mono h32, ?_, ?_, ?_⟩)
    all_goals rw [play2_len]; simp; omega
  · -- w = 1: W_1(4) -> play B_3(3), forces W_3(4) against vertical 3 -> B_3(5) -> ordinary_safe!
    have he : Legal (2 * m) (play R 1 .white) 3 := by
      change (play R 1 .white 3).length < 2 * m; rw [play_ne _ _ _ _ (by decide)]; omega
    refine ⟨3, he, ?_⟩
    by_cases hwin : HasFour (2 * m) (play (play R 1 .white) 3 .black) .black
    · exact Or.inl hwin
    let R2 := play (play R 1 .white) 3 .black
    have hBR2 : Base m R2 := base_step2 hBR hw he hnw hwin
    have h0R2 : Col0OK (R2 0) := by
      dsimp [R2]; rw [play_ne _ _ _ _ (by decide), play_ne _ _ _ _ (by decide)]; exact h0R
    have h32_2 : stone (R2 3) 2 = some .black := stone_play2_mono h32
    have h33_2 : stone (R2 3) 3 = some .black := by
      dsimp [R2]; rw [play_eq, play_ne _ _ _ _ (by decide)]; exact stone_append_last_eq (by omega)
    have hSR2 : Supp (2 * m) (fun c r => c = 1 ∧ r = 5) R2 := by
      refine supp_step_diff (supp_mono (fun _ _ _ h => h.elim) hSR)
        (by decide) (by decide) (by decide) hw (fun _ => ⟨rfl, by omega⟩) ?_
      intro _; right; left
      have e : (R 1).length - 1 = 3 := by omega
      rw [e, hBR.b1_3]; decide
    have h3l2 : (R2 3).length = 4 := by dsimp [R2]; rw [play2_len]; simp; omega
    -- Next White move in R2: vertical 3 in col 3 forces W_3(4) -> B_3(5) -> ordinary_safe!
    refine Or.inr (Or.inl (safe_white_step2 hBR2.tm hBR2.nw ?_))
    intro w2 hw2'
    have hw2_ne2 : w2 ≠ 2 := by
      rintro rfl; change (R2 2).length < 2 * m at hw2'; have := hBR2.len2; omega
    have hnw2 : ¬ HasFour (2 * m) (play R2 w2 .white) .white := by
      refine no_white_G hw2' hBR2.nw hBR2.nb ((hSR2 w2 hw2_ne2).2.2 hw2')
        (G := fun x y => cellAtInt (2 * m) (play R2 w2 .white) x y ≠ some .white) ?_ (fun _ _ h => h)
      intro d r hcell
      rcases base_exc_cases hBR2 hSR2 hcell with ⟨hd2, rfl⟩ | ⟨_, rfl, rfl⟩
      · exact deadG_row0 hBR2 (col0_odd_ne_white h0R2 (r := 3) (by omega) (by decide))
          (Or.inr (cell_black (c := 3) (r := 2) (by omega) h32_2)) hd2
      · exact deadG_col1_odd hBR2 (by omega) (by decide)
          (Or.inr (cell_above_ne_white (c := 3) (Or.inl (by omega))))
    refine ⟨hnw2, Or.inr ?_⟩
    by_cases hw2_3 : w2 = 3
    · subst hw2_3
      have he2 : Legal (2 * m) (play R2 3 .white) 3 := by
        change (play R2 3 .white 3).length < 2 * m; rw [play_len]; simp; omega
      refine ⟨3, he2, ?_⟩
      by_cases hwin2 : HasFour (2 * m) (play (play R2 3 .white) 3 .black) .black
      · exact Or.inl hwin2
      have hBR3 := base_step2 hBR2 hw2' he2 hnw2 hwin2
      have hSR3 := supp_cover hSR2 (by decide) hw2'
      have h35_3 : stone (play (play R2 3 .white) 3 .black 3) 5 = some .black := by
        rw [play_eq, play_eq]; exact stone_append2_last_eq (by omega)
      refine Or.inr (ordinary_safe hBR3 hSR3 (Or.inr ⟨h35_3, by simp⟩)
        (Or.inr (Or.inl (stone_play2_mono h32_2))) ?_)
      rintro c r _ ⟨rfl, rfl⟩
      exact deadG_col1_odd hBR3 (by omega) (by decide)
        (Or.inl (cell_black (c := 3) (by omega) h35_3))
    · -- w2 ≠ 3 -> B_3(4) wins vertically!
      have he2 : Legal (2 * m) (play R2 w2 .white) 3 := by
        change (play R2 w2 .white 3).length < 2 * m; rw [play_ne _ _ _ _ (Ne.symm hw2_3)]; omega
      refine ⟨3, he2, Or.inl ?_⟩
      have hb34 : stone (play (play R2 w2 .white) 3 .black 3) 4 = some .black := by
        rw [play_eq, play_ne _ _ _ _ (Ne.symm hw2_3)]; exact stone_append_last_eq (by omega)
      exact win_vert (c := 3) (y := 1) (by omega)
        (stone_play2_mono hBR2.b3_1) (stone_play2_mono h32_2) (stone_play2_mono h33_2) hb34
  · exact absurd rfl hw2
  · -- w = 3: W_3(3) -> B_3(4) -> AFTER_3_4!
    have he : Legal (2 * m) (play R 3 .white) 3 := by
      change (play R 3 .white 3).length < 2 * m; rw [play_len]; simp; omega
    refine ⟨3, he, ?_⟩
    by_cases hwin : HasFour (2 * m) (play (play R 3 .white) 3 .black) .black
    · exact Or.inl hwin
    have hBR' := base_step2 hBR hw he hnw hwin
    have hb34 : stone (play (play R 3 .white) 3 .black 3) 4 = some .black := by
      rw [play_eq, play_eq]; exact stone_append2_last_eq (by omega)
    refine Or.inr (Or.inl (small_b2_after_3_4 hBR'
      (by rw [play_ne _ _ _ _ (by decide), play_ne _ _ _ _ (by decide)]; exact h0R)
      (supp_cover hSR (by decide) hw) (stone_play2_mono h32) hb34
      (by rw [play2_len]; simp; omega) (by rw [play2_len]; simp; omega)
      (by rw [play2_len]; simp; omega)))
  · -- w = 4: W_4(2) -> play B_3(3), forces W_3(4) -> B_3(5) -> WAIT_1_OR_4!
    have he : Legal (2 * m) (play R 4 .white) 3 := by
      change (play R 4 .white 3).length < 2 * m; rw [play_ne _ _ _ _ (by decide)]; omega
    refine ⟨3, he, ?_⟩
    by_cases hwin : HasFour (2 * m) (play (play R 4 .white) 3 .black) .black
    · exact Or.inl hwin
    let R2 := play (play R 4 .white) 3 .black
    have hBR2 : Base m R2 := base_step2 hBR hw he hnw hwin
    have h0R2 : Col0OK (R2 0) := by
      dsimp [R2]; rw [play_ne _ _ _ _ (by decide), play_ne _ _ _ _ (by decide)]; exact h0R
    have h32_2 : stone (R2 3) 2 = some .black := stone_play2_mono h32
    have h33_2 : stone (R2 3) 3 = some .black := by
      dsimp [R2]; rw [play_eq, play_ne _ _ _ _ (by decide)]; exact stone_append_last_eq (by omega)
    have hSR2 : Supp (2 * m) (fun c r => c = 4 ∧ r = 3) R2 := by
      refine supp_step_diff (supp_mono (fun _ _ _ h => h.elim) hSR)
        (by decide) (by decide) (by decide) hw (fun _ => ⟨rfl, by omega⟩) ?_
      intro _; right; left
      have e : (R 4).length - 1 = 1 := by omega
      rw [e, hBR.b4_1]; decide
    have h1l2 : (R2 1).length = 4 := by dsimp [R2]; rw [play2_len]; simp; omega
    have h3l2 : (R2 3).length = 4 := by dsimp [R2]; rw [play2_len]; simp; omega
    have h4l2 : (R2 4).length = 3 := by dsimp [R2]; rw [play2_len]; simp; omega
    refine Or.inr (Or.inl (safe_white_step2 hBR2.tm hBR2.nw ?_))
    intro w2 hw2'
    have hw2_ne2 : w2 ≠ 2 := by
      rintro rfl; change (R2 2).length < 2 * m at hw2'; have := hBR2.len2; omega
    have hnw2 : ¬ HasFour (2 * m) (play R2 w2 .white) .white := by
      refine no_white_G hw2' hBR2.nw hBR2.nb ((hSR2 w2 hw2_ne2).2.2 hw2')
        (G := fun x y => cellAtInt (2 * m) (play R2 w2 .white) x y ≠ some .white) ?_ (fun _ _ h => h)
      intro d r hcell
      rcases base_exc_cases hBR2 hSR2 hcell with ⟨hd2, rfl⟩ | ⟨_, rfl, rfl⟩
      · exact deadG_row0 hBR2 (col0_odd_ne_white h0R2 (r := 3) (by omega) (by decide))
          (Or.inr (cell_black (c := 3) (r := 2) (by omega) h32_2)) hd2
      · exact deadG_col4_odd hBR2 (by omega) (by decide)
          (Or.inl (cell_black (c := 1) (by omega) hBR2.b1_3))
          (Or.inr (Or.inl (cell_black (c := 3) (by omega) h32_2)))
          (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (cell_above_ne_white (c := 1) (Or.inl (by omega))))))))
    refine ⟨hnw2, Or.inr ?_⟩
    by_cases hw2_3 : w2 = 3
    · subst hw2_3
      have he2 : Legal (2 * m) (play R2 3 .white) 3 := by
        change (play R2 3 .white 3).length < 2 * m; rw [play_len]; simp; omega
      refine ⟨3, he2, ?_⟩
      by_cases hwin2 : HasFour (2 * m) (play (play R2 3 .white) 3 .black) .black
      · exact Or.inl hwin2
      have hBR3 : Base m (play (play R2 3 .white) 3 .black) := base_step2 hBR2 hw2' he2 hnw2 hwin2
      have hSR3 : Supp (2 * m) (fun c r => c = 4 ∧ r = 3) (play (play R2 3 .white) 3 .black) :=
        supp_cover hSR2 (by decide) hw2'
      have h35_3 : stone (play (play R2 3 .white) 3 .black 3) 5 = some .black := by
        rw [play_eq, play_eq]; exact stone_append2_last_eq (by omega)
      refine Or.inr (small_b2_wait_1_or_4 hBR3 hSR3 (stone_play2_mono h32_2) h35_3
        (by rw [play2_len, play2_len]; simp; omega)
        (by rw [play2_len, play2_len]; simp; omega)
        (by rw [play2_len, play2_len]; simp; have := h0R.1; omega)
        (by rw [play2_len, play2_len]; simp; omega))
    · have he2 : Legal (2 * m) (play R2 w2 .white) 3 := by
        change (play R2 w2 .white 3).length < 2 * m; rw [play_ne _ _ _ _ (Ne.symm hw2_3)]; omega
      refine ⟨3, he2, Or.inl ?_⟩
      have hb34 : stone (play (play R2 w2 .white) 3 .black 3) 4 = some .black := by
        rw [play_eq, play_ne _ _ _ _ (Ne.symm hw2_3)]; exact stone_append_last_eq (by omega)
      exact win_vert (c := 3) (y := 1) (by omega)
        (stone_play2_mono hBR2.b3_1) (stone_play2_mono h32_2) (stone_play2_mono h33_2) hb34

#print axioms small_b2_safe

/-! ## 5. Analytic proof of `bgtd_safe` (`GroupBGt`, all `m ≥ 4`) -/

/-- Monotone base facts for `GroupBGt` after opening `B_1(2b)`. -/
private structure BGtBase (m b : Nat) (B : Board 5) : Prop where
  base : Base m B
  hb3 : 3 ≤ b
  hbm : b < m
  col1_odd : ∀ r, r < 2 * b → r % 2 = 1 → stone (B 1) r = some .black
  b1_n : stone (B 1) (2 * b) = some .black

private theorem bgtBase_step2 {m b : Nat} {B : Board 5} (hBG : BGtBase m b B)
    {w e : Fin 5} (hw : Legal (2 * m) B w) (he : Legal (2 * m) (play B w .white) e)
    (hnw1 : ¬ HasFour (2 * m) (play B w .white) .white)
    (hnb2 : ¬ HasFour (2 * m) (play (play B w .white) e .black) .black) :
    BGtBase m b (play (play B w .white) e .black) := {
  base := base_step2 hBG.base hw he hnw1 hnb2
  hb3 := hBG.hb3
  hbm := hBG.hbm
  col1_odd := fun r hr hodd => stone_play2_mono (hBG.col1_odd r hr hodd)
  b1_n := stone_play2_mono hBG.b1_n
}

/-- Every even row `r ∈ [2b, |1|)` in column 1 is Black. -/
private def Col1EvenAbove (b : Nat) (L : List Player) : Prop :=
  ∀ r, 2 * b ≤ r → r < L.length → r % 2 = 0 → stone L r = some .black

private theorem col1EvenAbove_cover {b : Nat} {L : List Player}
    (h : Col1EvenAbove b L) (hodd : L.length % 2 = 1) :
    Col1EvenAbove b ((L ++ [.white]) ++ [.black]) := by
  intro r hge hlt hev
  simp only [List.length_append, List.length_singleton] at hlt
  by_cases hlt' : r < L.length
  · rw [stone_append2_old hlt']; exact h r hge hlt' hev
  · by_cases heq : r = L.length
    · omega
    · exact stone_append2_last_eq (by omega)

private theorem col1EvenAbove_white_full {m b : Nat} {L : List Player}
    (h : Col1EvenAbove b L) (hfull : L.length + 1 = 2 * m) :
    Col1EvenAbove b (L ++ [.white]) := by
  intro r hge hlt hev
  simp only [List.length_append, List.length_singleton] at hlt
  have hlt' : r < L.length := by omega
  rw [stone_append_old hlt']; exact h r hge hlt' hev

/-- Helper `PRESERVE_4_TO_N`: col 4 is sole odd (`< 2b`), col 0 is `Col0OK`, cols 1 & 3 are even,
    `D_R` is guarded, `¬ A 3 (2b)`, and all `A`-exceptions are dead under col 0 odd rows.
    Covers every move until `B_4(2b)` is placed, then wins or enters `common_col3_finish`. -/
private theorem bgtd_preserve_4_to_n {m b : Nat} {A : Fin 5 → Nat → Prop} {B : Board 5}
    (hBG : BGtBase m b B) (h0 : Col0OK (B 0)) (hS : Supp (2 * m) A B)
    (hDR : DRGuarded A B) (hna3 : ¬ A 3 (2 * b))
    (h1ev : (B 1).length % 2 = 0) (h3ev : (B 3).length % 2 = 0)
    (h4odd : (B 4).length % 2 = 1) (h4lt : (B 4).length < 2 * b)
    (hA : ∀ c r, c ≠ 2 → A c r →
      DeadG (2 * m) B (fun x y => x = 0 ∧ 0 ≤ y ∧ y < (2 * m : Int) ∧ y.toNat % 2 = 1) c r) :
    Safe (2 * m) B := by
  let G0 : Int → Int → Prop := fun x y => x = 0 ∧ 0 ≤ y ∧ y < (2 * m : Int) ∧ y.toNat % 2 = 1
  let Inv : Board 5 → Prop := fun R =>
    BGtBase m b R ∧ Col0OK (R 0) ∧ Supp (2 * m) A R ∧ DRGuarded A R ∧
    (R 1).length % 2 = 0 ∧ (R 3).length % 2 = 0 ∧
    (R 4).length % 2 = 1 ∧ (R 4).length < 2 * b ∧
    (∀ c r, c ≠ 2 → A c r → DeadG (2 * m) R G0 c r)
  have deadG0_mono : ∀ {R : Board 5} {w e c : Fin 5} {r : Nat},
      DeadG (2 * m) R G0 c r → DeadG (2 * m) (play (play R w .white) e .black) G0 c r := by
    intro R w e c r hd dy hdy i
    obtain ⟨j, hb | hg | ho⟩ := hd dy hdy i
    · exact ⟨j, Or.inl (cell_play_mono (cell_play_mono hb w .white) e .black)⟩
    · exact ⟨j, Or.inr (Or.inl hg)⟩
    · exact ⟨j, Or.inr (Or.inr ho)⟩
  refine safe_of_inv2_exit Inv (fun _ h => ⟨h.1.base.tm, h.1.base.nw⟩) ?_ B
    ⟨hBG, h0, hS, hDR, h1ev, h3ev, h4odd, h4lt, hA⟩
  intro R ⟨hBGR, h0R, hSR, hDRR, h1e, h3e, h4o, h4l, hAR⟩ w hw
  have hb3 := hBGR.hb3; have hbm := hBGR.hbm; have hm := hBGR.base.hm
  have hw2 : w ≠ 2 := by
    rintro rfl; change (R 2).length < 2 * m at hw; have := hBGR.base.len2; omega
  have hnw1 : ¬ HasFour (2 * m) (play R w .white) .white := by
    refine no_white_G hw hBGR.base.nw hBGR.base.nb ((hSR w hw2).2.2 hw)
      (G := fun x y => cellAtInt (2 * m) (play R w .white) x y ≠ some .white) ?_ (fun _ _ h => h)
    intro d r hcell
    rcases base_exc_cases hBGR.base hSR hcell with ⟨hd2, rfl⟩ | ⟨hd2, ha⟩
    · exact deadG_row0 hBGR.base (col0_odd_ne_white h0R (r := 3) (by omega) (by decide))
        (dr_dead hBGR.base hSR hDRR w) hd2
    · refine deadG_weaken ?_ (hAR d r hd2 ha)
      rintro x y ⟨rfl, hy0, hyH, hodd⟩
      have heq : (y.toNat : Int) = y := Int.toNat_of_nonneg hy0
      rw [← heq]
      exact col0_odd_ne_white h0R (r := y.toNat) (by omega) hodd
  refine ⟨hnw1, Or.inr ?_⟩
  have hwfill : (R w).length + 1 < 2 * m := by
    rcases Grand.Cross.five w with rfl | rfl | rfl | rfl | rfl
    · have := h0R.1; change (R 0).length < 2 * m at hw; omega
    · change (R 1).length < 2 * m at hw; omega
    · exact absurd rfl hw2
    · change (R 3).length < 2 * m at hw; omega
    · omega
  have he : Legal (2 * m) (play R w .white) w := by
    change (play R w .white w).length < 2 * m; rw [play_len]; simp; exact hwfill
  refine ⟨w, he, ?_⟩
  by_cases hwin : HasFour (2 * m) (play (play R w .white) w .black) .black
  · exact Or.inl hwin
  have hBGR' := bgtBase_step2 hBGR hw he hnw1 hwin
  have h0R' : Col0OK (play (play R w .white) w .black 0) := by
    by_cases hw0 : w = 0
    · subst hw0; rw [play_eq, play_eq]; exact col0OK_cover h0R
    · rw [play_ne _ _ _ _ (Ne.symm hw0), play_ne _ _ _ _ (Ne.symm hw0)]; exact h0R
  have hSR' := supp_cover hSR hw2 hw
  have hDRR' := drGuarded_mono (w := w) (e := w) hDRR
  have hAR' : ∀ c r, c ≠ 2 → A c r → DeadG (2 * m) (play (play R w .white) w .black) G0 c r :=
    fun c r hc ha => deadG0_mono (hAR c r hc ha)
  by_cases hreach : w = 4 ∧ (R 4).length = 2 * b - 1
  · obtain ⟨rfl, h4eq⟩ := hreach
    have hb4n : stone (play (play R 4 .white) 4 .black 4) (2 * b) = some .black := by
      rw [play_eq, play_eq]; exact stone_append2_last_eq (by omega)
    exact Or.inr (Or.inl (common_col3_finish hb3 hbm hna3 hBGR'.base h0R' hSR' hDRR'
      (hBGR'.col1_odd (2 * b - 3) (by omega) (by omega)) hBGR'.b1_n hb4n hAR'))
  · refine Or.inr (Or.inr ⟨hBGR', h0R', hSR', hDRR', ?_, ?_, ?_, ?_, hAR'⟩)
    · rw [play2_len]; split_ifs <;> omega
    · rw [play2_len]; split_ifs <;> omega
    · rw [play2_len]; split_ifs <;> omega
    · rw [play2_len]; split_ifs with h4w
      · subst h4w; omega
      · omega

/-- Helper `PRESERVE_3_TO_N`: `B_1(2b), B_4(2b)` present, col 3 is sole odd (`< 2b`),
    `|3| = 2b - 1 → B_3(2b - 2)`, col 0 is `Col0OK`, cols 1 & 4 are even, `D_R` guarded,
    and every `A`-exception is either `(4, 2b - 1)` or statically dead.
    Covers every move until `W_3(2b - 1) → B_3(2b)` wins horizontally! -/
private theorem bgtd_preserve_3_to_n {m b : Nat} {A : Fin 5 → Nat → Prop} {B : Board 5}
    (hBG : BGtBase m b B) (h0 : Col0OK (B 0)) (hS : Supp (2 * m) A B)
    (hDR : DRGuarded A B) (hb4n : stone (B 4) (2 * b) = some .black)
    (h1ev : (B 1).length % 2 = 0) (h4ev : (B 4).length % 2 = 0)
    (h3odd : (B 3).length % 2 = 1) (h3lt : (B 3).length < 2 * b)
    (h3nm2 : (B 3).length = 2 * b - 1 → stone (B 3) (2 * b - 2) = some .black)
    (hA : ∀ c r, c ≠ 2 → A c r →
      (c = 4 ∧ r = 2 * b - 1) ∨ DeadG (2 * m) B (fun _ _ => False) c r) :
    Safe (2 * m) B := by
  let Inv : Board 5 → Prop := fun R =>
    BGtBase m b R ∧ Col0OK (R 0) ∧ Supp (2 * m) A R ∧ DRGuarded A R ∧
    stone (R 4) (2 * b) = some .black ∧
    (R 1).length % 2 = 0 ∧ (R 4).length % 2 = 0 ∧
    (R 3).length % 2 = 1 ∧ (R 3).length < 2 * b ∧
    ((R 3).length = 2 * b - 1 → stone (R 3) (2 * b - 2) = some .black) ∧
    (∀ c r, c ≠ 2 → A c r → (c = 4 ∧ r = 2 * b - 1) ∨ DeadG (2 * m) R (fun _ _ => False) c r)
  refine safe_of_inv2_exit Inv (fun _ h => ⟨h.1.base.tm, h.1.base.nw⟩) ?_ B
    ⟨hBG, h0, hS, hDR, hb4n, h1ev, h4ev, h3odd, h3lt, h3nm2, hA⟩
  intro R ⟨hBGR, h0R, hSR, hDRR, h4n, h1e, h4e, h3o, h3l, h3m2, hAR⟩ w hw
  have hb3 := hBGR.hb3; have hbm := hBGR.hbm; have hm := hBGR.base.hm
  have hw2 : w ≠ 2 := by
    rintro rfl; change (R 2).length < 2 * m at hw; have := hBGR.base.len2; omega
  have hnw1 : ¬ HasFour (2 * m) (play R w .white) .white := by
    refine no_white_G hw hBGR.base.nw hBGR.base.nb ((hSR w hw2).2.2 hw)
      (G := fun x y => cellAtInt (2 * m) (play R w .white) x y ≠ some .white) ?_ (fun _ _ h => h)
    intro d r hcell
    rcases base_exc_cases hBGR.base hSR hcell with ⟨hd2, rfl⟩ | ⟨hd2, ha⟩
    · exact deadG_row0 hBGR.base (col0_odd_ne_white h0R (r := 3) (by omega) (by decide))
        (dr_dead hBGR.base hSR hDRR w) hd2
    · rcases hAR d r hd2 ha with ⟨rfl, rfl⟩ | hst
      · refine deadG_col4_odd hBGR.base (by omega) (by omega)
          (Or.inl (cell_black (H := 2 * m) (c := 1) (r := 2 * b - 1) (by omega)
            (hBGR.col1_odd (2 * b - 1) (by omega) (by omega)))) ?_
          (Or.inr (Or.inr (Or.inl (cell_above_ne_white (c := 3) (r := 2 * b - 1 + 1) (Or.inl (by omega))))))
        by_cases h3top : (R 3).length = 2 * b - 1
        · exact Or.inr (Or.inl (cell_black (H := 2 * m) (c := 3) (r := 2 * b - 1 - 1) (by omega)
            (by convert h3m2 h3top using 2; omega)))
        · exact Or.inr (Or.inr (Or.inl (cell_above_ne_white (c := 3) (r := 2 * b - 1 - 1)
            (Or.inl (by omega)))))
      · exact deadG_weaken (fun _ _ hf => hf.elim) hst
  refine ⟨hnw1, Or.inr ?_⟩
  have hwfill : (R w).length + 1 < 2 * m := by
    rcases Grand.Cross.five w with rfl | rfl | rfl | rfl | rfl
    · have := h0R.1; change (R 0).length < 2 * m at hw; omega
    · change (R 1).length < 2 * m at hw; omega
    · exact absurd rfl hw2
    · omega
    · change (R 4).length < 2 * m at hw; omega
  have he : Legal (2 * m) (play R w .white) w := by
    change (play R w .white w).length < 2 * m; rw [play_len]; simp; exact hwfill
  refine ⟨w, he, ?_⟩
  by_cases hreach : w = 3 ∧ (R 3).length = 2 * b - 1
  · obtain ⟨rfl, h3eq⟩ := hreach
    left
    have hb2n : stone (play (play R 3 .white) 3 .black 2) (2 * b) = some .black := by
      have := hBGR.base.col2 (2 * b) (by omega); rw [if_pos (by omega)] at this
      exact stone_play2_mono this
    have hb3n : stone (play (play R 3 .white) 3 .black 3) (2 * b) = some .black := by
      rw [play_eq, play_eq]; exact stone_append2_last_eq (by omega)
    exact win_horiz (x := 1) (r := 2 * b) (by omega) (stone_play2_mono hBGR.b1_n) hb2n hb3n
      (stone_play2_mono h4n)
  · by_cases hwin : HasFour (2 * m) (play (play R w .white) w .black) .black
    · exact Or.inl hwin
    refine Or.inr (Or.inr ⟨bgtBase_step2 hBGR hw he hnw1 hwin, ?_, supp_cover hSR hw2 hw,
      drGuarded_mono hDRR, stone_play2_mono h4n, ?_, ?_, ?_, ?_, ?_, ?_⟩)
    · by_cases hw0 : w = 0
      · subst hw0; rw [play_eq, play_eq]; exact col0OK_cover h0R
      · rw [play_ne _ _ _ _ (Ne.symm hw0), play_ne _ _ _ _ (Ne.symm hw0)]; exact h0R
    · rw [play2_len]; split_ifs <;> omega
    · rw [play2_len]; split_ifs <;> omega
    · rw [play2_len]; split_ifs <;> omega
    · rw [play2_len]; split_ifs with h3w
      · subst h3w; omega
      · omega
    · intro hlen'
      rw [play2_len] at hlen'
      by_cases hw3 : w = 3
      · subst hw3
        simp only [ite_true] at hlen'
        rw [play_eq, play_eq]; exact stone_append2_last_eq (by omega)
      · simp only [Ne.symm hw3, ite_false] at hlen'
        exact stone_play2_mono (h3m2 (by omega))
    · intro c r hc ha
      rcases hAR c r hc ha with h4 | hst
      · exact Or.inl h4
      · exact Or.inr (deadG_static_mono hst)

/-- Branch `SW_B4_DENY_DIAG` (`b ≥ 4`): `B_4(2b)` placed, col 4 odd `≥ 2b + 1`, `|3| ≤ 2b - 4` even,
    `Col0OK`, `Allow = {(4, 2b - 1)}`. Denies lower diagonal by switching col 3 to odd on `W_3` or col 4 full! -/
private theorem bgtd_sw_b4_deny_diag {m b : Nat} {B : Board 5}
    (hBG : BGtBase m b B) (hb4 : 4 ≤ b) (h0 : Col0OK (B 0))
    (hS : Supp (2 * m) (fun c r => c = 4 ∧ r = 2 * b - 1) B)
    (hb43 : stone (B 4) 3 = some .black) (hb4n : stone (B 4) (2 * b) = some .black)
    (h1ev : (B 1).length % 2 = 0) (h3ev : (B 3).length % 2 = 0) (h3le : (B 3).length ≤ 2 * b - 4)
    (h4odd : (B 4).length % 2 = 1) (h4ge : 2 * b + 1 ≤ (B 4).length) :
    Safe (2 * m) B := by
  let A : Fin 5 → Nat → Prop := fun c r => c = 4 ∧ r = 2 * b - 1
  let Inv : Board 5 → Prop := fun R =>
    BGtBase m b R ∧ Col0OK (R 0) ∧ Supp (2 * m) A R ∧
    stone (R 4) 3 = some .black ∧ stone (R 4) (2 * b) = some .black ∧
    (R 1).length % 2 = 0 ∧ (R 3).length % 2 = 0 ∧ (R 3).length ≤ 2 * b - 4 ∧
    (R 4).length % 2 = 1 ∧ 2 * b + 1 ≤ (R 4).length
  refine safe_of_inv2_exit Inv (fun _ h => ⟨h.1.base.tm, h.1.base.nw⟩) ?_ B
    ⟨hBG, h0, hS, hb43, hb4n, h1ev, h3ev, h3le, h4odd, h4ge⟩
  intro R ⟨hBGR, h0R, hSR, h43, h4n, h1e, h3e, h3l, h4o, h4g⟩ w hw
  have hb3 := hBGR.hb3; have hbm := hBGR.hbm; have hm := hBGR.base.hm
  have hw2 : w ≠ 2 := by
    rintro rfl; change (R 2).length < 2 * m at hw; have := hBGR.base.len2; omega
  have hnw1 : ¬ HasFour (2 * m) (play R w .white) .white := by
    refine no_white_G hw hBGR.base.nw hBGR.base.nb ((hSR w hw2).2.2 hw)
      (G := fun x y => cellAtInt (2 * m) (play R w .white) x y ≠ some .white) ?_ (fun _ _ h => h)
    intro d r hcell
    rcases base_exc_cases hBGR.base hSR hcell with ⟨hd2, rfl⟩ | ⟨_, rfl, rfl⟩
    · exact deadG_row0 hBGR.base (col0_odd_ne_white h0R (r := 3) (by omega) (by decide))
        (Or.inl (cell_black_ne_white (c := 4) (r := 3) (by omega) h43)) hd2
    · exact deadG_col4_odd hBGR.base (by omega) (by omega)
        (Or.inl (cell_black (H := 2 * m) (c := 1) (r := 2 * b - 1) (by omega)
          (hBGR.col1_odd (2 * b - 1) (by omega) (by omega))))
        (Or.inr (Or.inr (Or.inl (cell_above_ne_white (c := 3) (r := 2 * b - 1 - 1) (Or.inl (by omega))))))
        (Or.inr (Or.inr (Or.inl (cell_above_ne_white (c := 3) (r := 2 * b - 1 + 1) (Or.inl (by omega))))))
  refine ⟨hnw1, Or.inr ?_⟩
  rcases Grand.Cross.five w with rfl | rfl | rfl | rfl | rfl
  · -- w = 0: cover 0
    have hw_lt : (R 0).length < 2 * m := hw
    have he : Legal (2 * m) (play R 0 .white) 0 := by
      change (play R 0 .white 0).length < 2 * m; rw [play_len]; simp; have := h0R.1; omega
    refine ⟨0, he, ?_⟩
    by_cases hwin : HasFour (2 * m) (play (play R 0 .white) 0 .black) .black
    · exact Or.inl hwin
    refine Or.inr (Or.inr ⟨bgtBase_step2 hBGR hw he hnw1 hwin,
      by rw [play_eq, play_eq]; exact col0OK_cover h0R, supp_cover hSR (by decide) hw,
      stone_play2_mono h43, stone_play2_mono h4n, ?_, ?_, ?_, ?_, ?_⟩)
    all_goals rw [play2_len]; simp; omega
  · -- w = 1: cover 1
    have hw_lt : (R 1).length < 2 * m := hw
    have he : Legal (2 * m) (play R 1 .white) 1 := by
      change (play R 1 .white 1).length < 2 * m; rw [play_len]; simp; omega
    refine ⟨1, he, ?_⟩
    by_cases hwin : HasFour (2 * m) (play (play R 1 .white) 1 .black) .black
    · exact Or.inl hwin
    refine Or.inr (Or.inr ⟨bgtBase_step2 hBGR hw he hnw1 hwin,
      by rw [play_ne _ _ _ _ (by decide), play_ne _ _ _ _ (by decide)]; exact h0R,
      supp_cover hSR (by decide) hw,
      stone_play2_mono h43, stone_play2_mono h4n, ?_, ?_, ?_, ?_, ?_⟩)
    all_goals rw [play2_len]; simp; omega
  · exact absurd rfl hw2
  · -- w = 3: skip cover and play col 4 -> PRESERVE_3_TO_N!
    have h4lt2m : (R 4).length < 2 * m := by have := hBGR.base.valid 4; omega
    have he : Legal (2 * m) (play R 3 .white) 4 := by
      change (play R 3 .white 4).length < 2 * m; rw [play_ne _ _ _ _ (by decide)]; exact h4lt2m
    refine ⟨4, he, ?_⟩
    by_cases hwin : HasFour (2 * m) (play (play R 3 .white) 4 .black) .black
    · exact Or.inl hwin
    have hBGR' := bgtBase_step2 hBGR hw he hnw1 hwin
    let A' : Fin 5 → Nat → Prop := fun c r => (c = 4 ∧ r = 2 * b - 1) ∨ (c = 3 ∧ r = (R 3).length + 1)
    have hSR' : Supp (2 * m) A' (play (play R 3 .white) 4 .black) :=
      supp_step_diff (supp_mono (fun _ _ _ h => Or.inl h) hSR) (by decide) (by decide) (by decide) hw
        (fun _ => Or.inr ⟨rfl, rfl⟩)
        (fun _ => suppCol_top_ne_white (hSR 3 (by decide)) hw (by simp [A]))
    refine Or.inr (Or.inl (bgtd_preserve_3_to_n hBGR'
      (by rw [play_ne _ _ _ _ (by decide), play_ne _ _ _ _ (by decide)]; exact h0R)
      hSR' (Or.inl (stone_play2_mono h43)) (stone_play2_mono h4n)
      (by rw [play2_len]; simp; omega) (by rw [play2_len]; simp; omega)
      (by rw [play2_len]; simp; omega) (by rw [play2_len]; simp; omega)
      (by intro h; rw [play2_len] at h; simp at h; omega) ?_))
    rintro c r _ (h4 | ⟨rfl, rfl⟩)
    · exact Or.inl h4
    · right
      exact deadG_col3_odd hBGR'.base (by omega) (by omega)
        (Or.inl (cell_black (H := 2 * m) (c := 1) (r := (R 3).length + 1) (by omega)
          (hBGR'.col1_odd ((R 3).length + 1) (by omega) (by omega))))
  · -- w = 4: cover 4, or if col 4 fills, open col 3 -> PRESERVE_3_TO_N!
    by_cases hfull : (R 4).length + 1 = 2 * m
    · have he : Legal (2 * m) (play R 4 .white) 3 := by
        change (play R 4 .white 3).length < 2 * m; rw [play_ne _ _ _ _ (by decide)]; omega
      refine ⟨3, he, ?_⟩
      by_cases hwin : HasFour (2 * m) (play (play R 4 .white) 3 .black) .black
      · exact Or.inl hwin
      have hBGR' := bgtBase_step2 hBGR hw he hnw1 hwin
      have hSR' : Supp (2 * m) A (play (play R 4 .white) 3 .black) :=
        supp_step_diff hSR (by decide) (by decide) (by decide) hw
          (fun h => by omega) (fun h => by omega)
      refine Or.inr (Or.inl (bgtd_preserve_3_to_n hBGR'
        (by rw [play_ne _ _ _ _ (by decide), play_ne _ _ _ _ (by decide)]; exact h0R)
        hSR' (Or.inl (stone_play2_mono h43)) (stone_play2_mono h4n)
        (by rw [play2_len]; simp; omega) (by rw [play2_len]; simp; omega)
        (by rw [play2_len]; simp; omega) (by rw [play2_len]; simp; omega)
        (by intro h; rw [play2_len] at h; simp at h; omega)
        (fun c r _ ha => Or.inl ha)))
    · have hw_lt : (R 4).length < 2 * m := hw
      have he : Legal (2 * m) (play R 4 .white) 4 := by
        change (play R 4 .white 4).length < 2 * m; rw [play_len]; simp; omega
      refine ⟨4, he, ?_⟩
      by_cases hwin : HasFour (2 * m) (play (play R 4 .white) 4 .black) .black
      · exact Or.inl hwin
      refine Or.inr (Or.inr ⟨bgtBase_step2 hBGR hw he hnw1 hwin,
        by rw [play_ne _ _ _ _ (by decide), play_ne _ _ _ _ (by decide)]; exact h0R,
        supp_cover hSR (by decide) hw,
        stone_play2_mono h43, stone_play2_mono h4n, ?_, ?_, ?_, ?_, ?_⟩)
      all_goals rw [play2_len]; simp; omega

/-- Branch `SW_B4_PRESERVE_3_ORD`: `B_0(3), B_4(3), B_3(2b - 2)` present, `|3| = 2b - 1` sole odd,
    `Allow = {(4, 2b - 1), (4, 2b)}`. Covers until `B_3(2b)` -> `ordinary_safe`! -/
private theorem bgtd_sw_b4_preserve_3_ord {m b : Nat} {B : Board 5}
    (hBG : BGtBase m b B)
    (hS : Supp (2 * m) (fun c r => c = 4 ∧ (r = 2 * b - 1 ∨ r = 2 * b)) B)
    (hb03 : stone (B 0) 3 = some .black) (hb43 : stone (B 4) 3 = some .black)
    (hb3m2 : stone (B 3) (2 * b - 2) = some .black)
    (h0ev : (B 0).length % 2 = 0) (h1ev : (B 1).length % 2 = 0)
    (h3len : (B 3).length = 2 * b - 1) (h4ev : (B 4).length % 2 = 0) :
    Safe (2 * m) B := by
  let A : Fin 5 → Nat → Prop := fun c r => c = 4 ∧ (r = 2 * b - 1 ∨ r = 2 * b)
  let Inv : Board 5 → Prop := fun R =>
    BGtBase m b R ∧ Supp (2 * m) A R ∧
    stone (R 0) 3 = some .black ∧ stone (R 4) 3 = some .black ∧
    stone (R 3) (2 * b - 2) = some .black ∧
    (R 0).length % 2 = 0 ∧ (R 1).length % 2 = 0 ∧
    (R 3).length = 2 * b - 1 ∧ (R 4).length % 2 = 0
  refine safe_of_inv2_exit Inv (fun _ h => ⟨h.1.base.tm, h.1.base.nw⟩) ?_ B
    ⟨hBG, hS, hb03, hb43, hb3m2, h0ev, h1ev, h3len, h4ev⟩
  intro R ⟨hBGR, hSR, h03, h43, h3m2, h0e, h1e, h3l, h4e⟩ w hw
  have hb3 := hBGR.hb3; have hbm := hBGR.hbm; have hm := hBGR.base.hm
  have hw2 : w ≠ 2 := by
    rintro rfl; change (R 2).length < 2 * m at hw; have := hBGR.base.len2; omega
  have hnw1 : ¬ HasFour (2 * m) (play R w .white) .white := by
    refine no_white_G hw hBGR.base.nw hBGR.base.nb ((hSR w hw2).2.2 hw)
      (G := fun x y => cellAtInt (2 * m) (play R w .white) x y ≠ some .white) ?_ (fun _ _ h => h)
    intro d r hcell
    rcases base_exc_cases hBGR.base hSR hcell with ⟨hd2, rfl⟩ | ⟨_, rfl, rfl | rfl⟩
    · exact deadG_row0 hBGR.base (cell_black_ne_white (c := 0) (r := 3) (by omega) h03)
        (Or.inl (cell_black_ne_white (c := 4) (r := 3) (by omega) h43)) hd2
    · exact deadG_col4_odd hBGR.base (by omega) (by omega)
        (Or.inl (cell_black (H := 2 * m) (c := 1) (r := 2 * b - 1) (by omega)
          (hBGR.col1_odd (2 * b - 1) (by omega) (by omega))))
        (Or.inr (Or.inl (cell_black (H := 2 * m) (c := 3) (r := 2 * b - 1 - 1) (by omega)
          (by convert h3m2 using 2; omega))))
        (Or.inr (Or.inr (Or.inl (cell_above_ne_white (c := 3) (r := 2 * b - 1 + 1) (Or.inl (by omega))))))
    · exact deadG_outer_even hBGR.base (Or.inr rfl) (by omega) (by omega)
  refine ⟨hnw1, Or.inr ?_⟩
  have hwfill : (R w).length + 1 < 2 * m := by
    rcases Grand.Cross.five w with rfl | rfl | rfl | rfl | rfl <;>
      (change (R _).length < 2 * m at hw; omega)
  have he : Legal (2 * m) (play R w .white) w := by
    change (play R w .white w).length < 2 * m; rw [play_len]; simp; exact hwfill
  refine ⟨w, he, ?_⟩
  by_cases hwin : HasFour (2 * m) (play (play R w .white) w .black) .black
  · exact Or.inl hwin
  have hBGR' := bgtBase_step2 hBGR hw he hnw1 hwin
  have hSR' := supp_cover hSR hw2 hw
  have h03' := stone_play2_mono (w := w) (e := w) h03
  have h43' := stone_play2_mono (w := w) (e := w) h43
  have h3m2' := stone_play2_mono (w := w) (e := w) h3m2
  by_cases hw3 : w = 3
  · subst hw3
    have hb3n : stone (play (play R 3 .white) 3 .black 3) (2 * b) = some .black := by
      rw [play_eq, play_eq]; exact stone_append2_last_eq (by omega)
    refine Or.inr (Or.inl (ordinary_safe hBGR'.base hSR' (Or.inl h03') (Or.inl h43') ?_))
    rintro c r _ ⟨rfl, rfl | rfl⟩
    · exact deadG_col4_odd hBGR'.base (by omega) (by omega)
        (Or.inl (cell_black (H := 2 * m) (c := 1) (r := 2 * b - 1) (by omega)
          (hBGR'.col1_odd (2 * b - 1) (by omega) (by omega))))
        (Or.inr (Or.inl (cell_black (H := 2 * m) (c := 3) (r := 2 * b - 1 - 1) (by omega)
          (by convert h3m2' using 2; omega))))
        (Or.inr (Or.inl (cell_black (H := 2 * m) (c := 3) (r := 2 * b - 1 + 1) (by omega)
          (by convert hb3n using 2; omega))))
    · exact deadG_outer_even hBGR'.base (Or.inr rfl) (by omega) (by omega)
  · refine Or.inr (Or.inr ⟨hBGR', hSR', h03', h43', h3m2', ?_, ?_, ?_, ?_⟩)
    · rw [play2_len]; split_ifs <;> omega
    · rw [play2_len]; split_ifs <;> omega
    · rw [play2_len]; simp [Ne.symm hw3, h3l]
    · rw [play2_len]; split_ifs <;> omega

/-- Branch `SW_B4_WAIT` (`b ≥ 4`): `|4| = 2b - 1` sole odd, `|3| ≤ 2b - 2` even with all odd rows Black,
    `Col0OK`, `B_4(3)` and `B_4(2b - 3)` present, `Allow = {(4, 2b - 1)}`. -/
private theorem bgtd_sw_b4_wait {m b : Nat} {B : Board 5}
    (hBG : BGtBase m b B) (hb4 : 4 ≤ b) (h0 : Col0OK (B 0))
    (hS : Supp (2 * m) (fun c r => c = 4 ∧ r = 2 * b - 1) B)
    (hb43 : stone (B 4) 3 = some .black) (hb4m3 : stone (B 4) (2 * b - 3) = some .black)
    (h1ev : (B 1).length % 2 = 0)
    (h3ev : (B 3).length % 2 = 0) (h3le : (B 3).length ≤ 2 * b - 2)
    (h3odd : ∀ r, r < (B 3).length → r % 2 = 1 → stone (B 3) r = some .black)
    (h4len : (B 4).length = 2 * b - 1) :
    Safe (2 * m) B := by
  let A : Fin 5 → Nat → Prop := fun c r => c = 4 ∧ r = 2 * b - 1
  let Inv : Board 5 → Prop := fun R =>
    BGtBase m b R ∧ Col0OK (R 0) ∧ Supp (2 * m) A R ∧
    stone (R 4) 3 = some .black ∧ stone (R 4) (2 * b - 3) = some .black ∧
    (R 1).length % 2 = 0 ∧ (R 3).length % 2 = 0 ∧ (R 3).length ≤ 2 * b - 2 ∧
    (∀ r, r < (R 3).length → r % 2 = 1 → stone (R 3) r = some .black) ∧
    (R 4).length = 2 * b - 1
  refine safe_of_inv2_exit Inv (fun _ h => ⟨h.1.base.tm, h.1.base.nw⟩) ?_ B
    ⟨hBG, h0, hS, hb43, hb4m3, h1ev, h3ev, h3le, h3odd, h4len⟩
  intro R ⟨hBGR, h0R, hSR, h43, h4m3, h1e, h3e, h3l, h3o, h4l⟩ w hw
  have hb3 := hBGR.hb3; have hbm := hBGR.hbm; have hm := hBGR.base.hm
  have hw2 : w ≠ 2 := by
    rintro rfl; change (R 2).length < 2 * m at hw; have := hBGR.base.len2; omega
  have hnw1 : ¬ HasFour (2 * m) (play R w .white) .white := by
    refine no_white_G hw hBGR.base.nw hBGR.base.nb ((hSR w hw2).2.2 hw)
      (G := fun x y => cellAtInt (2 * m) (play R w .white) x y ≠ some .white) ?_ (fun _ _ h => h)
    intro d r hcell
    rcases base_exc_cases hBGR.base hSR hcell with ⟨hd2, rfl⟩ | ⟨_, rfl, rfl⟩
    · exact deadG_row0 hBGR.base (col0_odd_ne_white h0R (r := 3) (by omega) (by decide))
        (Or.inl (cell_black_ne_white (c := 4) (r := 3) (by omega) h43)) hd2
    · refine deadG_col4_odd hBGR.base (by omega) (by omega)
        (Or.inl (cell_black (H := 2 * m) (c := 1) (r := 2 * b - 1) (by omega)
          (hBGR.col1_odd (2 * b - 1) (by omega) (by omega)))) ?_
        (Or.inr (Or.inr (Or.inl (cell_above_ne_white (c := 3) (r := 2 * b - 1 + 1) (Or.inl (by omega))))))
      by_cases hw3 : w = 3
      · subst hw3
        exact Or.inr (Or.inr (Or.inr (cell_above_ne_white (c := 4) (r := 2 * b - 1)
          (Or.inr ⟨by decide, by omega⟩))))
      · exact Or.inr (Or.inr (Or.inl (cell_above_ne_white (c := 3) (r := 2 * b - 1 - 1)
          (Or.inr ⟨Ne.symm hw3, by omega⟩))))
  refine ⟨hnw1, Or.inr ?_⟩
  rcases Grand.Cross.five w with rfl | rfl | rfl | rfl | rfl
  · -- w = 0: cover 0
    have hw_lt : (R 0).length < 2 * m := hw
    have he : Legal (2 * m) (play R 0 .white) 0 := by
      change (play R 0 .white 0).length < 2 * m; rw [play_len]; simp; have := h0R.1; omega
    refine ⟨0, he, ?_⟩
    by_cases hwin : HasFour (2 * m) (play (play R 0 .white) 0 .black) .black
    · exact Or.inl hwin
    refine Or.inr (Or.inr ⟨bgtBase_step2 hBGR hw he hnw1 hwin,
      by rw [play_eq, play_eq]; exact col0OK_cover h0R, supp_cover hSR (by decide) hw,
      stone_play2_mono h43, stone_play2_mono h4m3,
      by rw [play2_len]; simp; omega, by rw [play2_len]; simp; omega, by rw [play2_len]; simp; omega,
      fun r hr ho => by
        rw [play_ne _ _ _ _ (by decide), play_ne _ _ _ _ (by decide)] at hr ⊢
        exact h3o r hr ho,
      by rw [play2_len]; simp; omega⟩)
  · -- w = 1: cover 1
    have hw_lt : (R 1).length < 2 * m := hw
    have he : Legal (2 * m) (play R 1 .white) 1 := by
      change (play R 1 .white 1).length < 2 * m; rw [play_len]; simp; omega
    refine ⟨1, he, ?_⟩
    by_cases hwin : HasFour (2 * m) (play (play R 1 .white) 1 .black) .black
    · exact Or.inl hwin
    refine Or.inr (Or.inr ⟨bgtBase_step2 hBGR hw he hnw1 hwin,
      by rw [play_ne _ _ _ _ (by decide), play_ne _ _ _ _ (by decide)]; exact h0R,
      supp_cover hSR (by decide) hw,
      stone_play2_mono h43, stone_play2_mono h4m3,
      by rw [play2_len]; simp; omega, by rw [play2_len]; simp; omega, by rw [play2_len]; simp; omega,
      fun r hr ho => by
        rw [play_ne _ _ _ _ (by decide), play_ne _ _ _ _ (by decide)] at hr ⊢
        exact h3o r hr ho,
      by rw [play2_len]; simp; omega⟩)
  · exact absurd rfl hw2
  · -- w = 3: if |3| < 2b - 2 cover 3; if |3| = 2b - 2 win on col 0 or play B_4(2b - 1) -> ordinary_safe!
    by_cases h3lt : (R 3).length < 2 * b - 2
    · have he : Legal (2 * m) (play R 3 .white) 3 := by
        change (play R 3 .white 3).length < 2 * m; rw [play_len]; simp; omega
      refine ⟨3, he, ?_⟩
      by_cases hwin : HasFour (2 * m) (play (play R 3 .white) 3 .black) .black
      · exact Or.inl hwin
      refine Or.inr (Or.inr ⟨bgtBase_step2 hBGR hw he hnw1 hwin,
        by rw [play_ne _ _ _ _ (by decide), play_ne _ _ _ _ (by decide)]; exact h0R,
        supp_cover hSR (by decide) hw,
        stone_play2_mono h43, stone_play2_mono h4m3,
        by rw [play2_len]; simp; omega, by rw [play2_len]; simp; omega, by rw [play2_len]; simp; omega,
        ?_, by rw [play2_len]; simp; omega⟩)
      intro r hr ho
      rw [play_eq, play_eq] at hr ⊢
      simp only [List.length_append, List.length_singleton] at hr
      by_cases hr' : r < (R 3).length
      · rw [stone_append2_old hr']; exact h3o r hr' ho
      · exact stone_append2_last_eq (by omega)
    · -- |3| = 2b - 2 ≥ 6, so B_3(3) and B_3(5) are present!
      have h3eq : (R 3).length = 2 * b - 2 := by omega
      have hb33 : stone (R 3) 3 = some .black := h3o 3 (by omega) (by decide)
      have hb35 : stone (R 3) 5 = some .black := h3o 5 (by omega) (by decide)
      by_cases h0_0 : (R 0).length = 0
      · have he : Legal (2 * m) (play R 3 .white) 0 := by
          change (play R 3 .white 0).length < 2 * m; rw [play_ne _ _ _ _ (by decide)]; omega
        refine ⟨0, he, Or.inl ?_⟩
        have hb00 : stone (play (play R 3 .white) 0 .black 0) 0 = some .black := by
          rw [play_eq, play_ne _ _ _ _ (by decide)]; exact stone_append_last_eq (by omega)
        have hb22 : stone (play (play R 3 .white) 0 .black 2) 2 = some .black := by
          have := hBGR.base.col2 2 (by omega); simpa using stone_play2_mono (w := 3) (e := 0) this
        exact win_diag_up (x := 0) (y := 0) (by omega) hb00 (stone_play2_mono hBGR.base.b1_1) hb22
          (stone_play2_mono hb33)
      · by_cases h0_2 : (R 0).length = 2
        · have he : Legal (2 * m) (play R 3 .white) 0 := by
            change (play R 3 .white 0).length < 2 * m; rw [play_ne _ _ _ _ (by decide)]; omega
          refine ⟨0, he, Or.inl ?_⟩
          have hb02 : stone (play (play R 3 .white) 0 .black 0) 2 = some .black := by
            rw [play_eq, play_ne _ _ _ _ (by decide)]; exact stone_append_last_eq (by omega)
          have hb24 : stone (play (play R 3 .white) 0 .black 2) 4 = some .black := by
            have := hBGR.base.col2 4 (by omega); simpa using stone_play2_mono (w := 3) (e := 0) this
          exact win_diag_up (x := 0) (y := 2) (by omega) hb02 (stone_play2_mono hBGR.base.b1_3) hb24
            (stone_play2_mono hb35)
        · -- |0| ≥ 4, so B_0(3) present! Play B_4(2b - 1), clearing (4, 2b - 1) -> ordinary_safe!
          have hb03 : stone (R 0) 3 = some .black := by
            have := h0R.1; exact col0OK_black h0R (r := 3) (by omega) (by decide)
          have he : Legal (2 * m) (play R 3 .white) 4 := by
            change (play R 3 .white 4).length < 2 * m; rw [play_ne _ _ _ _ (by decide)]; omega
          refine ⟨4, he, ?_⟩
          by_cases hwin : HasFour (2 * m) (play (play R 3 .white) 4 .black) .black
          · exact Or.inl hwin
          have hBGR' := bgtBase_step2 hBGR hw he hnw1 hwin
          let A' : Fin 5 → Nat → Prop := fun c r => c = 3 ∧ r = 2 * b - 1
          have hSR' : Supp (2 * m) A' (play (play R 3 .white) 4 .black) :=
            supp_step_diff_clear hSR (by decide) (by decide) (by decide) hw
              (fun c r _ hne ha => by simp [A] at ha; exact absurd ha.1 hne)
              (fun r hr ha => by simp [A] at ha; omega)
              (fun _ => ⟨rfl, by omega⟩)
              (fun _ => suppCol_top_ne_white (hSR 3 (by decide)) hw (by simp [A]))
          refine Or.inr (Or.inl (ordinary_safe hBGR'.base hSR'
            (Or.inl (stone_play2_mono hb03)) (Or.inl (stone_play2_mono h43)) ?_))
          rintro c r _ ⟨rfl, rfl⟩
          exact deadG_col3_odd hBGR'.base (by omega) (by omega)
            (Or.inl (cell_black (H := 2 * m) (c := 1) (r := 2 * b - 1) (by omega)
              (hBGR'.col1_odd (2 * b - 1) (by omega) (by omega))))
  · -- w = 4: W_4(2b - 1)!
    by_cases h3le4 : (R 3).length ≤ 2 * b - 4
    · -- Cover B_4(2b) -> SW_B4_DENY_DIAG!
      have he : Legal (2 * m) (play R 4 .white) 4 := by
        change (play R 4 .white 4).length < 2 * m; rw [play_len]; simp; omega
      refine ⟨4, he, ?_⟩
      by_cases hwin : HasFour (2 * m) (play (play R 4 .white) 4 .black) .black
      · exact Or.inl hwin
      have hBGR' := bgtBase_step2 hBGR hw he hnw1 hwin
      have hb4n : stone (play (play R 4 .white) 4 .black 4) (2 * b) = some .black := by
        rw [play_eq, play_eq]; exact stone_append2_last_eq (by omega)
      refine Or.inr (Or.inl (bgtd_sw_b4_deny_diag hBGR' hb4
        (by rw [play_ne _ _ _ _ (by decide), play_ne _ _ _ _ (by decide)]; exact h0R)
        (supp_cover hSR (by decide) hw) (stone_play2_mono h43) hb4n
        (by rw [play2_len]; simp; omega) (by rw [play2_len]; simp; omega)
        (by rw [play2_len]; simp; omega) (by rw [play2_len]; simp; omega)
        (by rw [play2_len]; simp; omega)))
    · -- |3| = 2b - 2 ≥ 6: win on col 0 or play B_3(2b - 2) -> SW_B4_PRESERVE_3_ORD!
      have h3eq : (R 3).length = 2 * b - 2 := by omega
      have hb33 : stone (R 3) 3 = some .black := h3o 3 (by omega) (by decide)
      have hb35 : stone (R 3) 5 = some .black := h3o 5 (by omega) (by decide)
      by_cases h0_0 : (R 0).length = 0
      · have he : Legal (2 * m) (play R 4 .white) 0 := by
          change (play R 4 .white 0).length < 2 * m; rw [play_ne _ _ _ _ (by decide)]; omega
        refine ⟨0, he, Or.inl ?_⟩
        have hb00 : stone (play (play R 4 .white) 0 .black 0) 0 = some .black := by
          rw [play_eq, play_ne _ _ _ _ (by decide)]; exact stone_append_last_eq (by omega)
        have hb22 : stone (play (play R 4 .white) 0 .black 2) 2 = some .black := by
          have := hBGR.base.col2 2 (by omega); simpa using stone_play2_mono (w := 4) (e := 0) this
        exact win_diag_up (x := 0) (y := 0) (by omega) hb00 (stone_play2_mono hBGR.base.b1_1) hb22
          (stone_play2_mono hb33)
      · by_cases h0_2 : (R 0).length = 2
        · have he : Legal (2 * m) (play R 4 .white) 0 := by
            change (play R 4 .white 0).length < 2 * m; rw [play_ne _ _ _ _ (by decide)]; omega
          refine ⟨0, he, Or.inl ?_⟩
          have hb02 : stone (play (play R 4 .white) 0 .black 0) 2 = some .black := by
            rw [play_eq, play_ne _ _ _ _ (by decide)]; exact stone_append_last_eq (by omega)
          have hb24 : stone (play (play R 4 .white) 0 .black 2) 4 = some .black := by
            have := hBGR.base.col2 4 (by omega); simpa using stone_play2_mono (w := 4) (e := 0) this
          exact win_diag_up (x := 0) (y := 2) (by omega) hb02 (stone_play2_mono hBGR.base.b1_3) hb24
            (stone_play2_mono hb35)
        · have hb03 : stone (R 0) 3 = some .black := by
            have := h0R.1; exact col0OK_black h0R (r := 3) (by omega) (by decide)
          have he : Legal (2 * m) (play R 4 .white) 3 := by
            change (play R 4 .white 3).length < 2 * m; rw [play_ne _ _ _ _ (by decide)]; omega
          refine ⟨3, he, ?_⟩
          by_cases hwin : HasFour (2 * m) (play (play R 4 .white) 3 .black) .black
          · exact Or.inl hwin
          have hBGR' := bgtBase_step2 hBGR hw he hnw1 hwin
          have hb3m2 : stone (play (play R 4 .white) 3 .black 3) (2 * b - 2) = some .black := by
            rw [play_eq, play_ne _ _ _ _ (by decide)]; exact stone_append_last_eq (by omega)
          have hSR' : Supp (2 * m) (fun c r => c = 4 ∧ (r = 2 * b - 1 ∨ r = 2 * b))
              (play (play R 4 .white) 3 .black) := by
            refine supp_step_diff (supp_mono (fun c r _ ⟨h1, h2⟩ => ⟨h1, Or.inl h2⟩) hSR)
              (by decide) (by decide) (by decide) hw (fun _ => ⟨rfl, Or.inr (by omega)⟩) ?_
            intro _; right; right
            have e : (R 4).length - 2 = 2 * b - 3 := by omega
            rw [e, h4m3]; decide
          refine Or.inr (Or.inl (bgtd_sw_b4_preserve_3_ord hBGR' hSR'
            (stone_play2_mono hb03) (stone_play2_mono h43) hb3m2
            (by rw [play2_len]; simp; have := h0R.1; omega)
            (by rw [play2_len]; simp; omega)
            (by rw [play2_len]; simp; omega)
            (by rw [play2_len]; simp; omega)))

/-! ### Switch for `b = 3` (`n = 6`) -/

private theorem sw_b3_force_nw {m : Nat} {R : Board 5} (hB : Base m R) (h0 : Col0OK (R 0))
    (hS : Supp (2 * m) (fun c r => c = 4 ∧ r = 7) R)
    (hb32 : stone (R 3) 2 = some .black)
    (hm4 : 4 ≤ m) (h3le : (R 3).length ≤ 6) (h4len : (R 4).length = 7)
    {w : Fin 5} (hw : Legal (2 * m) R w) :
    ¬ HasFour (2 * m) (play R w .white) .white := by
  have hw2 : w ≠ 2 := by
    rintro rfl; change (R 2).length < 2 * m at hw; have := hB.len2; omega
  refine no_white_G hw hB.nw hB.nb ((hS w hw2).2.2 hw)
    (G := fun x y => cellAtInt (2 * m) (play R w .white) x y ≠ some .white) ?_ (fun _ _ h => h)
  intro d r hcell
  rcases base_exc_cases hB hS hcell with ⟨hd2, rfl⟩ | ⟨_, rfl, rfl⟩
  · exact deadG_row0 hB (col0_odd_ne_white h0 (r := 3) (by omega) (by decide))
      (Or.inr (cell_black (H := 2 * m) (c := 3) (r := 2) (by omega) hb32)) hd2
  · refine deadG_col4_odd hB (by omega) (by decide)
      (Or.inr (Or.inr (Or.inr (cell_above_ne_white (c := 3) (r := 7) (Or.inl (by omega)))))) ?_
      (Or.inr (Or.inr (Or.inl (cell_above_ne_white (c := 3) (r := 8) (Or.inl (by omega))))))
    by_cases hw3 : w = 3
    · subst hw3
      exact Or.inr (Or.inr (Or.inr (cell_above_ne_white (c := 4) (r := 7)
        (Or.inr ⟨by decide, by omega⟩))))
    · exact Or.inr (Or.inr (Or.inl (cell_above_ne_white (c := 3) (r := 6)
        (Or.inr ⟨Ne.symm hw3, by omega⟩))))

private theorem bgtd_sw_b3_force0_4 {m : Nat} {B : Board 5}
    (hBG : BGtBase m 3 B) (h0 : Col0OK (B 0))
    (hS : Supp (2 * m) (fun c r => c = 4 ∧ r = 7) B)
    (hb32 : stone (B 3) 2 = some .black) (_hb35 : stone (B 3) 5 = some .black)
    (h0len : (B 0).length = 4) (h3len : (B 3).length = 6) (h4len : (B 4).length = 7) :
    Safe (2 * m) B := by
  have hm4 : 4 ≤ m := by have := hBG.hbm; omega
  refine safe_white_step2 hBG.base.tm hBG.base.nw ?_
  intro w hw
  have hnw := sw_b3_force_nw hBG.base h0 hS hb32 hm4 (by omega) h4len hw
  refine ⟨hnw, Or.inr ?_⟩
  by_cases hw0 : w = 0
  · subst hw0
    -- W_0(4) -> play B_4(7), clearing (4, 7) and leaving (0, 5) dead via B_1(5), B_1(6), B_3(2) -> ordinary_safe!
    have he : Legal (2 * m) (play B 0 .white) 4 := by
      change (play B 0 .white 4).length < 2 * m; rw [play_ne _ _ _ _ (by decide)]; omega
    refine ⟨4, he, ?_⟩
    by_cases hwin : HasFour (2 * m) (play (play B 0 .white) 4 .black) .black
    · exact Or.inl hwin
    have hBGR' := bgtBase_step2 hBG hw he hnw hwin
    have hb03 : stone (B 0) 3 = some .black := col0OK_black h0 (r := 3) (by omega) (by decide)
    have hSR' : Supp (2 * m) (fun c r => c = 0 ∧ r = 5) (play (play B 0 .white) 4 .black) :=
      supp_step_diff_clear hS (by decide) (by decide) (by decide) hw
        (fun c r _ hne ha => absurd ha.1 hne)
        (fun r hr ha => by omega)
        (fun _ => ⟨rfl, by omega⟩)
        (fun _ => suppCol_top_ne_white (hS 0 (by decide)) hw (by simp))
    refine Or.inr (ordinary_safe hBGR'.base hSR' (Or.inl (stone_play2_mono hb03))
      (Or.inr (Or.inl (stone_play2_mono hb32))) ?_)
    rintro c r _ ⟨rfl, rfl⟩
    exact deadG_col0_odd hBGR'.base (by omega) (by decide)
      (Or.inl (cell_black (H := 2 * m) (c := 1) (r := 5) (by omega)
        (hBGR'.col1_odd 5 (by decide) (by decide))))
      (Or.inr (Or.inl (cell_black (H := 2 * m) (c := 1) (r := 6) (by omega) hBGR'.b1_n)))
      (Or.inr (Or.inl (cell_black (H := 2 * m) (c := 3) (r := 2) (by omega) (stone_play2_mono hb32))))
  · -- w ≠ 0 -> B_0(4) wins via (0,4),(1,3),(2,2),(3,1)!
    have he : Legal (2 * m) (play B w .white) 0 := by
      change (play B w .white 0).length < 2 * m; rw [play_ne _ _ _ _ (Ne.symm hw0)]; omega
    refine ⟨0, he, Or.inl ?_⟩
    have hb04 : stone (play (play B w .white) 0 .black 0) 4 = some .black := by
      rw [play_eq, play_ne _ _ _ _ (Ne.symm hw0)]; exact stone_append_last_eq (by omega)
    have hb22 : stone (play (play B w .white) 0 .black 2) 2 = some .black := by
      have := hBG.base.col2 2 (by omega); simpa using stone_play2_mono (w := w) (e := 0) this
    exact win_diag_dn (x := 0) (y := 4) (by decide) (by omega) hb04
      (stone_play2_mono hBG.base.b1_3) hb22 (stone_play2_mono hBG.base.b3_1)

private theorem bgtd_sw_b3_force0_2 {m : Nat} {B : Board 5}
    (hBG : BGtBase m 3 B) (h0 : Col0OK (B 0))
    (hS : Supp (2 * m) (fun c r => c = 4 ∧ r = 7) B)
    (hb32 : stone (B 3) 2 = some .black) (hb35 : stone (B 3) 5 = some .black)
    (h0len : (B 0).length = 2) (h3len : (B 3).length = 6) (h4len : (B 4).length = 7) :
    Safe (2 * m) B := by
  have hm4 : 4 ≤ m := by have := hBG.hbm; omega
  refine safe_white_step2 hBG.base.tm hBG.base.nw ?_
  intro w hw
  have hnw := sw_b3_force_nw hBG.base h0 hS hb32 hm4 (by omega) h4len hw
  refine ⟨hnw, Or.inr ?_⟩
  by_cases hw0 : w = 0
  · subst hw0
    have he : Legal (2 * m) (play B 0 .white) 0 := by
      change (play B 0 .white 0).length < 2 * m; rw [play_len]; simp; omega
    refine ⟨0, he, ?_⟩
    by_cases hwin : HasFour (2 * m) (play (play B 0 .white) 0 .black) .black
    · exact Or.inl hwin
    refine Or.inr (bgtd_sw_b3_force0_4 (bgtBase_step2 hBG hw he hnw hwin)
      (by rw [play_eq, play_eq]; exact col0OK_cover h0)
      (supp_cover hS (by decide) hw) (stone_play2_mono hb32) (stone_play2_mono hb35)
      (by rw [play2_len]; simp; omega) (by rw [play2_len]; simp; omega)
      (by rw [play2_len]; simp; omega))
  · -- w ≠ 0 -> B_0(2) wins via (0,2),(1,3),(2,4),(3,5)!
    have he : Legal (2 * m) (play B w .white) 0 := by
      change (play B w .white 0).length < 2 * m; rw [play_ne _ _ _ _ (Ne.symm hw0)]; omega
    refine ⟨0, he, Or.inl ?_⟩
    have hb02 : stone (play (play B w .white) 0 .black 0) 2 = some .black := by
      rw [play_eq, play_ne _ _ _ _ (Ne.symm hw0)]; exact stone_append_last_eq (by omega)
    have hb24 : stone (play (play B w .white) 0 .black 2) 4 = some .black := by
      have := hBG.base.col2 4 (by omega); simpa using stone_play2_mono (w := w) (e := 0) this
    exact win_diag_up (x := 0) (y := 2) (by omega) hb02
      (stone_play2_mono hBG.base.b1_3) hb24 (stone_play2_mono hb35)

private theorem bgtd_sw_b3_force0_0 {m : Nat} {B : Board 5}
    (hBG : BGtBase m 3 B) (h0 : Col0OK (B 0))
    (hS : Supp (2 * m) (fun c r => c = 4 ∧ r = 7) B)
    (hb32 : stone (B 3) 2 = some .black) (hb33 : stone (B 3) 3 = some .black)
    (hb35 : stone (B 3) 5 = some .black)
    (h0len : (B 0).length = 0) (h3len : (B 3).length = 6) (h4len : (B 4).length = 7) :
    Safe (2 * m) B := by
  have hm4 : 4 ≤ m := by have := hBG.hbm; omega
  refine safe_white_step2 hBG.base.tm hBG.base.nw ?_
  intro w hw
  have hnw := sw_b3_force_nw hBG.base h0 hS hb32 hm4 (by omega) h4len hw
  refine ⟨hnw, Or.inr ?_⟩
  by_cases hw0 : w = 0
  · subst hw0
    have he : Legal (2 * m) (play B 0 .white) 0 := by
      change (play B 0 .white 0).length < 2 * m; rw [play_len]; simp; omega
    refine ⟨0, he, ?_⟩
    by_cases hwin : HasFour (2 * m) (play (play B 0 .white) 0 .black) .black
    · exact Or.inl hwin
    refine Or.inr (bgtd_sw_b3_force0_2 (bgtBase_step2 hBG hw he hnw hwin)
      (by rw [play_eq, play_eq]; exact col0OK_cover h0)
      (supp_cover hS (by decide) hw) (stone_play2_mono hb32) (stone_play2_mono hb35)
      (by rw [play2_len]; simp only [ite_true]; omega) (by rw [play2_len]; simp; omega)
      (by rw [play2_len]; simp; omega))
  · -- w ≠ 0 -> B_0(0) wins via (0,0),(1,1),(2,2),(3,3)!
    have he : Legal (2 * m) (play B w .white) 0 := by
      change (play B w .white 0).length < 2 * m; rw [play_ne _ _ _ _ (Ne.symm hw0)]; omega
    refine ⟨0, he, Or.inl ?_⟩
    have hb00 : stone (play (play B w .white) 0 .black 0) 0 = some .black := by
      rw [play_eq, play_ne _ _ _ _ (Ne.symm hw0)]; exact stone_append_last_eq (by omega)
    have hb22 : stone (play (play B w .white) 0 .black 2) 2 = some .black := by
      have := hBG.base.col2 2 (by omega); simpa using stone_play2_mono (w := w) (e := 0) this
    exact win_diag_up (x := 0) (y := 0) (by omega) hb00
      (stone_play2_mono hBG.base.b1_1) hb22 (stone_play2_mono hb33)

/-- Branch `SW_B3_EXC_WAIT` (`b = 3`): col 1 full, `|4| = 6` (`B_4(3), B_4(5)`), `|3| = 3` (`B_3(2)`),
    `Col0OK`, `Allow = False`. Exits to `ordinary_safe`, `common_col3_finish`, or 4-step col-0 force! -/
private theorem bgtd_sw_b3_exc_wait {m : Nat} {B : Board 5}
    (hBG : BGtBase m 3 B) (h0 : Col0OK (B 0)) (hS : Supp (2 * m) (fun _ _ => False) B)
    (hb32 : stone (B 3) 2 = some .black)
    (hb43 : stone (B 4) 3 = some .black) (hb45 : stone (B 4) 5 = some .black)
    (h1len : (B 1).length = 2 * m) (h3len : (B 3).length = 3) (h4len : (B 4).length = 6) :
    Safe (2 * m) B := by
  have hm4 : 4 ≤ m := by have := hBG.hbm; omega
  by_cases h0ge4 : 4 ≤ (B 0).length
  · exact ordinary_safe hBG.base hS (Or.inl (col0OK_black h0 (r := 3) (by omega) (by decide)))
      (Or.inl hb43) (fun _ _ _ h => h.elim)
  · let Inv : Board 5 → Prop := fun R =>
      BGtBase m 3 R ∧ Col0OK (R 0) ∧ (R 0).length ≤ 2 ∧ Supp (2 * m) (fun _ _ => False) R ∧
      stone (R 3) 2 = some .black ∧ stone (R 4) 3 = some .black ∧ stone (R 4) 5 = some .black ∧
      (R 1).length = 2 * m ∧ (R 3).length = 3 ∧ (R 4).length = 6
    have h0le2 : (B 0).length ≤ 2 := by have := h0.1; omega
    refine safe_of_inv2_exit Inv (fun _ h => ⟨h.1.base.tm, h.1.base.nw⟩) ?_ B
      ⟨hBG, h0, h0le2, hS, hb32, hb43, hb45, h1len, h3len, h4len⟩
    intro R ⟨hBGR, h0R, h0l, hSR, h32, h43, h45, h1l, h3l, h4l⟩ w hw
    have hw2 : w ≠ 2 := by
      rintro rfl; change (R 2).length < 2 * m at hw; have := hBGR.base.len2; omega
    have hw1 : w ≠ 1 := by
      rintro rfl; change (R 1).length < 2 * m at hw; omega
    have hnw1 : ¬ HasFour (2 * m) (play R w .white) .white := by
      refine no_white_G hw hBGR.base.nw hBGR.base.nb ((hSR w hw2).2.2 hw)
        (G := fun x y => cellAtInt (2 * m) (play R w .white) x y ≠ some .white) ?_ (fun _ _ h => h)
      intro d r hcell
      rcases base_exc_cases hBGR.base hSR hcell with ⟨hd2, rfl⟩ | ⟨_, hf⟩
      · exact deadG_row0 hBGR.base (col0_odd_ne_white h0R (r := 3) (by omega) (by decide))
          (Or.inl (cell_black_ne_white (c := 4) (r := 3) (by omega) h43)) hd2
      · exact hf.elim
    refine ⟨hnw1, Or.inr ?_⟩
    rcases Grand.Cross.five w with rfl | rfl | rfl | rfl | rfl
    · -- w = 0: cover 0 (if |0| = 2 -> B_0(3) -> ordinary_safe, else |0| = 0 -> stay Inv!)
      have he : Legal (2 * m) (play R 0 .white) 0 := by
        change (play R 0 .white 0).length < 2 * m; rw [play_len]; simp; omega
      refine ⟨0, he, ?_⟩
      by_cases hwin : HasFour (2 * m) (play (play R 0 .white) 0 .black) .black
      · exact Or.inl hwin
      have hBGR' := bgtBase_step2 hBGR hw he hnw1 hwin
      have h0R' : Col0OK (play (play R 0 .white) 0 .black 0) := by
        rw [play_eq, play_eq]; exact col0OK_cover h0R
      have hSR' := supp_cover hSR (by decide) hw
      by_cases h0_2 : (R 0).length = 2
      · have hb03' : stone (play (play R 0 .white) 0 .black 0) 3 = some .black := by
          rw [play_eq, play_eq]; exact stone_append2_last_eq (by omega)
        exact Or.inr (Or.inl (ordinary_safe hBGR'.base hSR' (Or.inl hb03')
          (Or.inl (stone_play2_mono h43)) (fun _ _ _ h => h.elim)))
      · refine Or.inr (Or.inr ⟨hBGR', h0R', ?_, hSR', stone_play2_mono h32,
          stone_play2_mono h43, stone_play2_mono h45, ?_, ?_, ?_⟩)
        · rw [play2_len]; simp only [ite_true]; have := h0R.1; omega
        all_goals rw [play2_len]; simp; omega
    · exact absurd rfl hw1
    · exact absurd rfl hw2
    · -- w = 3: W_3(3) -> play B_4(6) -> common_col3_finish with Allow = {(3, 4)}!
      have he : Legal (2 * m) (play R 3 .white) 4 := by
        change (play R 3 .white 4).length < 2 * m; rw [play_ne _ _ _ _ (by decide)]; omega
      refine ⟨4, he, ?_⟩
      by_cases hwin : HasFour (2 * m) (play (play R 3 .white) 4 .black) .black
      · exact Or.inl hwin
      have hBGR' := bgtBase_step2 hBGR hw he hnw1 hwin
      have hb46' : stone (play (play R 3 .white) 4 .black 4) 6 = some .black := by
        rw [play_eq, play_ne _ _ _ _ (by decide)]; exact stone_append_last_eq (by omega)
      have hSR' : Supp (2 * m) (fun c r => c = 3 ∧ r = 4) (play (play R 3 .white) 4 .black) :=
        supp_step_diff (supp_mono (fun _ _ _ h => h.elim) hSR) (by decide) (by decide) (by decide) hw
          (fun _ => ⟨rfl, by omega⟩)
          (fun _ => suppCol_top_ne_white (hSR 3 (by decide)) hw (by simp))
      refine Or.inr (Or.inl (common_col3_finish (b := 3) (by decide) hBGR'.hbm (by simp)
        hBGR'.base (by rw [play_ne _ _ _ _ (by decide), play_ne _ _ _ _ (by decide)]; exact h0R)
        hSR' (Or.inl (stone_play2_mono h43))
        (hBGR'.col1_odd 3 (by decide) (by decide)) hBGR'.b1_n hb46' ?_))
      rintro c r _ ⟨rfl, rfl⟩ dy hdy i
      have hdy' : dy = 0 ∨ dy = 1 ∨ dy = -1 := by simpa using hdy
      have h45' : stone (play (play R 3 .white) 4 .black 4) 5 = some .black := stone_play2_mono h45
      rcases four i with rfl | rfl | rfl | rfl
      · exact ⟨3, Or.inr (Or.inr (by omega))⟩
      · exact ⟨3, Or.inr (Or.inr (by omega))⟩
      · rcases hdy' with rfl | rfl | rfl
        · exact ⟨1, Or.inl (by convert base_col2_black hBGR'.base (r := 4) (by omega) (by decide) using 2 <;> omega)⟩
        · exact ⟨3, Or.inl (by convert cell_black (H := 2 * m) (c := 4) (r := 5) (by omega) h45' using 2 <;> omega)⟩
        · exact ⟨0, Or.inl (by convert cell_black (H := 2 * m) (c := 1) (r := 6) (by omega) hBGR'.b1_n using 2 <;> omega)⟩
      · rcases hdy' with rfl | rfl | rfl
        · exact ⟨2, Or.inl (by convert base_col2_black hBGR'.base (r := 4) (by omega) (by decide) using 2 <;> omega)⟩
        · exact ⟨0, Or.inr (Or.inl ⟨by omega, by omega, by omega, by decide⟩)⟩
        · exact ⟨1, Or.inl (by convert cell_black (H := 2 * m) (c := 1) (r := 6) (by omega) hBGR'.b1_n using 2 <;> omega)⟩
    · -- w = 4: W_4(6) -> play B_3(3), forces W_3(4) -> B_3(5) -> bgtd_sw_b3_force0_{0,2}!
      have he : Legal (2 * m) (play R 4 .white) 3 := by
        change (play R 4 .white 3).length < 2 * m; rw [play_ne _ _ _ _ (by decide)]; omega
      refine ⟨3, he, ?_⟩
      by_cases hwin : HasFour (2 * m) (play (play R 4 .white) 3 .black) .black
      · exact Or.inl hwin
      let R2 := play (play R 4 .white) 3 .black
      have hBGR2 : BGtBase m 3 R2 := bgtBase_step2 hBGR hw he hnw1 hwin
      have h0R2 : Col0OK (R2 0) := by
        dsimp [R2]; rw [play_ne _ _ _ _ (by decide), play_ne _ _ _ _ (by decide)]; exact h0R
      have hSR2 : Supp (2 * m) (fun c r => c = 4 ∧ r = 7) R2 :=
        supp_step_diff (supp_mono (fun _ _ _ h => h.elim) hSR) (by decide) (by decide) (by decide) hw
          (fun _ => ⟨rfl, by omega⟩)
          (fun _ => suppCol_top_ne_white (hSR 4 (by decide)) hw (by simp))
      have h32_2 : stone (R2 3) 2 = some .black := stone_play2_mono h32
      have h33_2 : stone (R2 3) 3 = some .black := by
        dsimp [R2]; rw [play_eq, play_ne _ _ _ _ (by decide)]; exact stone_append_last_eq (by omega)
      have h0l2 : (R2 0).length ≤ 2 := by dsimp [R2]; rw [play2_len]; simp; omega
      have h3l2 : (R2 3).length = 4 := by dsimp [R2]; rw [play2_len]; simp; omega
      have h4l2 : (R2 4).length = 7 := by dsimp [R2]; rw [play2_len]; simp; omega
      refine Or.inr (Or.inl (safe_white_step2 hBGR2.base.tm hBGR2.base.nw ?_))
      intro w2 hw2'
      have hnw2 := sw_b3_force_nw hBGR2.base h0R2 hSR2 h32_2 hm4 (by omega) h4l2 hw2'
      refine ⟨hnw2, Or.inr ?_⟩
      by_cases hw2_3 : w2 = 3
      · subst hw2_3
        have he2 : Legal (2 * m) (play R2 3 .white) 3 := by
          change (play R2 3 .white 3).length < 2 * m; rw [play_len]; simp; omega
        refine ⟨3, he2, ?_⟩
        by_cases hwin2 : HasFour (2 * m) (play (play R2 3 .white) 3 .black) .black
        · exact Or.inl hwin2
        have hBGR3 : BGtBase m 3 (play (play R2 3 .white) 3 .black) :=
          bgtBase_step2 hBGR2 hw2' he2 hnw2 hwin2
        have h0R3 : Col0OK (play (play R2 3 .white) 3 .black 0) := by
          rw [play_ne _ _ _ _ (by decide), play_ne _ _ _ _ (by decide)]; exact h0R2
        have hSR3 : Supp (2 * m) (fun c r => c = 4 ∧ r = 7) (play (play R2 3 .white) 3 .black) :=
          supp_cover hSR2 (by decide) hw2'
        have h35_3 : stone (play (play R2 3 .white) 3 .black 3) 5 = some .black := by
          rw [play_eq, play_eq]; exact stone_append2_last_eq (by omega)
        by_cases h0z : (R 0).length = 0
        · exact Or.inr (bgtd_sw_b3_force0_0 hBGR3 h0R3 hSR3 (stone_play2_mono h32_2)
            (stone_play2_mono h33_2) h35_3
            (by rw [play2_len, play2_len]; simp only [show (0 : Fin 5) ≠ 3 by decide,
                  show (0 : Fin 5) ≠ 4 by decide, ite_false]; omega)
            (by rw [play2_len, play2_len]; simp; omega)
            (by rw [play2_len, play2_len]; simp; omega))
        · exact Or.inr (bgtd_sw_b3_force0_2 hBGR3 h0R3 hSR3 (stone_play2_mono h32_2) h35_3
            (by rw [play2_len, play2_len]; simp; have := h0R.1; omega)
            (by rw [play2_len, play2_len]; simp; omega)
            (by rw [play2_len, play2_len]; simp; omega))
      · -- w2 ≠ 3 -> B_3(4) wins vertically!
        have he2 : Legal (2 * m) (play R2 w2 .white) 3 := by
          change (play R2 w2 .white 3).length < 2 * m; rw [play_ne _ _ _ _ (Ne.symm hw2_3)]; omega
        refine ⟨3, he2, Or.inl ?_⟩
        have hb34 : stone (play (play R2 w2 .white) 3 .black 3) 4 = some .black := by
          rw [play_eq, play_ne _ _ _ _ (Ne.symm hw2_3)]; exact stone_append_last_eq (by omega)
        exact win_vert (c := 3) (y := 1) (by omega)
          (stone_play2_mono hBGR2.base.b3_1) (stone_play2_mono h32_2)
          (stone_play2_mono h33_2) hb34

/-- Branch `SW_B3_PRESERVE3_3ODD` (`b = 3`): `B_4(6)` placed, cols `1, 3, 4` all odd with `|3| ∈ {3, 5}`,
    `Allow = {(4, 5)}`. Wins horizontally at `(3, 6)`, or hands off to `bgtd_preserve_3_to_n` if col 1 or 4 fills! -/
private theorem bgtd_sw_b3_preserve3_3odd {m : Nat} {B : Board 5}
    (hBG : BGtBase m 3 B) (h0 : Col0OK (B 0))
    (hS : Supp (2 * m) (fun c r => c = 4 ∧ r = 5) B)
    (hb43 : stone (B 4) 3 = some .black) (hb46 : stone (B 4) 6 = some .black)
    (h1odd : (B 1).length % 2 = 1) (h4odd : (B 4).length % 2 = 1)
    (h3odd : (B 3).length % 2 = 1) (h3le : (B 3).length ≤ 5)
    (h3_5 : (B 3).length = 5 → stone (B 3) 4 = some .black) :
    Safe (2 * m) B := by
  let A : Fin 5 → Nat → Prop := fun c r => c = 4 ∧ r = 5
  let Inv : Board 5 → Prop := fun R =>
    BGtBase m 3 R ∧ Col0OK (R 0) ∧ Supp (2 * m) A R ∧
    stone (R 4) 3 = some .black ∧ stone (R 4) 6 = some .black ∧
    (R 1).length % 2 = 1 ∧ (R 4).length % 2 = 1 ∧
    (R 3).length % 2 = 1 ∧ (R 3).length ≤ 5 ∧
    ((R 3).length = 5 → stone (R 3) 4 = some .black)
  refine safe_of_inv2_exit Inv (fun _ h => ⟨h.1.base.tm, h.1.base.nw⟩) ?_ B
    ⟨hBG, h0, hS, hb43, hb46, h1odd, h4odd, h3odd, h3le, h3_5⟩
  intro R ⟨hBGR, h0R, hSR, h43, h46, h1o, h4o, h3o, h3l, h35⟩ w hw
  have hm4 : 4 ≤ m := by have := hBGR.hbm; omega
  have hw2 : w ≠ 2 := by
    rintro rfl; change (R 2).length < 2 * m at hw; have := hBGR.base.len2; omega
  have hnw1 : ¬ HasFour (2 * m) (play R w .white) .white := by
    refine no_white_G hw hBGR.base.nw hBGR.base.nb ((hSR w hw2).2.2 hw)
      (G := fun x y => cellAtInt (2 * m) (play R w .white) x y ≠ some .white) ?_ (fun _ _ h => h)
    intro d r hcell
    rcases base_exc_cases hBGR.base hSR hcell with ⟨hd2, rfl⟩ | ⟨_, rfl, rfl⟩
    · exact deadG_row0 hBGR.base (col0_odd_ne_white h0R (r := 3) (by omega) (by decide))
        (Or.inl (cell_black_ne_white (c := 4) (r := 3) (by omega) h43)) hd2
    · refine deadG_col4_odd hBGR.base (by omega) (by decide)
        (Or.inl (cell_black (H := 2 * m) (c := 1) (r := 5) (by omega)
          (hBGR.col1_odd 5 (by decide) (by decide)))) ?_
        (Or.inr (Or.inr (Or.inl (cell_above_ne_white (c := 3) (r := 6) (Or.inl (by omega))))))
      by_cases h5 : (R 3).length = 5
      · exact Or.inr (Or.inl (cell_black (H := 2 * m) (c := 3) (r := 4) (by omega) (h35 h5)))
      · exact Or.inr (Or.inr (Or.inl (cell_above_ne_white (c := 3) (r := 4) (Or.inl (by omega)))))
  refine ⟨hnw1, Or.inr ?_⟩
  rcases Grand.Cross.five w with rfl | rfl | rfl | rfl | rfl
  · -- w = 0: cover 0
    have hw_lt : (R 0).length < 2 * m := hw
    have he : Legal (2 * m) (play R 0 .white) 0 := by
      change (play R 0 .white 0).length < 2 * m; rw [play_len]; simp; have := h0R.1; omega
    refine ⟨0, he, ?_⟩
    by_cases hwin : HasFour (2 * m) (play (play R 0 .white) 0 .black) .black
    · exact Or.inl hwin
    refine Or.inr (Or.inr ⟨bgtBase_step2 hBGR hw he hnw1 hwin,
      by rw [play_eq, play_eq]; exact col0OK_cover h0R, supp_cover hSR (by decide) hw,
      stone_play2_mono h43, stone_play2_mono h46,
      by rw [play2_len]; simp; omega, by rw [play2_len]; simp; omega,
      by rw [play2_len]; simp; omega, by rw [play2_len]; simp; omega,
      fun h => by rw [play2_len] at h; simp at h; exact stone_play2_mono (h35 h)⟩)
  · -- w = 1: cover 1, or if col 1 fills play col 4 -> PRESERVE_3_TO_N!
    by_cases hfull : (R 1).length + 1 = 2 * m
    · have h4lt : (R 4).length < 2 * m := by have := hBGR.base.valid 4; omega
      have he : Legal (2 * m) (play R 1 .white) 4 := by
        change (play R 1 .white 4).length < 2 * m; rw [play_ne _ _ _ _ (by decide)]; exact h4lt
      refine ⟨4, he, ?_⟩
      by_cases hwin : HasFour (2 * m) (play (play R 1 .white) 4 .black) .black
      · exact Or.inl hwin
      have hBGR' := bgtBase_step2 hBGR hw he hnw1 hwin
      have hSR' : Supp (2 * m) A (play (play R 1 .white) 4 .black) :=
        supp_step_diff hSR (by decide) (by decide) (by decide) hw
          (fun h => by omega) (fun h => by omega)
      refine Or.inr (Or.inl (bgtd_preserve_3_to_n hBGR'
        (by rw [play_ne _ _ _ _ (by decide), play_ne _ _ _ _ (by decide)]; exact h0R)
        hSR' (Or.inl (stone_play2_mono h43)) (stone_play2_mono h46)
        (by rw [play2_len]; simp; omega) (by rw [play2_len]; simp; omega)
        (by rw [play2_len]; simp; omega) (by rw [play2_len]; simp; omega)
        (fun h => by rw [play2_len] at h; simp at h; exact stone_play2_mono (h35 h))
        (fun c r _ ha => Or.inl ha)))
    · have hw_lt : (R 1).length < 2 * m := hw
      have he : Legal (2 * m) (play R 1 .white) 1 := by
        change (play R 1 .white 1).length < 2 * m; rw [play_len]; simp; omega
      refine ⟨1, he, ?_⟩
      by_cases hwin : HasFour (2 * m) (play (play R 1 .white) 1 .black) .black
      · exact Or.inl hwin
      refine Or.inr (Or.inr ⟨bgtBase_step2 hBGR hw he hnw1 hwin,
        by rw [play_ne _ _ _ _ (by decide), play_ne _ _ _ _ (by decide)]; exact h0R,
        supp_cover hSR (by decide) hw, stone_play2_mono h43, stone_play2_mono h46,
        by rw [play2_len]; simp; omega, by rw [play2_len]; simp; omega,
        by rw [play2_len]; simp; omega, by rw [play2_len]; simp; omega,
        fun h => by rw [play2_len] at h; simp at h; exact stone_play2_mono (h35 h)⟩)
  · exact absurd rfl hw2
  · -- w = 3: if |3| = 5 -> B_3(6) wins horizontally! Else |3| = 3 -> cover B_3(4), stay Inv!
    have he : Legal (2 * m) (play R 3 .white) 3 := by
      change (play R 3 .white 3).length < 2 * m; rw [play_len]; simp; omega
    refine ⟨3, he, ?_⟩
    by_cases h5 : (R 3).length = 5
    · left
      have hb26 : stone (play (play R 3 .white) 3 .black 2) 6 = some .black := by
        have := hBGR.base.col2 6 (by omega); simpa using stone_play2_mono (w := 3) (e := 3) this
      have hb36 : stone (play (play R 3 .white) 3 .black 3) 6 = some .black := by
        rw [play_eq, play_eq]; exact stone_append2_last_eq (by omega)
      exact win_horiz (x := 1) (r := 6) (by omega) (stone_play2_mono hBGR.b1_n) hb26 hb36
        (stone_play2_mono h46)
    · by_cases hwin : HasFour (2 * m) (play (play R 3 .white) 3 .black) .black
      · exact Or.inl hwin
      have h3_3 : (R 3).length = 3 := by have := hBGR.base.len3; omega
      refine Or.inr (Or.inr ⟨bgtBase_step2 hBGR hw he hnw1 hwin,
        by rw [play_ne _ _ _ _ (by decide), play_ne _ _ _ _ (by decide)]; exact h0R,
        supp_cover hSR (by decide) hw, stone_play2_mono h43, stone_play2_mono h46,
        by rw [play2_len]; simp; omega, by rw [play2_len]; simp; omega,
        by rw [play2_len]; simp; omega, by rw [play2_len]; simp; omega,
        fun _ => by rw [play_eq, play_eq]; exact stone_append2_last_eq (by omega)⟩)
  · -- w = 4: cover 4, or if col 4 fills play col 1 -> PRESERVE_3_TO_N!
    by_cases hfull : (R 4).length + 1 = 2 * m
    · have h1lt : (R 1).length < 2 * m := by have := hBGR.base.valid 1; omega
      have he : Legal (2 * m) (play R 4 .white) 1 := by
        change (play R 4 .white 1).length < 2 * m; rw [play_ne _ _ _ _ (by decide)]; exact h1lt
      refine ⟨1, he, ?_⟩
      by_cases hwin : HasFour (2 * m) (play (play R 4 .white) 1 .black) .black
      · exact Or.inl hwin
      have hBGR' := bgtBase_step2 hBGR hw he hnw1 hwin
      have hSR' : Supp (2 * m) A (play (play R 4 .white) 1 .black) :=
        supp_step_diff hSR (by decide) (by decide) (by decide) hw
          (fun h => by omega) (fun h => by omega)
      refine Or.inr (Or.inl (bgtd_preserve_3_to_n hBGR'
        (by rw [play_ne _ _ _ _ (by decide), play_ne _ _ _ _ (by decide)]; exact h0R)
        hSR' (Or.inl (stone_play2_mono h43)) (stone_play2_mono h46)
        (by rw [play2_len]; simp; omega) (by rw [play2_len]; simp; omega)
        (by rw [play2_len]; simp; omega) (by rw [play2_len]; simp; omega)
        (fun h => by rw [play2_len] at h; simp at h; exact stone_play2_mono (h35 h))
        (fun c r _ ha => Or.inl ha)))
    · have hw_lt : (R 4).length < 2 * m := hw
      have he : Legal (2 * m) (play R 4 .white) 4 := by
        change (play R 4 .white 4).length < 2 * m; rw [play_len]; simp; omega
      refine ⟨4, he, ?_⟩
      by_cases hwin : HasFour (2 * m) (play (play R 4 .white) 4 .black) .black
      · exact Or.inl hwin
      refine Or.inr (Or.inr ⟨bgtBase_step2 hBGR hw he hnw1 hwin,
        by rw [play_ne _ _ _ _ (by decide), play_ne _ _ _ _ (by decide)]; exact h0R,
        supp_cover hSR (by decide) hw, stone_play2_mono h43, stone_play2_mono h46,
        by rw [play2_len]; simp; omega, by rw [play2_len]; simp; omega,
        by rw [play2_len]; simp; omega, by rw [play2_len]; simp; omega,
        fun h => by rw [play2_len] at h; simp at h; exact stone_play2_mono (h35 h)⟩)

/-- Branch `SW_B3_3ODD` (`b = 3`): cols `1, 3, 4` all odd (`|4| = 5`), `Col0OK`, `Col1EvenAbove 3`,
    `Allow = {(4, 5)}`. -/
private theorem bgtd_sw_b3_3odd {m : Nat} {B : Board 5}
    (hBG : BGtBase m 3 B) (h0 : Col0OK (B 0)) (h1ab : Col1EvenAbove 3 (B 1))
    (hS : Supp (2 * m) (fun c r => c = 4 ∧ r = 5) B)
    (hb43 : stone (B 4) 3 = some .black)
    (h1odd : (B 1).length % 2 = 1) (h3odd : (B 3).length % 2 = 1) (h4len : (B 4).length = 5)
    (h3_3 : (B 3).length = 3 → stone (B 3) 2 = some .black)
    (h3_5 : 5 ≤ (B 3).length → stone (B 3) 4 = some .black)
    (h3_7 : 7 ≤ (B 3).length → stone (B 3) 6 = some .black) :
    Safe (2 * m) B := by
  let A : Fin 5 → Nat → Prop := fun c r => c = 4 ∧ r = 5
  let Inv : Board 5 → Prop := fun R =>
    BGtBase m 3 R ∧ Col0OK (R 0) ∧ Col1EvenAbove 3 (R 1) ∧ Supp (2 * m) A R ∧
    stone (R 4) 3 = some .black ∧
    (R 1).length % 2 = 1 ∧ (R 3).length % 2 = 1 ∧ (R 4).length = 5 ∧
    ((R 3).length = 3 → stone (R 3) 2 = some .black) ∧
    (5 ≤ (R 3).length → stone (R 3) 4 = some .black) ∧
    (7 ≤ (R 3).length → stone (R 3) 6 = some .black)
  refine safe_of_inv2_exit Inv (fun _ h => ⟨h.1.base.tm, h.1.base.nw⟩) ?_ B
    ⟨hBG, h0, h1ab, hS, hb43, h1odd, h3odd, h4len, h3_3, h3_5, h3_7⟩
  intro R ⟨hBGR, h0R, h1a, hSR, h43, h1o, h3o, h4l, h33, h35, h37⟩ w hw
  have hm4 : 4 ≤ m := by have := hBGR.hbm; omega
  have hw2 : w ≠ 2 := by
    rintro rfl; change (R 2).length < 2 * m at hw; have := hBGR.base.len2; omega
  have hnw1 : ¬ HasFour (2 * m) (play R w .white) .white := by
    refine no_white_G hw hBGR.base.nw hBGR.base.nb ((hSR w hw2).2.2 hw)
      (G := fun x y => cellAtInt (2 * m) (play R w .white) x y ≠ some .white) ?_ (fun _ _ h => h)
    intro d r hcell
    rcases base_exc_cases hBGR.base hSR hcell with ⟨hd2, rfl⟩ | ⟨_, rfl, rfl⟩
    · exact deadG_row0 hBGR.base (col0_odd_ne_white h0R (r := 3) (by omega) (by decide))
        (Or.inl (cell_black_ne_white (c := 4) (r := 3) (by omega) h43)) hd2
    · refine deadG_col4_odd hBGR.base (by omega) (by decide)
        (Or.inl (cell_black (H := 2 * m) (c := 1) (r := 5) (by omega)
          (hBGR.col1_odd 5 (by decide) (by decide)))) ?_ ?_
      · by_cases h5 : 5 ≤ (R 3).length
        · exact Or.inr (Or.inl (cell_black (H := 2 * m) (c := 3) (r := 4) (by omega) (h35 h5)))
        · exact Or.inr (Or.inr (Or.inl (cell_above_ne_white (c := 3) (r := 4) (Or.inl (by omega)))))
      · by_cases h7 : 7 ≤ (R 3).length
        · exact Or.inr (Or.inl (cell_black (H := 2 * m) (c := 3) (r := 6) (by omega) (h37 h7)))
        · exact Or.inr (Or.inr (Or.inl (cell_above_ne_white (c := 3) (r := 6) (Or.inl (by omega)))))
  refine ⟨hnw1, Or.inr ?_⟩
  rcases Grand.Cross.five w with rfl | rfl | rfl | rfl | rfl
  · -- w = 0: cover 0
    have hw_lt : (R 0).length < 2 * m := hw
    have he : Legal (2 * m) (play R 0 .white) 0 := by
      change (play R 0 .white 0).length < 2 * m; rw [play_len]; simp; have := h0R.1; omega
    refine ⟨0, he, ?_⟩
    by_cases hwin : HasFour (2 * m) (play (play R 0 .white) 0 .black) .black
    · exact Or.inl hwin
    refine Or.inr (Or.inr ⟨bgtBase_step2 hBGR hw he hnw1 hwin,
      by rw [play_eq, play_eq]; exact col0OK_cover h0R,
      by rw [play_ne _ _ _ _ (by decide), play_ne _ _ _ _ (by decide)]; exact h1a,
      supp_cover hSR (by decide) hw, stone_play2_mono h43,
      by rw [play2_len]; simp; omega, by rw [play2_len]; simp; omega, by rw [play2_len]; simp; omega,
      fun h => by rw [play2_len] at h; simp at h; exact stone_play2_mono (h33 h),
      fun h => by rw [play2_len] at h; simp at h; exact stone_play2_mono (h35 h),
      fun h => by rw [play2_len] at h; simp at h; exact stone_play2_mono (h37 h)⟩)
  · -- w = 1: cover 1, or if col 1 fills -> PRESERVE_4_TO_N (|3| ≥ 5) or SW_B3_EXC_WAIT (|3| = 3)!
    by_cases hfull : (R 1).length + 1 = 2 * m
    · by_cases h5 : 5 ≤ (R 3).length
      · have h3lt : (R 3).length < 2 * m := by have := hBGR.base.valid 3; omega
        have he : Legal (2 * m) (play R 1 .white) 3 := by
          change (play R 1 .white 3).length < 2 * m; rw [play_ne _ _ _ _ (by decide)]; exact h3lt
        refine ⟨3, he, ?_⟩
        by_cases hwin : HasFour (2 * m) (play (play R 1 .white) 3 .black) .black
        · exact Or.inl hwin
        have hBGR' := bgtBase_step2 hBGR hw he hnw1 hwin
        have h1a' : Col1EvenAbove 3 (play (play R 1 .white) 3 .black 1) := by
          rw [play_ne _ _ _ _ (by decide), play_eq]; exact col1EvenAbove_white_full h1a hfull
        have h1l' : (play (play R 1 .white) 3 .black 1).length = 2 * m := by
          rw [play2_len]; simp; omega
        have hSR' : Supp (2 * m) A (play (play R 1 .white) 3 .black) :=
          supp_step_diff hSR (by decide) (by decide) (by decide) hw
            (fun h => by omega) (fun h => by omega)
        refine Or.inr (Or.inl (bgtd_preserve_4_to_n hBGR'
          (by rw [play_ne _ _ _ _ (by decide), play_ne _ _ _ _ (by decide)]; exact h0R)
          hSR' (Or.inl (stone_play2_mono h43)) (by simp [A])
          (by omega) (by rw [play2_len]; simp; omega)
          (by rw [play2_len]; simp; omega) (by rw [play2_len]; simp; omega) ?_))
        rintro c r _ ⟨rfl, rfl⟩
        refine deadG_col4_odd hBGR'.base (by omega) (by decide)
          (Or.inl (cell_black (H := 2 * m) (c := 1) (r := 5) (by omega)
            (hBGR'.col1_odd 5 (by decide) (by decide))))
          (Or.inr (Or.inl (cell_black (H := 2 * m) (c := 3) (r := 4) (by omega)
            (stone_play2_mono (h35 h5))))) ?_
        by_cases h8 : 8 < 2 * m
        · exact Or.inr (Or.inr (Or.inr (Or.inl (cell_black (H := 2 * m) (c := 1) (r := 8) h8
            (h1a' 8 (by decide) (by omega) (by decide))))))
        · exact Or.inl (by omega)
      · -- |3| = 3: play B_4(5), clearing (4, 5) -> SW_B3_EXC_WAIT!
        have h3_3eq : (R 3).length = 3 := by have := hBGR.base.len3; omega
        have he : Legal (2 * m) (play R 1 .white) 4 := by
          change (play R 1 .white 4).length < 2 * m; rw [play_ne _ _ _ _ (by decide)]; omega
        refine ⟨4, he, ?_⟩
        by_cases hwin : HasFour (2 * m) (play (play R 1 .white) 4 .black) .black
        · exact Or.inl hwin
        have hBGR' := bgtBase_step2 hBGR hw he hnw1 hwin
        have hb45' : stone (play (play R 1 .white) 4 .black 4) 5 = some .black := by
          rw [play_eq, play_ne _ _ _ _ (by decide)]; exact stone_append_last_eq (by omega)
        have hSR' : Supp (2 * m) (fun _ _ => False) (play (play R 1 .white) 4 .black) :=
          supp_step_diff_clear hSR (by decide) (by decide) (by decide) hw
            (fun c r _ hne ha => absurd ha.1 hne)
            (fun r hr ha => by omega)
            (fun h => by omega) (fun h => by omega)
        refine Or.inr (Or.inl (bgtd_sw_b3_exc_wait hBGR'
          (by rw [play_ne _ _ _ _ (by decide), play_ne _ _ _ _ (by decide)]; exact h0R)
          hSR' (stone_play2_mono (h33 h3_3eq)) (stone_play2_mono h43) hb45'
          (by rw [play2_len]; simp; omega) (by rw [play2_len]; simp; omega)
          (by rw [play2_len]; simp; omega)))
    · have hw_lt : (R 1).length < 2 * m := hw
      have he : Legal (2 * m) (play R 1 .white) 1 := by
        change (play R 1 .white 1).length < 2 * m; rw [play_len]; simp; omega
      refine ⟨1, he, ?_⟩
      by_cases hwin : HasFour (2 * m) (play (play R 1 .white) 1 .black) .black
      · exact Or.inl hwin
      refine Or.inr (Or.inr ⟨bgtBase_step2 hBGR hw he hnw1 hwin,
        by rw [play_ne _ _ _ _ (by decide), play_ne _ _ _ _ (by decide)]; exact h0R,
        by rw [play_eq, play_eq]; exact col1EvenAbove_cover h1a h1o,
        supp_cover hSR (by decide) hw, stone_play2_mono h43,
        by rw [play2_len]; simp; omega, by rw [play2_len]; simp; omega, by rw [play2_len]; simp; omega,
        fun h => by rw [play2_len] at h; simp at h; exact stone_play2_mono (h33 h),
        fun h => by rw [play2_len] at h; simp at h; exact stone_play2_mono (h35 h),
        fun h => by rw [play2_len] at h; simp at h; exact stone_play2_mono (h37 h)⟩)
  · exact absurd rfl hw2
  · -- w = 3: cover 3, or if col 3 fills -> play col 1 -> PRESERVE_4_TO_N!
    by_cases hfull : (R 3).length + 1 = 2 * m
    · have h1lt : (R 1).length < 2 * m := by have := hBGR.base.valid 1; omega
      have he : Legal (2 * m) (play R 3 .white) 1 := by
        change (play R 3 .white 1).length < 2 * m; rw [play_ne _ _ _ _ (by decide)]; exact h1lt
      refine ⟨1, he, ?_⟩
      by_cases hwin : HasFour (2 * m) (play (play R 3 .white) 1 .black) .black
      · exact Or.inl hwin
      have hBGR' := bgtBase_step2 hBGR hw he hnw1 hwin
      have hSR' : Supp (2 * m) A (play (play R 3 .white) 1 .black) :=
        supp_step_diff hSR (by decide) (by decide) (by decide) hw
          (fun h => by omega) (fun h => by omega)
      refine Or.inr (Or.inl (bgtd_preserve_4_to_n hBGR'
        (by rw [play_ne _ _ _ _ (by decide), play_ne _ _ _ _ (by decide)]; exact h0R)
        hSR' (Or.inl (stone_play2_mono h43)) (by simp [A])
        (by rw [play2_len]; simp; omega) (by rw [play2_len]; simp; omega)
        (by rw [play2_len]; simp; omega) (by rw [play2_len]; simp; omega) ?_))
      rintro c r _ ⟨rfl, rfl⟩
      exact deadG_col4_odd hBGR'.base (by omega) (by decide)
        (Or.inl (cell_black (H := 2 * m) (c := 1) (r := 5) (by omega)
          (hBGR'.col1_odd 5 (by decide) (by decide))))
        (Or.inr (Or.inl (cell_black (H := 2 * m) (c := 3) (r := 4) (by omega)
          (stone_play2_mono (h35 (by omega))))))
        (Or.inr (Or.inl (cell_black (H := 2 * m) (c := 3) (r := 6) (by omega)
          (stone_play2_mono (h37 (by omega))))))
    · have hw_lt : (R 3).length < 2 * m := hw
      have he : Legal (2 * m) (play R 3 .white) 3 := by
        change (play R 3 .white 3).length < 2 * m; rw [play_len]; simp; omega
      refine ⟨3, he, ?_⟩
      by_cases hwin : HasFour (2 * m) (play (play R 3 .white) 3 .black) .black
      · exact Or.inl hwin
      refine Or.inr (Or.inr ⟨bgtBase_step2 hBGR hw he hnw1 hwin,
        by rw [play_ne _ _ _ _ (by decide), play_ne _ _ _ _ (by decide)]; exact h0R,
        by rw [play_ne _ _ _ _ (by decide), play_ne _ _ _ _ (by decide)]; exact h1a,
        supp_cover hSR (by decide) hw, stone_play2_mono h43,
        by rw [play2_len]; simp; omega, by rw [play2_len]; simp; omega, by rw [play2_len]; simp; omega,
        fun h => by rw [play2_len] at h; simp at h; have := hBGR.base.len3; omega,
        fun h => by
          rw [play2_len] at h; simp at h
          by_cases h5 : 5 ≤ (R 3).length
          · exact stone_play2_mono (h35 h5)
          · rw [play_eq, play_eq]; exact stone_append2_last_eq (by omega),
        fun h => by
          rw [play2_len] at h; simp at h
          by_cases h7 : 7 ≤ (R 3).length
          · exact stone_play2_mono (h37 h7)
          · rw [play_eq, play_eq]; exact stone_append2_last_eq (by omega)⟩)
  · -- w = 4: W_4(5) -> cover B_4(6)! Wins immediately if |3| ≥ 7, else SW_B3_PRESERVE3_3ODD!
    have he : Legal (2 * m) (play R 4 .white) 4 := by
      change (play R 4 .white 4).length < 2 * m; rw [play_len]; simp; omega
    refine ⟨4, he, ?_⟩
    by_cases h7 : 7 ≤ (R 3).length
    · left
      have hb26 : stone (play (play R 4 .white) 4 .black 2) 6 = some .black := by
        have := hBGR.base.col2 6 (by omega); simpa using stone_play2_mono (w := 4) (e := 4) this
      have hb46 : stone (play (play R 4 .white) 4 .black 4) 6 = some .black := by
        rw [play_eq, play_eq]; exact stone_append2_last_eq (by omega)
      exact win_horiz (x := 1) (r := 6) (by omega) (stone_play2_mono hBGR.b1_n) hb26
        (stone_play2_mono (h37 h7)) hb46
    · by_cases hwin : HasFour (2 * m) (play (play R 4 .white) 4 .black) .black
      · exact Or.inl hwin
      have hBGR' := bgtBase_step2 hBGR hw he hnw1 hwin
      have hb46 : stone (play (play R 4 .white) 4 .black 4) 6 = some .black := by
        rw [play_eq, play_eq]; exact stone_append2_last_eq (by omega)
      refine Or.inr (Or.inl (bgtd_sw_b3_preserve3_3odd hBGR'
        (by rw [play_ne _ _ _ _ (by decide), play_ne _ _ _ _ (by decide)]; exact h0R)
        (supp_cover hSR (by decide) hw) (stone_play2_mono h43) hb46
        (by rw [play2_len]; simp; omega) (by rw [play2_len]; simp; omega)
        (by rw [play2_len]; simp; omega) (by rw [play2_len]; simp; omega)
        (fun h => by rw [play2_len] at h; simp at h; exact stone_play2_mono (h35 (by omega)))))

/-! ### Deferred ceiling case `h_3 = h_4 = 2` (`CEIL_22`) -/

/-- Branch `CEIL_22_T5_B4` (`b ≥ 4`): `|1| = 2m`, `|3| = 6`, `|4| = 5`, `B_3(2), B_3(4), B_3(5)` present,
    `Col0OK`, `Allow = {(4, 4), (4, 5)}`. Waits for `W_4(5)` (wins!) or `W_3(6)` (`B_4(5)` -> `ordinary_safe`). -/
private theorem bgtd_ceil22_t5_b4 {m b : Nat} {B : Board 5}
    (hBG : BGtBase m b B) (hb4 : 4 ≤ b) (h0 : Col0OK (B 0))
    (hS : Supp (2 * m) (fun c r => c = 4 ∧ (r = 4 ∨ r = 5)) B)
    (hb32 : stone (B 3) 2 = some .black) (hb34 : stone (B 3) 4 = some .black)
    (hb35 : stone (B 3) 5 = some .black)
    (h1len : (B 1).length = 2 * m) (h3len : (B 3).length = 6) (h4len : (B 4).length = 5) :
    Safe (2 * m) B := by
  let A : Fin 5 → Nat → Prop := fun c r => c = 4 ∧ (r = 4 ∨ r = 5)
  let Inv : Board 5 → Prop := fun R =>
    BGtBase m b R ∧ Col0OK (R 0) ∧ Supp (2 * m) A R ∧
    stone (R 3) 2 = some .black ∧ stone (R 3) 4 = some .black ∧ stone (R 3) 5 = some .black ∧
    (R 1).length = 2 * m ∧ (R 3).length = 6 ∧ (R 4).length = 5
  refine safe_of_inv2_exit Inv (fun _ h => ⟨h.1.base.tm, h.1.base.nw⟩) ?_ B
    ⟨hBG, h0, hS, hb32, hb34, hb35, h1len, h3len, h4len⟩
  intro R ⟨hBGR, h0R, hSR, h32, h34, h35, h1l, h3l, h4l⟩ w hw
  have hbm := hBGR.hbm; have hm := hBGR.base.hm
  have hw2 : w ≠ 2 := by
    rintro rfl; change (R 2).length < 2 * m at hw; have := hBGR.base.len2; omega
  have hw1 : w ≠ 1 := by
    rintro rfl; change (R 1).length < 2 * m at hw; omega
  have hnw1 : ¬ HasFour (2 * m) (play R w .white) .white := by
    refine no_white_G hw hBGR.base.nw hBGR.base.nb ((hSR w hw2).2.2 hw)
      (G := fun x y => cellAtInt (2 * m) (play R w .white) x y ≠ some .white) ?_ (fun _ _ h => h)
    intro d r hcell
    rcases base_exc_cases hBGR.base hSR hcell with ⟨hd2, rfl⟩ | ⟨_, rfl, rfl | rfl⟩
    · exact deadG_row0 hBGR.base (col0_odd_ne_white h0R (r := 3) (by omega) (by decide))
        (Or.inr (cell_black (H := 2 * m) (c := 3) (r := 2) (by omega) h32)) hd2
    · exact deadG_outer_even hBGR.base (Or.inr rfl) (by omega) (by decide)
    · refine deadG_col4_odd hBGR.base (by omega) (by decide)
        (Or.inl (cell_black (H := 2 * m) (c := 1) (r := 5) (by omega)
          (hBGR.col1_odd 5 (by omega) (by decide))))
        (Or.inr (Or.inl (cell_black (H := 2 * m) (c := 3) (r := 4) (by omega) h34))) ?_
      by_cases hw3 : w = 3
      · subst hw3
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (cell_above_ne_white (c := 4) (r := 5)
          (Or.inr ⟨by decide, by omega⟩))))))
      · exact Or.inr (Or.inr (Or.inl (cell_above_ne_white (c := 3) (r := 6)
          (Or.inr ⟨Ne.symm hw3, by omega⟩))))
  refine ⟨hnw1, Or.inr ?_⟩
  rcases Grand.Cross.five w with rfl | rfl | rfl | rfl | rfl
  · -- w = 0: cover 0
    have hw_lt : (R 0).length < 2 * m := hw
    have he : Legal (2 * m) (play R 0 .white) 0 := by
      change (play R 0 .white 0).length < 2 * m; rw [play_len]; simp; have := h0R.1; omega
    refine ⟨0, he, ?_⟩
    by_cases hwin : HasFour (2 * m) (play (play R 0 .white) 0 .black) .black
    · exact Or.inl hwin
    refine Or.inr (Or.inr ⟨bgtBase_step2 hBGR hw he hnw1 hwin,
      by rw [play_eq, play_eq]; exact col0OK_cover h0R, supp_cover hSR (by decide) hw,
      stone_play2_mono h32, stone_play2_mono h34, stone_play2_mono h35, ?_, ?_, ?_⟩)
    all_goals rw [play2_len]; simp; omega
  · exact absurd rfl hw1
  · exact absurd rfl hw2
  · -- w = 3: W_3(6) -> play B_4(5), clearing (4, 5) and leaving {(4, 4), (3, 7)} -> ordinary_safe!
    have he : Legal (2 * m) (play R 3 .white) 4 := by
      change (play R 3 .white 4).length < 2 * m; rw [play_ne _ _ _ _ (by decide)]; omega
    refine ⟨4, he, ?_⟩
    by_cases hwin : HasFour (2 * m) (play (play R 3 .white) 4 .black) .black
    · exact Or.inl hwin
    have hBGR' := bgtBase_step2 hBGR hw he hnw1 hwin
    let A' : Fin 5 → Nat → Prop := fun c r => (c = 4 ∧ r = 4) ∨ (c = 3 ∧ r = 7)
    have hSR' : Supp (2 * m) A' (play (play R 3 .white) 4 .black) :=
      supp_step_diff_clear hSR (by decide) (by decide) (by decide) hw
        (fun c r _ hne ha => by simp [A] at ha; exact absurd ha.1 hne)
        (fun r hr ha => by
          rcases ha with ⟨_, rfl | rfl⟩
          · exact Or.inl ⟨rfl, rfl⟩
          · omega)
        (fun _ => Or.inr ⟨rfl, by omega⟩)
        (fun _ => suppCol_top_ne_white (hSR 3 (by decide)) hw (by simp [A]))
    refine Or.inr (Or.inl (ordinary_safe hBGR'.base hSR'
      (Or.inr ⟨stone_play2_mono h35, by simp [A']⟩)
      (Or.inr (Or.inl (stone_play2_mono h32))) ?_))
    rintro c r _ (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · exact deadG_outer_even hBGR'.base (Or.inr rfl) (by omega) (by decide)
    · exact deadG_col3_odd hBGR'.base (by omega) (by decide)
        (Or.inl (cell_black (H := 2 * m) (c := 1) (r := 7) (by omega)
          (hBGR'.col1_odd 7 (by omega) (by decide))))
  · -- w = 4: W_4(5) -> cover B_4(6) wins immediately via (1,3),(2,4),(3,5),(4,6)!
    have he : Legal (2 * m) (play R 4 .white) 4 := by
      change (play R 4 .white 4).length < 2 * m; rw [play_len]; simp; omega
    refine ⟨4, he, Or.inl ?_⟩
    have hb24 : stone (play (play R 4 .white) 4 .black 2) 4 = some .black := by
      have := hBGR.base.col2 4 (by omega); simpa using stone_play2_mono (w := 4) (e := 4) this
    have hb46 : stone (play (play R 4 .white) 4 .black 4) 6 = some .black := by
      rw [play_eq, play_eq]; exact stone_append2_last_eq (by omega)
    exact win_diag_up (x := 1) (y := 3) (by omega)
      (stone_play2_mono hBGR.base.b1_3) hb24 (stone_play2_mono h35) hb46

/-- Branch `CEIL_22_COVER_3`: `|1| = 2m`, `|4| = 4`, `|3| ≥ 5` odd, `B_3(2), B_3(4), B_4(2)` present,
    `Col0OK`, `Col1EvenAbove b`, `Allow = {(4, 4)}`. -/
private theorem bgtd_ceil22_cover3 {m b : Nat} {B : Board 5}
    (hBG : BGtBase m b B) (h0 : Col0OK (B 0)) (h1ab : Col1EvenAbove b (B 1))
    (hS : Supp (2 * m) (fun c r => c = 4 ∧ r = 4) B)
    (hb32 : stone (B 3) 2 = some .black) (hb34 : stone (B 3) 4 = some .black)
    (hb42 : stone (B 4) 2 = some .black)
    (h1len : (B 1).length = 2 * m) (h4len : (B 4).length = 4)
    (h3odd : (B 3).length % 2 = 1) (h3ge5 : 5 ≤ (B 3).length)
    (h3_7 : 7 ≤ (B 3).length → stone (B 3) 6 = some .black) :
    Safe (2 * m) B := by
  let A : Fin 5 → Nat → Prop := fun c r => c = 4 ∧ r = 4
  let Inv : Board 5 → Prop := fun R =>
    BGtBase m b R ∧ Col0OK (R 0) ∧ Col1EvenAbove b (R 1) ∧ Supp (2 * m) A R ∧
    stone (R 3) 2 = some .black ∧ stone (R 3) 4 = some .black ∧ stone (R 4) 2 = some .black ∧
    (R 1).length = 2 * m ∧ (R 4).length = 4 ∧
    (R 3).length % 2 = 1 ∧ 5 ≤ (R 3).length ∧
    (7 ≤ (R 3).length → stone (R 3) 6 = some .black)
  refine safe_of_inv2_exit Inv (fun _ h => ⟨h.1.base.tm, h.1.base.nw⟩) ?_ B
    ⟨hBG, h0, h1ab, hS, hb32, hb34, hb42, h1len, h4len, h3odd, h3ge5, h3_7⟩
  intro R ⟨hBGR, h0R, h1a, hSR, h32, h34, h42, h1l, h4l, h3o, h3g5, h37⟩ w hw
  have hb3 := hBGR.hb3; have hbm := hBGR.hbm; have hm := hBGR.base.hm
  have hw2 : w ≠ 2 := by
    rintro rfl; change (R 2).length < 2 * m at hw; have := hBGR.base.len2; omega
  have hw1 : w ≠ 1 := by
    rintro rfl; change (R 1).length < 2 * m at hw; omega
  have hnw1 : ¬ HasFour (2 * m) (play R w .white) .white := by
    refine no_white_G hw hBGR.base.nw hBGR.base.nb ((hSR w hw2).2.2 hw)
      (G := fun x y => cellAtInt (2 * m) (play R w .white) x y ≠ some .white) ?_ (fun _ _ h => h)
    intro d r hcell
    rcases base_exc_cases hBGR.base hSR hcell with ⟨hd2, rfl⟩ | ⟨_, rfl, rfl⟩
    · exact deadG_row0 hBGR.base (col0_odd_ne_white h0R (r := 3) (by omega) (by decide))
        (Or.inr (cell_black (H := 2 * m) (c := 3) (r := 2) (by omega) h32)) hd2
    · exact deadG_outer_even hBGR.base (Or.inr rfl) (by omega) (by decide)
  refine ⟨hnw1, Or.inr ?_⟩
  rcases Grand.Cross.five w with rfl | rfl | rfl | rfl | rfl
  · -- w = 0: cover 0
    have hw_lt : (R 0).length < 2 * m := hw
    have he : Legal (2 * m) (play R 0 .white) 0 := by
      change (play R 0 .white 0).length < 2 * m; rw [play_len]; simp; have := h0R.1; omega
    refine ⟨0, he, ?_⟩
    by_cases hwin : HasFour (2 * m) (play (play R 0 .white) 0 .black) .black
    · exact Or.inl hwin
    refine Or.inr (Or.inr ⟨bgtBase_step2 hBGR hw he hnw1 hwin,
      by rw [play_eq, play_eq]; exact col0OK_cover h0R,
      by rw [play_ne _ _ _ _ (by decide), play_ne _ _ _ _ (by decide)]; exact h1a,
      supp_cover hSR (by decide) hw, stone_play2_mono h32, stone_play2_mono h34,
      stone_play2_mono h42, by rw [play2_len]; simp; omega, by rw [play2_len]; simp; omega,
      by rw [play2_len]; simp; omega, by rw [play2_len]; simp; omega,
      fun h => by rw [play2_len] at h; simp at h; exact stone_play2_mono (h37 h)⟩)
  · exact absurd rfl hw1
  · exact absurd rfl hw2
  · -- w = 3: cover 3, or if col 3 fills -> play B_4(4) -> PRESERVE_4_TO_N!
    by_cases hfull : (R 3).length + 1 = 2 * m
    · have he : Legal (2 * m) (play R 3 .white) 4 := by
        change (play R 3 .white 4).length < 2 * m; rw [play_ne _ _ _ _ (by decide)]; omega
      refine ⟨4, he, ?_⟩
      by_cases hwin : HasFour (2 * m) (play (play R 3 .white) 4 .black) .black
      · exact Or.inl hwin
      have hBGR' := bgtBase_step2 hBGR hw he hnw1 hwin
      have hSR' : Supp (2 * m) A (play (play R 3 .white) 4 .black) :=
        supp_step_diff hSR (by decide) (by decide) (by decide) hw
          (fun h => by omega) (fun h => by omega)
      refine Or.inr (Or.inl (bgtd_preserve_4_to_n hBGR'
        (by rw [play_ne _ _ _ _ (by decide), play_ne _ _ _ _ (by decide)]; exact h0R)
        hSR' (Or.inr (Or.inl (stone_play2_mono h32))) (by simp [A])
        (by rw [play2_len]; simp; omega) (by rw [play2_len]; simp; omega)
        (by rw [play2_len]; simp; omega) (by rw [play2_len]; simp; omega) ?_))
      rintro c r _ ⟨rfl, rfl⟩
      exact deadG_outer_even hBGR'.base (Or.inr rfl) (by omega) (by decide)
    · have hw_lt : (R 3).length < 2 * m := hw
      have he : Legal (2 * m) (play R 3 .white) 3 := by
        change (play R 3 .white 3).length < 2 * m; rw [play_len]; simp; omega
      refine ⟨3, he, ?_⟩
      by_cases hwin : HasFour (2 * m) (play (play R 3 .white) 3 .black) .black
      · exact Or.inl hwin
      refine Or.inr (Or.inr ⟨bgtBase_step2 hBGR hw he hnw1 hwin,
        by rw [play_ne _ _ _ _ (by decide), play_ne _ _ _ _ (by decide)]; exact h0R,
        by rw [play_ne _ _ _ _ (by decide), play_ne _ _ _ _ (by decide)]; exact h1a,
        supp_cover hSR (by decide) hw, stone_play2_mono h32, stone_play2_mono h34,
        stone_play2_mono h42, by rw [play2_len]; simp; omega, by rw [play2_len]; simp; omega,
        by rw [play2_len]; simp; omega, by rw [play2_len]; simp; omega,
        fun h => by
          rw [play2_len] at h; simp at h
          by_cases h7 : 7 ≤ (R 3).length
          · exact stone_play2_mono (h37 h7)
          · rw [play_eq, play_eq]; exact stone_append2_last_eq (by omega)⟩)
  · -- w = 4: W_4(4) -> play col 3!
    have h3lt : (R 3).length < 2 * m := by have := hBGR.base.valid 3; omega
    have he : Legal (2 * m) (play R 4 .white) 3 := by
      change (play R 4 .white 3).length < 2 * m; rw [play_ne _ _ _ _ (by decide)]; exact h3lt
    refine ⟨3, he, ?_⟩
    by_cases hwin : HasFour (2 * m) (play (play R 4 .white) 3 .black) .black
    · exact Or.inl hwin
    have hBGR' := bgtBase_step2 hBGR hw he hnw1 hwin
    let A' : Fin 5 → Nat → Prop := fun c r => c = 4 ∧ (r = 4 ∨ r = 5)
    have hSR' : Supp (2 * m) A' (play (play R 4 .white) 3 .black) := by
      refine supp_step_diff (supp_mono (fun c r _ ⟨h1, h2⟩ => ⟨h1, Or.inl h2⟩) hSR)
        (by decide) (by decide) (by decide) hw (fun _ => ⟨rfl, Or.inr (by omega)⟩) ?_
      intro _; right; right
      have e : (R 4).length - 2 = 2 := by omega
      rw [e, h42]; decide
    by_cases h7 : 7 ≤ (R 3).length
    · -- t ≥ 7: both B_3(4) and B_3(6) present -> PRESERVE_4_TO_N!
      refine Or.inr (Or.inl (bgtd_preserve_4_to_n hBGR'
        (by rw [play_ne _ _ _ _ (by decide), play_ne _ _ _ _ (by decide)]; exact h0R)
        hSR' (Or.inr (Or.inl (stone_play2_mono h32))) (by simp [A'])
        (by rw [play2_len]; simp; omega) (by rw [play2_len]; simp; omega)
        (by rw [play2_len]; simp; omega) (by rw [play2_len]; simp; omega) ?_))
      rintro c r _ ⟨rfl, rfl | rfl⟩
      · exact deadG_outer_even hBGR'.base (Or.inr rfl) (by omega) (by decide)
      · exact deadG_col4_odd hBGR'.base (by omega) (by decide)
          (Or.inl (cell_black (H := 2 * m) (c := 1) (r := 5) (by omega)
            (hBGR'.col1_odd 5 (by omega) (by decide))))
          (Or.inr (Or.inl (cell_black (H := 2 * m) (c := 3) (r := 4) (by omega)
            (stone_play2_mono h34))))
          (Or.inr (Or.inl (cell_black (H := 2 * m) (c := 3) (r := 6) (by omega)
            (stone_play2_mono (h37 h7)))))
    · -- t = 5: B_3(5) placed! If b = 3 -> ordinary_safe, else b ≥ 4 -> CEIL_22_T5_B4!
      have h3_5 : (R 3).length = 5 := by omega
      have hb35' : stone (play (play R 4 .white) 3 .black 3) 5 = some .black := by
        rw [play_eq, play_ne _ _ _ _ (by decide)]; exact stone_append_last_eq (by omega)
      by_cases hb_3 : b = 3
      · subst hb_3
        have h1a' : Col1EvenAbove 3 (play (play R 4 .white) 3 .black 1) := by
          rw [play_ne _ _ _ _ (by decide), play_ne _ _ _ _ (by decide)]; exact h1a
        have h1l' : (play (play R 4 .white) 3 .black 1).length = 2 * m := by
          rw [play2_len]; simp; omega
        refine Or.inr (Or.inl (ordinary_safe hBGR'.base hSR'
          (Or.inr ⟨hb35', by simp [A']⟩) (Or.inr (Or.inl (stone_play2_mono h32))) ?_))
        rintro c r _ ⟨rfl, rfl | rfl⟩
        · exact deadG_outer_even hBGR'.base (Or.inr rfl) (by omega) (by decide)
        · refine deadG_col4_odd hBGR'.base (by omega) (by decide)
            (Or.inl (cell_black (H := 2 * m) (c := 1) (r := 5) (by omega)
              (hBGR'.col1_odd 5 (by decide) (by decide))))
            (Or.inr (Or.inl (cell_black (H := 2 * m) (c := 3) (r := 4) (by omega)
              (stone_play2_mono h34)))) ?_
          by_cases h8 : 8 < 2 * m
          · exact Or.inr (Or.inr (Or.inr (Or.inl (cell_black (H := 2 * m) (c := 1) (r := 8) h8
              (h1a' 8 (by decide) (by omega) (by decide))))))
          · exact Or.inl (by omega)
      · exact Or.inr (Or.inl (bgtd_ceil22_t5_b4 hBGR' (by omega)
          (by rw [play_ne _ _ _ _ (by decide), play_ne _ _ _ _ (by decide)]; exact h0R)
          hSR' (stone_play2_mono h32) (stone_play2_mono h34) hb35'
          (by rw [play2_len]; simp; omega) (by rw [play2_len]; simp; omega)
          (by rw [play2_len]; simp; omega)))

/-- Branch `CEIL_22_FORCE_33`: `|1| = 2m`, `|3| = 3`, `|4| = 4`, `B_3(2), B_4(2)` present,
    `Allow = {(4, 4)}`. Pairs col 0; `W_4` loses to `B_3(3)`; `W_3(3) → B_3(4) → CEIL_22_COVER_3`. -/
private theorem bgtd_ceil22_force33 {m b : Nat} {B : Board 5}
    (hBG : BGtBase m b B) (h0 : Col0OK (B 0)) (h1ab : Col1EvenAbove b (B 1))
    (hS : Supp (2 * m) (fun c r => c = 4 ∧ r = 4) B)
    (hb32 : stone (B 3) 2 = some .black) (hb42 : stone (B 4) 2 = some .black)
    (h1len : (B 1).length = 2 * m) (h3len : (B 3).length = 3) (h4len : (B 4).length = 4) :
    Safe (2 * m) B := by
  let A : Fin 5 → Nat → Prop := fun c r => c = 4 ∧ r = 4
  let Inv : Board 5 → Prop := fun R =>
    BGtBase m b R ∧ Col0OK (R 0) ∧ Col1EvenAbove b (R 1) ∧ Supp (2 * m) A R ∧
    stone (R 3) 2 = some .black ∧ stone (R 4) 2 = some .black ∧
    (R 1).length = 2 * m ∧ (R 3).length = 3 ∧ (R 4).length = 4
  refine safe_of_inv2_exit Inv (fun _ h => ⟨h.1.base.tm, h.1.base.nw⟩) ?_ B
    ⟨hBG, h0, h1ab, hS, hb32, hb42, h1len, h3len, h4len⟩
  intro R ⟨hBGR, h0R, h1a, hSR, h32, h42, h1l, h3l, h4l⟩ w hw
  have hb3 := hBGR.hb3; have hbm := hBGR.hbm; have hm := hBGR.base.hm
  have hw2 : w ≠ 2 := by
    rintro rfl; change (R 2).length < 2 * m at hw; have := hBGR.base.len2; omega
  have hw1 : w ≠ 1 := by
    rintro rfl; change (R 1).length < 2 * m at hw; omega
  have hnw1 : ¬ HasFour (2 * m) (play R w .white) .white := by
    refine no_white_G hw hBGR.base.nw hBGR.base.nb ((hSR w hw2).2.2 hw)
      (G := fun x y => cellAtInt (2 * m) (play R w .white) x y ≠ some .white) ?_ (fun _ _ h => h)
    intro d r hcell
    rcases base_exc_cases hBGR.base hSR hcell with ⟨hd2, rfl⟩ | ⟨_, rfl, rfl⟩
    · exact deadG_row0 hBGR.base (col0_odd_ne_white h0R (r := 3) (by omega) (by decide))
        (Or.inr (cell_black (H := 2 * m) (c := 3) (r := 2) (by omega) h32)) hd2
    · exact deadG_outer_even hBGR.base (Or.inr rfl) (by omega) (by decide)
  refine ⟨hnw1, Or.inr ?_⟩
  rcases Grand.Cross.five w with rfl | rfl | rfl | rfl | rfl
  · -- w = 0: cover 0
    have hw_lt : (R 0).length < 2 * m := hw
    have he : Legal (2 * m) (play R 0 .white) 0 := by
      change (play R 0 .white 0).length < 2 * m; rw [play_len]; simp; have := h0R.1; omega
    refine ⟨0, he, ?_⟩
    by_cases hwin : HasFour (2 * m) (play (play R 0 .white) 0 .black) .black
    · exact Or.inl hwin
    refine Or.inr (Or.inr ⟨bgtBase_step2 hBGR hw he hnw1 hwin,
      by rw [play_eq, play_eq]; exact col0OK_cover h0R,
      by rw [play_ne _ _ _ _ (by decide), play_ne _ _ _ _ (by decide)]; exact h1a,
      supp_cover hSR (by decide) hw, stone_play2_mono h32, stone_play2_mono h42, ?_, ?_, ?_⟩)
    all_goals rw [play2_len]; simp; omega
  · exact absurd rfl hw1
  · exact absurd rfl hw2
  · -- w = 3: W_3(3) -> cover B_3(4) -> CEIL_22_COVER_3!
    have he : Legal (2 * m) (play R 3 .white) 3 := by
      change (play R 3 .white 3).length < 2 * m; rw [play_len]; simp; omega
    refine ⟨3, he, ?_⟩
    by_cases hwin : HasFour (2 * m) (play (play R 3 .white) 3 .black) .black
    · exact Or.inl hwin
    have hBGR' := bgtBase_step2 hBGR hw he hnw1 hwin
    have hb34' : stone (play (play R 3 .white) 3 .black 3) 4 = some .black := by
      rw [play_eq, play_eq]; exact stone_append2_last_eq (by omega)
    refine Or.inr (Or.inl (bgtd_ceil22_cover3 hBGR'
      (by rw [play_ne _ _ _ _ (by decide), play_ne _ _ _ _ (by decide)]; exact h0R)
      (by rw [play_ne _ _ _ _ (by decide), play_ne _ _ _ _ (by decide)]; exact h1a)
      (supp_cover hSR (by decide) hw) (stone_play2_mono h32) hb34' (stone_play2_mono h42)
      (by rw [play2_len]; simp; omega) (by rw [play2_len]; simp; omega)
      (by rw [play2_len]; simp; omega) (by rw [play2_len]; simp; omega)
      (fun h => by rw [play2_len] at h; simp at h; omega)))
  · -- w = 4: play B_3(3) -> immediate diagonal win (1,5),(2,4),(3,3),(4,2)!
    have he : Legal (2 * m) (play R 4 .white) 3 := by
      change (play R 4 .white 3).length < 2 * m; rw [play_ne _ _ _ _ (by decide)]; omega
    refine ⟨3, he, Or.inl ?_⟩
    have hb24 : stone (play (play R 4 .white) 3 .black 2) 4 = some .black := by
      have := hBGR.base.col2 4 (by omega); simpa using stone_play2_mono (w := 4) (e := 3) this
    have hb33 : stone (play (play R 4 .white) 3 .black 3) 3 = some .black := by
      rw [play_eq, play_ne _ _ _ _ (by decide)]; exact stone_append_last_eq (by omega)
    exact win_diag_dn (x := 1) (y := 5) (by decide) (by omega)
      (stone_play2_mono (hBGR.col1_odd 5 (by omega) (by decide))) hb24 hb33
      (stone_play2_mono h42)

/-- Branch `CEIL_22_AFTER_B42`: `|1| = 2m`, `|3| = 2`, `|4| = 3`, `B_4(2)` placed, `Allow = False`.
    Pairs col 0; `W_3(2)` loses to `B_3(3)`; `W_4(3) → B_3(2) → CEIL_22_FORCE_33`. -/
private theorem bgtd_ceil22_after_b42 {m b : Nat} {B : Board 5}
    (hBG : BGtBase m b B) (h0 : Col0OK (B 0)) (h1ab : Col1EvenAbove b (B 1))
    (hS : Supp (2 * m) (fun _ _ => False) B) (hb42 : stone (B 4) 2 = some .black)
    (h1len : (B 1).length = 2 * m) (h3len : (B 3).length = 2) (h4len : (B 4).length = 3) :
    Safe (2 * m) B := by
  let Inv : Board 5 → Prop := fun R =>
    BGtBase m b R ∧ Col0OK (R 0) ∧ Col1EvenAbove b (R 1) ∧ Supp (2 * m) (fun _ _ => False) R ∧
    stone (R 4) 2 = some .black ∧
    (R 1).length = 2 * m ∧ (R 3).length = 2 ∧ (R 4).length = 3
  refine safe_of_inv2_exit Inv (fun _ h => ⟨h.1.base.tm, h.1.base.nw⟩) ?_ B
    ⟨hBG, h0, h1ab, hS, hb42, h1len, h3len, h4len⟩
  intro R ⟨hBGR, h0R, h1a, hSR, h42, h1l, h3l, h4l⟩ w hw
  have hb3 := hBGR.hb3; have hbm := hBGR.hbm; have hm := hBGR.base.hm
  have hw2 : w ≠ 2 := by
    rintro rfl; change (R 2).length < 2 * m at hw; have := hBGR.base.len2; omega
  have hw1 : w ≠ 1 := by
    rintro rfl; change (R 1).length < 2 * m at hw; omega
  have hnw1 : ¬ HasFour (2 * m) (play R w .white) .white := by
    refine no_white_G hw hBGR.base.nw hBGR.base.nb ((hSR w hw2).2.2 hw)
      (G := fun x y => cellAtInt (2 * m) (play R w .white) x y ≠ some .white) ?_ (fun _ _ h => h)
    intro d r hcell
    rcases base_exc_cases hBGR.base hSR hcell with ⟨hd2, rfl⟩ | ⟨_, hf⟩
    · refine deadG_row0_core hBGR.base (col0_odd_ne_white h0R (r := 3) (by omega) (by decide)) ?_ hd2
      by_cases hw4 : w = 4
      · subst hw4
        exact Or.inr (Or.inr (cell_above_ne_white (c := 3) (r := 2) (Or.inr ⟨by decide, by omega⟩)))
      · exact Or.inl (cell_above_ne_white (c := 4) (r := 3) (Or.inr ⟨Ne.symm hw4, by omega⟩))
    · exact hf.elim
  refine ⟨hnw1, Or.inr ?_⟩
  rcases Grand.Cross.five w with rfl | rfl | rfl | rfl | rfl
  · -- w = 0: cover 0
    have hw_lt : (R 0).length < 2 * m := hw
    have he : Legal (2 * m) (play R 0 .white) 0 := by
      change (play R 0 .white 0).length < 2 * m; rw [play_len]; simp; have := h0R.1; omega
    refine ⟨0, he, ?_⟩
    by_cases hwin : HasFour (2 * m) (play (play R 0 .white) 0 .black) .black
    · exact Or.inl hwin
    refine Or.inr (Or.inr ⟨bgtBase_step2 hBGR hw he hnw1 hwin,
      by rw [play_eq, play_eq]; exact col0OK_cover h0R,
      by rw [play_ne _ _ _ _ (by decide), play_ne _ _ _ _ (by decide)]; exact h1a,
      supp_cover hSR (by decide) hw, stone_play2_mono h42, ?_, ?_, ?_⟩)
    all_goals rw [play2_len]; simp; omega
  · exact absurd rfl hw1
  · exact absurd rfl hw2
  · -- w = 3: W_3(2) -> cover B_3(3) wins immediately via (1,5),(2,4),(3,3),(4,2)!
    have he : Legal (2 * m) (play R 3 .white) 3 := by
      change (play R 3 .white 3).length < 2 * m; rw [play_len]; simp; omega
    refine ⟨3, he, Or.inl ?_⟩
    have hb24 : stone (play (play R 3 .white) 3 .black 2) 4 = some .black := by
      have := hBGR.base.col2 4 (by omega); simpa using stone_play2_mono (w := 3) (e := 3) this
    have hb33 : stone (play (play R 3 .white) 3 .black 3) 3 = some .black := by
      rw [play_eq, play_eq]; exact stone_append2_last_eq (by omega)
    exact win_diag_dn (x := 1) (y := 5) (by decide) (by omega)
      (stone_play2_mono (hBGR.col1_odd 5 (by omega) (by decide))) hb24 hb33
      (stone_play2_mono h42)
  · -- w = 4: W_4(3) -> play B_3(2) -> CEIL_22_FORCE_33!
    have he : Legal (2 * m) (play R 4 .white) 3 := by
      change (play R 4 .white 3).length < 2 * m; rw [play_ne _ _ _ _ (by decide)]; omega
    refine ⟨3, he, ?_⟩
    by_cases hwin : HasFour (2 * m) (play (play R 4 .white) 3 .black) .black
    · exact Or.inl hwin
    have hBGR' := bgtBase_step2 hBGR hw he hnw1 hwin
    have hb32' : stone (play (play R 4 .white) 3 .black 3) 2 = some .black := by
      rw [play_eq, play_ne _ _ _ _ (by decide)]; exact stone_append_last_eq (by omega)
    have hSR' : Supp (2 * m) (fun c r => c = 4 ∧ r = 4) (play (play R 4 .white) 3 .black) :=
      supp_step_diff (supp_mono (fun _ _ _ h => h.elim) hSR) (by decide) (by decide) (by decide) hw
        (fun _ => ⟨rfl, by omega⟩)
        (fun _ => suppCol_top_ne_white (hSR 4 (by decide)) hw (by simp))
    refine Or.inr (Or.inl (bgtd_ceil22_force33 hBGR'
      (by rw [play_ne _ _ _ _ (by decide), play_ne _ _ _ _ (by decide)]; exact h0R)
      (by rw [play_ne _ _ _ _ (by decide), play_ne _ _ _ _ (by decide)]; exact h1a)
      hSR' hb32' (stone_play2_mono h42)
      (by rw [play2_len]; simp; omega) (by rw [play2_len]; simp; omega)
      (by rw [play2_len]; simp; omega)))

/-! ### Opening phase `OPEN` and Main Theorem 2 (`bgtd_safe`) -/

private theorem bgtd_open {m b : Nat} {B : Board 5}
    (hBG : BGtBase m b B) (h0 : Col0OK (B 0)) (h1ab : Col1EvenAbove b (B 1))
    (hS : Supp (2 * m) (fun _ _ => False) B)
    (h1odd : (B 1).length % 2 = 1)
    (h3st : (B 3).length = 2 ∨ ((B 3).length = 4 ∧ stone (B 3) 3 = some .black))
    (h4ev : (B 4).length % 2 = 0) (h4le : (B 4).length ≤ 2 * b - 2)
    (h4_3 : 4 ≤ (B 4).length → stone (B 4) 3 = some .black) :
    Safe (2 * m) B := by
  let Inv : Board 5 → Prop := fun R =>
    BGtBase m b R ∧ Col0OK (R 0) ∧ Col1EvenAbove b (R 1) ∧ Supp (2 * m) (fun _ _ => False) R ∧
    (R 1).length % 2 = 1 ∧
    ((R 3).length = 2 ∨ ((R 3).length = 4 ∧ stone (R 3) 3 = some .black)) ∧
    (R 4).length % 2 = 0 ∧ (R 4).length ≤ 2 * b - 2 ∧
    (4 ≤ (R 4).length → stone (R 4) 3 = some .black)
  refine safe_of_inv2_exit Inv (fun _ h => ⟨h.1.base.tm, h.1.base.nw⟩) ?_ B
    ⟨hBG, h0, h1ab, hS, h1odd, h3st, h4ev, h4le, h4_3⟩
  intro R ⟨hBGR, h0R, h1a, hSR, h1o, h3s, h4e, h4l, h43⟩ w hw
  have hb3 := hBGR.hb3; have hbm := hBGR.hbm; have hm := hBGR.base.hm
  have hw2 : w ≠ 2 := by
    rintro rfl; change (R 2).length < 2 * m at hw; have := hBGR.base.len2; omega
  have hnw1 : ¬ HasFour (2 * m) (play R w .white) .white := by
    refine no_white_G hw hBGR.base.nw hBGR.base.nb ((hSR w hw2).2.2 hw)
      (G := fun x y => cellAtInt (2 * m) (play R w .white) x y ≠ some .white) ?_ (fun _ _ h => h)
    intro d r hcell
    rcases base_exc_cases hBGR.base hSR hcell with ⟨hd2, rfl⟩ | ⟨_, hf⟩
    · refine deadG_row0 hBGR.base (col0_odd_ne_white h0R (r := 3) (by omega) (by decide)) ?_ hd2
      by_cases h4g : 4 ≤ (R 4).length
      · exact Or.inl (cell_black_ne_white (c := 4) (r := 3) (by omega) (h43 h4g))
      · exact Or.inl (cell_above_ne_white (c := 4) (r := 3) (Or.inl (by omega)))
    · exact hf.elim
  refine ⟨hnw1, Or.inr ?_⟩
  rcases Grand.Cross.five w with rfl | rfl | rfl | rfl | rfl
  · -- w = 0: cover 0
    have hw_lt : (R 0).length < 2 * m := hw
    have he : Legal (2 * m) (play R 0 .white) 0 := by
      change (play R 0 .white 0).length < 2 * m; rw [play_len]; simp; have := h0R.1; omega
    refine ⟨0, he, ?_⟩
    by_cases hwin : HasFour (2 * m) (play (play R 0 .white) 0 .black) .black
    · exact Or.inl hwin
    refine Or.inr (Or.inr ⟨bgtBase_step2 hBGR hw he hnw1 hwin,
      by rw [play_eq, play_eq]; exact col0OK_cover h0R,
      by rw [play_ne _ _ _ _ (by decide), play_ne _ _ _ _ (by decide)]; exact h1a,
      supp_cover hSR (by decide) hw, by rw [play2_len]; simp; omega, ?_,
      by rw [play2_len]; simp; omega, by rw [play2_len]; simp; omega,
      fun h => by rw [play2_len] at h; simp at h; exact stone_play2_mono (h43 h)⟩)
    rcases h3s with h32 | ⟨h34, hb33⟩
    · exact Or.inl (by rw [play2_len]; simp; omega)
    · exact Or.inr ⟨by rw [play2_len]; simp; omega, stone_play2_mono hb33⟩
  · -- w = 1: cover 1, or if col 1 fills -> PRESERVE_4_TO_N / win / CEIL_22_AFTER_B42!
    by_cases hfull : (R 1).length + 1 = 2 * m
    · have he : Legal (2 * m) (play R 1 .white) 4 := by
        change (play R 1 .white 4).length < 2 * m; rw [play_ne _ _ _ _ (by decide)]; omega
      refine ⟨4, he, ?_⟩
      by_cases h4g : 4 ≤ (R 4).length
      · by_cases hwin : HasFour (2 * m) (play (play R 1 .white) 4 .black) .black
        · exact Or.inl hwin
        have hBGR' := bgtBase_step2 hBGR hw he hnw1 hwin
        have hSR' : Supp (2 * m) (fun _ _ => False) (play (play R 1 .white) 4 .black) :=
          supp_step_diff hSR (by decide) (by decide) (by decide) hw
            (fun h => by omega) (fun h => by omega)
        refine Or.inr (Or.inl (bgtd_preserve_4_to_n hBGR'
          (by rw [play_ne _ _ _ _ (by decide), play_ne _ _ _ _ (by decide)]; exact h0R)
          hSR' (Or.inl (stone_play2_mono (h43 h4g))) (by simp)
          (by rw [play2_len]; simp; omega)
          (by rw [play2_len]; simp; rcases h3s with h32 | ⟨h34, _⟩ <;> omega)
          (by rw [play2_len]; simp; omega) (by rw [play2_len]; simp; omega)
          (fun _ _ _ h => h.elim)))
      · have h4_2 : (R 4).length = 2 := by have := hBGR.base.len4; omega
        have hb42' : stone (play (play R 1 .white) 4 .black 4) 2 = some .black := by
          rw [play_eq, play_ne _ _ _ _ (by decide)]; exact stone_append_last_eq (by omega)
        rcases h3s with h32 | ⟨h34, hb33⟩
        · -- h3 = h4 = 2 -> CEIL_22_AFTER_B42!
          by_cases hwin : HasFour (2 * m) (play (play R 1 .white) 4 .black) .black
          · exact Or.inl hwin
          have hBGR' := bgtBase_step2 hBGR hw he hnw1 hwin
          have h1a' : Col1EvenAbove b (play (play R 1 .white) 4 .black 1) := by
            rw [play_ne _ _ _ _ (by decide), play_eq]; exact col1EvenAbove_white_full h1a hfull
          have hSR' : Supp (2 * m) (fun _ _ => False) (play (play R 1 .white) 4 .black) :=
            supp_step_diff hSR (by decide) (by decide) (by decide) hw
              (fun h => by omega) (fun h => by omega)
          refine Or.inr (Or.inl (bgtd_ceil22_after_b42 hBGR'
            (by rw [play_ne _ _ _ _ (by decide), play_ne _ _ _ _ (by decide)]; exact h0R)
            h1a' hSR' hb42'
            (by rw [play2_len]; simp; omega) (by rw [play2_len]; simp; omega)
            (by rw [play2_len]; simp; omega)))
        · -- h4 = 2, h3 = 4 -> B_4(2) wins immediately via (1,5),(2,4),(3,3),(4,2)!
          left
          have hb24 : stone (play (play R 1 .white) 4 .black 2) 4 = some .black := by
            have := hBGR.base.col2 4 (by omega); simpa using stone_play2_mono (w := 1) (e := 4) this
          exact win_diag_dn (x := 1) (y := 5) (by decide) (by omega)
            (stone_play2_mono (hBGR.col1_odd 5 (by omega) (by decide))) hb24
            (stone_play2_mono hb33) hb42'
    · have hw_lt : (R 1).length < 2 * m := hw
      have he : Legal (2 * m) (play R 1 .white) 1 := by
        change (play R 1 .white 1).length < 2 * m; rw [play_len]; simp; omega
      refine ⟨1, he, ?_⟩
      by_cases hwin : HasFour (2 * m) (play (play R 1 .white) 1 .black) .black
      · exact Or.inl hwin
      refine Or.inr (Or.inr ⟨bgtBase_step2 hBGR hw he hnw1 hwin,
        by rw [play_ne _ _ _ _ (by decide), play_ne _ _ _ _ (by decide)]; exact h0R,
        by rw [play_eq, play_eq]; exact col1EvenAbove_cover h1a h1o,
        supp_cover hSR (by decide) hw, by rw [play2_len]; simp; omega, ?_,
        by rw [play2_len]; simp; omega, by rw [play2_len]; simp; omega,
        fun h => by rw [play2_len] at h; simp at h; exact stone_play2_mono (h43 h)⟩)
      rcases h3s with h32 | ⟨h34, hb33⟩
      · exact Or.inl (by rw [play2_len]; simp; omega)
      · exact Or.inr ⟨by rw [play2_len]; simp; omega, stone_play2_mono hb33⟩
  · exact absurd rfl hw2
  · -- w = 3: if |3| = 2 cover B_3(3); if |3| = 4 cover B_3(5) -> ordinary_safe!
    rcases h3s with h32 | ⟨h34, hb33⟩
    · have he : Legal (2 * m) (play R 3 .white) 3 := by
        change (play R 3 .white 3).length < 2 * m; rw [play_len]; simp; omega
      refine ⟨3, he, ?_⟩
      by_cases hwin : HasFour (2 * m) (play (play R 3 .white) 3 .black) .black
      · exact Or.inl hwin
      have hb33' : stone (play (play R 3 .white) 3 .black 3) 3 = some .black := by
        rw [play_eq, play_eq]; exact stone_append2_last_eq (by omega)
      refine Or.inr (Or.inr ⟨bgtBase_step2 hBGR hw he hnw1 hwin,
        by rw [play_ne _ _ _ _ (by decide), play_ne _ _ _ _ (by decide)]; exact h0R,
        by rw [play_ne _ _ _ _ (by decide), play_ne _ _ _ _ (by decide)]; exact h1a,
        supp_cover hSR (by decide) hw, by rw [play2_len]; simp; omega,
        Or.inr ⟨by rw [play2_len]; simp; omega, hb33'⟩,
        by rw [play2_len]; simp; omega, by rw [play2_len]; simp; omega,
        fun h => by rw [play2_len] at h; simp at h; exact stone_play2_mono (h43 h)⟩)
    · have he : Legal (2 * m) (play R 3 .white) 3 := by
        change (play R 3 .white 3).length < 2 * m; rw [play_len]; simp; omega
      refine ⟨3, he, ?_⟩
      by_cases hwin : HasFour (2 * m) (play (play R 3 .white) 3 .black) .black
      · exact Or.inl hwin
      have hBGR' := bgtBase_step2 hBGR hw he hnw1 hwin
      have hb35' : stone (play (play R 3 .white) 3 .black 3) 5 = some .black := by
        rw [play_eq, play_eq]; exact stone_append2_last_eq (by omega)
      exact Or.inr (Or.inl (ordinary_safe hBGR'.base (supp_cover hSR (by decide) hw)
        (Or.inr ⟨hb35', by simp⟩)
        (Or.inr (Or.inr ⟨hBGR'.col1_odd 5 (by omega) (by decide), stone_play2_mono hb33, by simp⟩))
        (fun _ _ _ h => h.elim)))
  · -- w = 4: if |4| < 2b - 2 cover 4; if |4| = 2b - 2 switch (b ≥ 4 -> SW_B4_WAIT, b = 3 -> SW_B3_3ODD)!
    by_cases h4lt : (R 4).length < 2 * b - 2
    · have he : Legal (2 * m) (play R 4 .white) 4 := by
        change (play R 4 .white 4).length < 2 * m; rw [play_len]; simp; omega
      refine ⟨4, he, ?_⟩
      by_cases hwin : HasFour (2 * m) (play (play R 4 .white) 4 .black) .black
      · exact Or.inl hwin
      refine Or.inr (Or.inr ⟨bgtBase_step2 hBGR hw he hnw1 hwin,
        by rw [play_ne _ _ _ _ (by decide), play_ne _ _ _ _ (by decide)]; exact h0R,
        by rw [play_ne _ _ _ _ (by decide), play_ne _ _ _ _ (by decide)]; exact h1a,
        supp_cover hSR (by decide) hw, by rw [play2_len]; simp; omega, ?_,
        by rw [play2_len]; simp; omega, by rw [play2_len]; simp; omega, ?_⟩)
      · rcases h3s with h32 | ⟨h34, hb33⟩
        · exact Or.inl (by rw [play2_len]; simp; omega)
        · exact Or.inr ⟨by rw [play2_len]; simp; omega, stone_play2_mono hb33⟩
      · intro h4g'
        by_cases h4g : 4 ≤ (R 4).length
        · exact stone_play2_mono (h43 h4g)
        · have h4_2 : (R 4).length = 2 := by have := hBGR.base.len4; omega
          rw [play_eq, play_eq]; exact stone_append2_last_eq (by omega)
    · -- |4| = 2b - 2 ≥ 4, so B_4(3) and B_4(2b - 3) are present!
      have h4eq : (R 4).length = 2 * b - 2 := by omega
      have hb43 : stone (R 4) 3 = some .black := h43 (by omega)
      by_cases hb_3 : b = 3
      · subst hb_3
        -- Switch for b = 3: play col 3 -> SW_B3_3ODD!
        have he : Legal (2 * m) (play R 4 .white) 3 := by
          change (play R 4 .white 3).length < 2 * m; rw [play_ne _ _ _ _ (by decide)]
          rcases h3s with h32 | ⟨h34, _⟩ <;> omega
        refine ⟨3, he, ?_⟩
        by_cases hwin : HasFour (2 * m) (play (play R 4 .white) 3 .black) .black
        · exact Or.inl hwin
        have hBGR' := bgtBase_step2 hBGR hw he hnw1 hwin
        have hSR' : Supp (2 * m) (fun c r => c = 4 ∧ r = 5) (play (play R 4 .white) 3 .black) :=
          supp_step_diff (supp_mono (fun _ _ _ h => h.elim) hSR) (by decide) (by decide) (by decide) hw
            (fun _ => ⟨rfl, by omega⟩)
            (fun _ => suppCol_top_ne_white (hSR 4 (by decide)) hw (by simp))
        refine Or.inr (Or.inl (bgtd_sw_b3_3odd hBGR'
          (by rw [play_ne _ _ _ _ (by decide), play_ne _ _ _ _ (by decide)]; exact h0R)
          (by rw [play_ne _ _ _ _ (by decide), play_ne _ _ _ _ (by decide)]; exact h1a)
          hSR' (stone_play2_mono hb43)
          (by rw [play2_len]; simp; omega)
          (by rw [play2_len]; simp; rcases h3s with h32 | ⟨h34, _⟩ <;> omega)
          (by rw [play2_len]; simp; omega)
          (fun h => by
            rw [play2_len] at h; simp at h
            rw [play_eq, play_ne _ _ _ _ (by decide)]; exact stone_append_last_eq (by omega))
          (fun h => by
            rw [play2_len] at h; simp at h
            rcases h3s with h32 | ⟨h34, _⟩
            · omega
            · rw [play_eq, play_ne _ _ _ _ (by decide)]; exact stone_append_last_eq (by omega))
          (fun h => by
            rw [play2_len] at h; simp at h
            rcases h3s with h32 | ⟨h34, _⟩ <;> omega)))
      · -- Switch for b ≥ 4: play col 1 -> SW_B4_WAIT!
        have hb4 : 4 ≤ b := by omega
        have h1lt : (R 1).length < 2 * m := by have := hBGR.base.valid 1; omega
        have hb4m3 : stone (R 4) (2 * b - 3) = some .black := by
          have ht := suppCol_top_black (hSR 4 (by decide)) hw (by omega) (by simp)
          have e : (R 4).length - 1 = 2 * b - 3 := by omega
          rwa [e] at ht
        have he : Legal (2 * m) (play R 4 .white) 1 := by
          change (play R 4 .white 1).length < 2 * m; rw [play_ne _ _ _ _ (by decide)]; exact h1lt
        refine ⟨1, he, ?_⟩
        by_cases hwin : HasFour (2 * m) (play (play R 4 .white) 1 .black) .black
        · exact Or.inl hwin
        have hBGR' := bgtBase_step2 hBGR hw he hnw1 hwin
        have hSR' : Supp (2 * m) (fun c r => c = 4 ∧ r = 2 * b - 1)
            (play (play R 4 .white) 1 .black) :=
          supp_step_diff (supp_mono (fun _ _ _ h => h.elim) hSR) (by decide) (by decide) (by decide) hw
            (fun _ => ⟨rfl, by omega⟩)
            (fun _ => suppCol_top_ne_white (hSR 4 (by decide)) hw (by simp))
        refine Or.inr (Or.inl (bgtd_sw_b4_wait hBGR' hb4
          (by rw [play_ne _ _ _ _ (by decide), play_ne _ _ _ _ (by decide)]; exact h0R)
          hSR' (stone_play2_mono hb43) (stone_play2_mono hb4m3)
          (by rw [play2_len]; simp; omega)
          (by rw [play2_len]; simp; rcases h3s with h32 | ⟨h34, _⟩ <;> omega)
          (by rw [play2_len]; simp; rcases h3s with h32 | ⟨h34, _⟩ <;> omega) ?_
          (by rw [play2_len]; simp; omega)))
        intro r hr ho
        rw [play_ne _ _ _ _ (by decide), play_ne _ _ _ _ (by decide)] at hr ⊢
        rcases h3s with h32 | ⟨h34, hb33⟩
        · have hr1 : r = 1 := by omega
          subst hr1; exact hBGR.base.b3_1
        · have hr13 : r = 1 ∨ r = 3 := by omega
          rcases hr13 with rfl | rfl
          · exact hBGR.base.b3_1
          · exact hb33

/-- **Main Theorem 2 (`GroupBGt` Analytic Safety)**:
    For every `m ≥ 4` and every bounded `GroupBGt` seed `s = (a, b, c, d)` with
    `a ≤ 1`, `3 ≤ b < m`, `1 ≤ d < b`, and `c = 1 ∨ (c = 2 ∧ a = 1 ∧ 3 ≤ d)`,
    Black avoids loss from `capped m s`. -/
theorem bgtd_safe {m : Nat} (hm : 4 ≤ m) {s : Seed} (hb : bounded m s)
    (h : s.a ≤ 1 ∧ 3 ≤ s.b ∧ s.b < m ∧ 1 ≤ s.d ∧ s.d < s.b ∧
         (s.c = 1 ∨ (s.c = 2 ∧ s.a = 1 ∧ 3 ≤ s.d))) :
    CanAvoidLoss (2 * m) .black (capped m s) := by
  obtain ⟨ha1, hb3, hbm, hd1, hdb, hc12⟩ := h
  have _ := hb
  have hc_lo : 1 ≤ s.c := by rcases hc12 with h1 | ⟨h2, _, _⟩ <;> omega
  have hc_hi : s.c ≤ 2 := by rcases hc12 with h1 | ⟨h2, _, _⟩ <;> omega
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
  have hl1 : Legal (2 * m) (capped m s) 1 := by
    change (capped m s 1).length < 2 * m; omega
  apply safe_black_step htm0 hl1
  let B1 := play (capped m s) 1 .black
  have hnw1 : ¬ HasFour (2 * m) B1 .white :=
    fun hf => capped_no_white_four m s (hasFour_play_other (by decide) hf)
  by_cases hwin1 : HasFour (2 * m) B1 .black
  · exact fun k => safeFor_of_blackFour hnw1 hwin1 k
  have hB1 : Base m B1 := {
    hm := by omega
    valid := play_valid hval0 hl1
    tm := toMove_play_black htm0 1
    nw := hnw1
    nb := hwin1
    len2 := by dsimp [B1]; rw [play_ne _ _ _ _ (by decide)]; exact hlen2
    col2 := by
      intro r hr; dsimp [B1]; rw [play_ne _ _ _ _ (by decide)]
      simpa using capped_stone m s 2 r (by rw [hlen2]; exact hr)
    b1_1 := by
      dsimp [B1]; rw [play_eq, stone_append_old (by omega)]
      simpa using capped_side_stone m s 1 1 (by decide) (by omega)
    b1_3 := by
      dsimp [B1]; rw [play_eq, stone_append_old (by omega)]
      simpa using capped_side_stone m s 1 3 (by decide) (by omega)
    b3_1 := by
      dsimp [B1]; rw [play_ne _ _ _ _ (by decide)]
      simpa using capped_side_stone m s 3 1 (by decide) (by omega)
    b4_1 := by
      dsimp [B1]; rw [play_ne _ _ _ _ (by decide)]
      simpa using capped_side_stone m s 4 1 (by decide) (by omega)
    len1 := by dsimp [B1]; rw [play_len]; simp; omega
    len3 := by dsimp [B1]; rw [play_ne _ _ _ _ (by decide)]; omega
    len4 := by dsimp [B1]; rw [play_ne _ _ _ _ (by decide)]; omega
  }
  have hBG1 : BGtBase m s.b B1 := {
    base := hB1
    hb3 := hb3
    hbm := hbm
    col1_odd := by
      intro r hr hodd
      dsimp [B1]; rw [play_eq, stone_append_old (by omega)]
      have hs := capped_side_stone m s 1 r (by decide) (by omega)
      rw [if_neg (by omega)] at hs; exact hs
    b1_n := by
      dsimp [B1]; rw [play_eq]; exact stone_append_last_eq (by omega)
  }
  have h01 : Col0OK (B1 0) := by
    dsimp [B1]; rw [play_ne _ _ _ _ (by decide)]
    exact ⟨by omega, fun r hr => capped_side_stone m s 0 r (by decide) hr⟩
  have h1ab : Col1EvenAbove s.b (B1 1) := by
    intro r hge hlt _
    dsimp [B1] at hlt ⊢
    rw [play_len] at hlt; simp at hlt
    rw [play_eq]; exact stone_append_last_eq (by omega)
  have hS1 : Supp (2 * m) (fun _ _ => False) B1 := by
    intro c hc2
    by_cases hc1 : c = 1
    · subst hc1; exact suppCol_black (capped_suppCol m s _ 1 (by decide) (by omega))
    · exact suppCol_eq (play_ne _ _ _ _ hc1)
        (capped_suppCol m s _ c hc2 (by
          rcases Grand.Cross.five c with rfl | rfl | rfl | rfl | rfl <;>
            first | exact absurd rfl hc2 | exact absurd rfl hc1 | omega))
  refine bgtd_open hBG1 h01 h1ab hS1 (by rw [play_len]; simp; omega) ?_
    (by rw [play_ne _ _ _ _ (by decide)]; omega)
    (by rw [play_ne _ _ _ _ (by decide)]; omega) ?_
  · rcases hc12 with hc1 | ⟨hc2, _, _⟩
    · exact Or.inl (by rw [play_ne _ _ _ _ (by decide)]; omega)
    · refine Or.inr ⟨by rw [play_ne _ _ _ _ (by decide)]; omega, ?_⟩
      rw [play_ne _ _ _ _ (by decide)]
      simpa using capped_side_stone m s 3 3 (by decide) (by omega)
  · intro h4g
    rw [play_ne _ _ _ _ (by decide)] at h4g ⊢
    simpa using capped_side_stone m s 4 3 (by decide) (by omega)

#print axioms bgtd_safe
end Grand.Obstructions
