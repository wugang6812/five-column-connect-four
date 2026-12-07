import C4W5.Edge.ObstructionCount
import Mathlib.Tactic.FinCases

/-!
# Pure-Cover Reachability of Centre-Capped Obstruction Roots (`ObstructionReach`)

Proves analytically for every `m ≥ 1` and every bounded seed `s = (a, b, c, d)` with
`0 ≤ a, b, c, d ≤ m` that `Grand.Obstructions.capped m s` is reachable from the empty
board (starting with Black's centre opening `B2`, followed by pure same-column covering
by Black on every White move, ending with White's capping move in column `2`), with
every intermediate position legal, valid, and strictly free of premature four-in-a-rows
for both players.
-/
namespace Grand.Obstructions
open Connect4 (Player opponent)
open Connect4.NarrowBoards
open Grand.Passive (Seed side)
set_option maxHeartbeats 2000000
set_option linter.deprecated false

/-- Color prescribed by pure same-column covering after Black opens in column `2`:
    column `2` alternates `B, W, B, W, ...`; side columns `0, 1, 3, 4` alternate `W, B, W, B, ...`. -/
def coverColor (c : Fin 5) (r : Nat) : Player :=
  if (c.val = 2) ↔ (r % 2 = 0) then .black else .white

/-- Board invariant preserved at every prefix of pure-cover play after `B2`. -/
def PureCoverState (m : Nat) (B : Board 5) : Prop :=
  Valid (2 * m) B ∧
  ∀ (c : Fin 5) (r : Nat), r < (B c).length → stone (B c) r = some (coverColor c r)

private theorem coverColor_eq_iff (c₁ c₂ : Fin 5) (r₁ r₂ : Nat) :
    coverColor c₁ r₁ = coverColor c₂ r₂ ↔
      (((c₁.val = 2) ↔ (r₁ % 2 = 0)) ↔ ((c₂.val = 2) ↔ (r₂ % 2 = 0))) := by
  unfold coverColor
  by_cases h₁ : (c₁.val = 2) ↔ (r₁ % 2 = 0) <;>
    by_cases h₂ : (c₂.val = 2) ↔ (r₂ % 2 = 0) <;>
    simp [h₁, h₂]

private theorem pure_cover_cell {m : Nat} {B : Board 5} (inv : PureCoverState m B)
    {x y : Int} {p : Player} (hs : cellAtInt (2 * m) B x y = some p) :
    ∃ c : Fin 5, x = (c.val : Int) ∧ 0 ≤ y ∧ y < (2 * m : Int) ∧
      coverColor c y.toNat = p := by
  obtain ⟨c, rfl, hy, hH, hst⟩ := cellAtInt_some hs
  have hlt := stone_bound (B c) y.toNat p hst
  have hcov := inv.2 c y.toNat hlt
  rw [hcov] at hst
  cases hst
  exact ⟨c, rfl, hy, hH, rfl⟩

private theorem pure_cover_noDir {m : Nat} {B : Board 5} (inv : PureCoverState m B)
    (p : Player) (x y dx dy : Int)
    (dir : (dx = 0 ∧ dy = 1) ∨ (dx = 1 ∧ (dy = 0 ∨ dy = 1 ∨ dy = -1))) :
    ¬ HasFourDir (2 * m) B p x y dx dy := by
  intro hd
  obtain ⟨c0, hx0, hy0, _, hp0⟩ := pure_cover_cell inv (by simpa using hd 0)
  obtain ⟨c1, hx1, hy1, _, hp1⟩ := pure_cover_cell inv (by simpa using hd 1)
  obtain ⟨c2, hx2, hy2, _, hp2⟩ := pure_cover_cell inv (by simpa using hd 2)
  obtain ⟨c3, hx3, hy3, _, hp3⟩ := pure_cover_cell inv (by simpa using hd 3)
  have h01 := (coverColor_eq_iff c0 c1 _ _).mp (hp0.trans hp1.symm)
  have h12 := (coverColor_eq_iff c1 c2 _ _).mp (hp1.trans hp2.symm)
  have h23 := (coverColor_eq_iff c2 c3 _ _).mp (hp2.trans hp3.symm)
  rcases dir with ⟨rfl, rfl⟩ | ⟨rfl, rfl | rfl | rfl⟩
  · -- Vertical: same column, consecutive rows have opposite parity.
    have : c0.val = c1.val := by omega
    have : (y + 1).toNat = y.toNat + 1 := by omega
    omega
  · -- Horizontal: `x ∈ {0, 1}`, so `{c1, c2}` always pairs column `2` with `1` or `3` at row `y`.
    have : c0.val < 5 := c0.isLt
    have : c3.val < 5 := c3.isLt
    have : c1.val = c0.val + 1 := by omega
    have : c2.val = c0.val + 2 := by omega
    have : c0.val = 0 ∨ c0.val = 1 := by omega
    rcases this with h | h <;> omega
  · -- Diagonal `(+1, +1)`: if `x = 0` then `(c0, c1) = (0, 1)` (both ≠ 2, consecutive rows);
    -- if `x = 1` then `(c2, c3) = (3, 4)` (both ≠ 2, consecutive rows).
    have : c0.val < 5 := c0.isLt
    have : c3.val < 5 := c3.isLt
    have : c1.val = c0.val + 1 := by omega
    have : c2.val = c0.val + 2 := by omega
    have : c3.val = c0.val + 3 := by omega
    have : (y + 1).toNat = y.toNat + 1 := by omega
    have : (y + 3).toNat = (y + 2).toNat + 1 := by omega
    have : c0.val = 0 ∨ c0.val = 1 := by omega
    rcases this with h | h <;> omega
  · -- Anti-diagonal `(+1, -1)`: same two adjacent side-column pairs with consecutive rows.
    have : c0.val < 5 := c0.isLt
    have : c3.val < 5 := c3.isLt
    have : c1.val = c0.val + 1 := by omega
    have : c2.val = c0.val + 2 := by omega
    have : c3.val = c0.val + 3 := by omega
    have : y.toNat = (y + -1).toNat + 1 := by omega
    have : (y + 2 * -1).toNat = (y + 3 * -1).toNat + 1 := by omega
    have : c0.val = 0 ∨ c0.val = 1 := by omega
    rcases this with h | h <;> omega

/-- No four-in-a-row of either color can exist on any board satisfying `PureCoverState`. -/
theorem pure_cover_no_four {m : Nat} {B : Board 5} (inv : PureCoverState m B) (p : Player) :
    ¬ HasFour (2 * m) B p := by
  rintro (⟨x, y, hd⟩ | ⟨x, y, hd⟩ | ⟨x, y, hd⟩ | ⟨x, y, hd⟩)
  all_goals exact pure_cover_noDir inv p x y _ _ (by decide) hd

/-- A legal, premature-win-free play sequence from `B` to `B'` where each move is
    made by `toMove` on a non-terminal board. -/
inductive LegalPlay (H : Nat) : Board 5 → List (Fin 5) → Board 5 → Prop
  | nil {B : Board 5} : LegalPlay H B [] B
  | cons {B B' : Board 5} {c : Fin 5} {cs : List (Fin 5)}
      (nw : ¬ HasFour H B .white) (nb : ¬ HasFour H B .black)
      (hl : Legal H B c)
      (rest : LegalPlay H (play B c (toMove B)) cs B') :
      LegalPlay H B (c :: cs) B'

theorem LegalPlay.append {H : Nat} {B₁ B₂ B₃ : Board 5} {u v : List (Fin 5)}
    (hu : LegalPlay H B₁ u B₂) (hv : LegalPlay H B₂ v B₃) :
    LegalPlay H B₁ (u ++ v) B₃ := by
  induction hu with
  | nil => exact hv
  | cons nw nb hl _ ih => exact .cons nw nb hl (ih hv)

/-- Pure-cover play from a White-to-move board: White plays any legal column `w` and
    Black immediately covers the same column `w`, optionally ending with a single White
    move `w` (such as capping the centre column). -/
inductive PureCoverPlay (H : Nat) : Board 5 → List (Fin 5) → Board 5 → Prop
  | nil {B : Board 5} : PureCoverPlay H B [] B
  | finalWhite {B : Board 5} {w : Fin 5}
      (tm : toMove B = .white)
      (nw : ¬ HasFour H B .white) (nb : ¬ HasFour H B .black)
      (hl : Legal H B w) :
      PureCoverPlay H B [w] (play B w .white)
  | coverPair {B B' : Board 5} {w : Fin 5} {cs : List (Fin 5)}
      (tm : toMove B = .white)
      (nw : ¬ HasFour H B .white) (nb : ¬ HasFour H B .black)
      (hlW : Legal H B w)
      (nw₁ : ¬ HasFour H (play B w .white) .white)
      (nb₁ : ¬ HasFour H (play B w .white) .black)
      (hlB : Legal H (play B w .white) w)
      (rest : PureCoverPlay H (play (play B w .white) w .black) cs B') :
      PureCoverPlay H B (w :: w :: cs) B'

theorem PureCoverPlay.toLegalPlay {H : Nat} {B B' : Board 5} {cs : List (Fin 5)}
    (h : PureCoverPlay H B cs B') : LegalPlay H B cs B' := by
  induction h with
  | nil => exact .nil
  | finalWhite tm nw nb hl =>
      refine .cons nw nb hl ?_
      rw [tm]; exact .nil
  | @coverPair B₀ _ w₀ _ tm nw nb hlW nw₁ nb₁ hlB _ ih =>
      refine .cons nw nb hlW ?_
      rw [tm]
      refine .cons nw₁ nb₁ hlB ?_
      have tm₁ : toMove (play B₀ w₀ .white) = .black := by
        unfold toMove at tm ⊢
        rw [totalStones_play]
        split_ifs at tm ⊢ <;> first | rfl | omega | cases tm
      rw [tm₁]
      exact ih

theorem PureCoverPlay.append_pairs {H : Nat} {B₁ B₂ B₃ : Board 5} {u v : List (Fin 5)}
    (hu : PureCoverPlay H B₁ u B₂)
    (even : toMove B₂ = .white)
    (hv : PureCoverPlay H B₂ v B₃) :
    PureCoverPlay H B₁ (u ++ v) B₃ := by
  induction hu with
  | nil => exact hv
  | finalWhite tm _ _ _ =>
      exfalso
      unfold toMove at tm even
      rw [totalStones_play] at even
      split_ifs at tm even <;> omega
  | coverPair tm nw nb hlW nw₁ nb₁ hlB _ ih =>
      exact .coverPair tm nw nb hlW nw₁ nb₁ hlB (ih even hv)

private theorem pure_cover_step {m : Nat} {B : Board 5} (inv : PureCoverState m B)
    (c : Fin 5) (p : Player) (hl : Legal (2 * m) B c)
    (hcol : p = coverColor c (B c).length) :
    PureCoverState m (play B c p) := by
  constructor
  · exact play_valid inv.1 hl
  · intro d r hr
    by_cases hd : d = c
    · subst hd
      rw [play, Function.update_self] at hr ⊢
      rw [List.length_append, List.length_singleton] at hr
      rw [stone_append]
      by_cases hlt : r < (B d).length
      · rw [if_pos hlt]; exact inv.2 d r hlt
      · have hreq : r = (B d).length := by omega
        subst hreq
        rw [if_neg hlt, if_pos rfl, hcol]
    · rw [play, Function.update_of_ne hd] at hr ⊢
      exact inv.2 d r hr

private theorem toMove_play_pair {B : Board 5} (tm : toMove B = .white) (w : Fin 5) :
    toMove (play (play B w .white) w .black) = .white := by
  unfold toMove at tm ⊢
  rw [totalStones_play, totalStones_play]
  split_ifs at tm ⊢ <;> omega

/-- Append `k` pure-cover `(W, B)` pairs in column `w` starting from a `PureCoverState` board
    whose column `w` already has the matching parity (`(w = 2) ↔ ((B w).length % 2 = 1)`). -/
private theorem pump_column {m : Nat} (w : Fin 5) (k : Nat) :
    ∀ {B : Board 5},
      PureCoverState m B →
      toMove B = .white →
      ((w.val = 2) ↔ ((B w).length % 2 = 1)) →
      (B w).length + 2 * k ≤ 2 * m →
      ∃ cs B', PureCoverPlay (2 * m) B cs B' ∧
        PureCoverState m B' ∧
        toMove B' = .white ∧
        (B' w).length = (B w).length + 2 * k ∧
        ∀ d : Fin 5, d ≠ w → B' d = B d := by
  induction k with
  | zero =>
      intro B inv tm _ _
      exact ⟨[], B, .nil, inv, tm, by omega, fun _ _ => rfl⟩
  | succ k ih =>
      intro B inv tm hpar hroom
      have hlW : Legal (2 * m) B w := by unfold Legal; omega
      have hWcol : Player.white = coverColor w (B w).length := by
        unfold coverColor
        split_ifs with h <;> [omega; rfl]
      have inv1 : PureCoverState m (play B w .white) := pure_cover_step inv w .white hlW hWcol
      have hlen1 : (play B w .white w).length = (B w).length + 1 := by
        simp [play]
      have hlB : Legal (2 * m) (play B w .white) w := by
        unfold Legal; rw [hlen1]; omega
      have hBcol : Player.black = coverColor w (play B w .white w).length := by
        unfold coverColor; rw [hlen1]
        split_ifs with h <;> [rfl; omega]
      have inv2 : PureCoverState m (play (play B w .white) w .black) :=
        pure_cover_step inv1 w .black hlB hBcol
      have hlen2 : (play (play B w .white) w .black w).length = (B w).length + 2 := by
        simp [play]
      have tm2 : toMove (play (play B w .white) w .black) = .white := toMove_play_pair tm w
      have hpar2 : (w.val = 2) ↔ ((play (play B w .white) w .black w).length % 2 = 1) := by
        rw [hlen2]; omega
      obtain ⟨cs, B', hplay, inv', tm', hlen', hother⟩ := ih inv2 tm2 hpar2 (by omega)
      refine ⟨w :: w :: cs, B',
        .coverPair tm (pure_cover_no_four inv .white) (pure_cover_no_four inv .black)
          hlW (pure_cover_no_four inv1 .white) (pure_cover_no_four inv1 .black) hlB hplay,
        inv', tm', by omega, ?_⟩
      intro d hd
      rw [hother d hd]
      simp [play, Function.update_of_ne hd]

private theorem stone_eq_getElem (l : List Player) (r : Nat) (hr : r < l.length) :
    stone l r = some l[r] := by
  induction l generalizing r with
  | nil => cases hr
  | cons a l ih =>
      cases r with
      | zero => rfl
      | succ r => exact ih r (by simpa using hr)

private theorem board_eq_of_pure_cover {m : Nat} {s : Seed} {B : Board 5}
    (inv : PureCoverState m B)
    (hlen : ∀ c : Fin 5, (B c).length = Grand.Passive.base s m c) :
    B = capped m s := by
  funext c
  apply List.ext_getElem
  · rw [hlen c]; simp [capped, Grand.Passive.board]
  · intro r hr1 hr2
    have h1 := inv.2 c r hr1
    have h2 := Grand.Passive.stone_word s c.val (Grand.Passive.base s m c) r (by simpa [capped, Grand.Passive.board] using hr2)
    rw [stone_eq_getElem (B c) r hr1] at h1
    rw [stone_eq_getElem (Grand.Passive.word s c.val (Grand.Passive.base s m c)) r hr2] at h2
    have hcov : coverColor c r = Grand.Passive.ink s c.val r := by
      have hlt : r < Grand.Passive.base s m c := by rw [← hlen c]; exact hr1
      unfold coverColor Grand.Passive.ink Grand.Passive.colorB Grand.Passive.band
      fin_cases c <;> simp [Grand.Passive.base, Grand.Passive.side] at hlt ⊢ <;>
        (split_ifs <;> first | rfl | omega)
    rw [hcov] at h1
    exact Option.some.inj (h1.trans h2.symm)

/-- **Pure-Cover Reachability Theorem (All `m ≥ 1`, All Bounded Seeds)**:
    Every centre-capped seed board `capped m s` (`0 ≤ a, b, c, d ≤ m`) is reachable
    from the centre-opening board `play (emptyBoard 5) 2 .black` by a legal,
    premature-win-free pure-cover play sequence. -/
theorem capped_reachable (m : Nat) (hm : 1 ≤ m) (s : Seed) (hb : bounded m s) :
    ∃ moves : List (Fin 5),
      PureCoverPlay (2 * m) (play (emptyBoard 5) 2 .black) moves (capped m s) := by
  rcases hb with ⟨ha, hb', hc, hd⟩
  let B0 : Board 5 := play (emptyBoard 5) 2 .black
  have inv0 : PureCoverState m B0 := by
    refine ⟨?_, ?_⟩
    · intro c; fin_cases c <;> simp [B0, play, emptyBoard] <;> omega
    · intro c r hr
      fin_cases c <;> simp [B0, play, emptyBoard] at hr ⊢
      · have hr0 : r = 0 := by omega
        subst hr0; rfl
  have tm0 : toMove B0 = .white := by
    have htot : totalStones B0 = 1 := by
      simp [B0, totalStones, play, emptyBoard, Fin.sum_univ_five]
    simp [toMove, htot]
  have len0 : ∀ c : Fin 5, (B0 c).length = if c = 2 then 1 else 0 := by
    intro c; fin_cases c <;> simp [B0, play, emptyBoard]
  -- Phase 1: pump side columns 0, 1, 3, 4 to heights 2a, 2b, 2c, 2d.
  obtain ⟨u0, B1, p0, inv1, tm1, l10, o1⟩ :=
    pump_column (m := m) 0 s.a inv0 tm0 (by rw [len0 0]; decide) (by rw [len0 0]; simp; omega)
  have l1_eq (d : Fin 5) (hne : d ≠ 0) : (B1 d).length = (B0 d).length := by rw [o1 d hne]
  obtain ⟨u1, B2, p1, inv2, tm2, l21, o2⟩ :=
    pump_column (m := m) 1 s.b inv1 tm1
      (by rw [l1_eq 1 (by decide), len0 1]; decide)
      (by rw [l1_eq 1 (by decide), len0 1]; simp; omega)
  have l2_eq (d : Fin 5) (h0 : d ≠ 0) (h1 : d ≠ 1) : (B2 d).length = (B0 d).length := by
    rw [o2 d h1, o1 d h0]
  obtain ⟨u3, B3, p3, inv3, tm3, l33, o3⟩ :=
    pump_column (m := m) 3 s.c inv2 tm2
      (by rw [l2_eq 3 (by decide) (by decide), len0 3]; decide)
      (by rw [l2_eq 3 (by decide) (by decide), len0 3]; simp; omega)
  have l3_eq (d : Fin 5) (h0 : d ≠ 0) (h1 : d ≠ 1) (h3 : d ≠ 3) : (B3 d).length = (B0 d).length := by
    rw [o3 d h3, o2 d h1, o1 d h0]
  obtain ⟨u4, B4, p4, inv4, tm4, l44, o4⟩ :=
    pump_column (m := m) 4 s.d inv3 tm3
      (by rw [l3_eq 4 (by decide) (by decide) (by decide), len0 4]; decide)
      (by rw [l3_eq 4 (by decide) (by decide) (by decide), len0 4]; simp; omega)
  -- Phase 2: pump centre column 2 from height 1 to 2m - 1, then cap with White at 2m.
  have l42 : (B4 2).length = 1 := by
    rw [o4 2 (by decide), o3 2 (by decide), o2 2 (by decide), o1 2 (by decide), len0 2]; rfl
  obtain ⟨u2, B5, p2, inv5, tm5, l52, o5⟩ :=
    pump_column (m := m) 2 (m - 1) inv4 tm4 (by rw [l42]; decide) (by rw [l42]; omega)
  have l52' : (B5 2).length = 2 * m - 1 := by omega
  have hlCap : Legal (2 * m) B5 2 := by unfold Legal; omega
  have hCapCol : Player.white = coverColor 2 (B5 2).length := by
    unfold coverColor; rw [l52']
    split_ifs with h <;> [omega; rfl]
  have inv6 : PureCoverState m (play B5 2 .white) := pure_cover_step inv5 2 .white hlCap hCapCol
  have hlen6 : ∀ c : Fin 5, (play B5 2 .white c).length = Grand.Passive.base s m c := by
    intro c
    rcases Grand.Cross.five c with rfl | rfl | rfl | rfl | rfl
    · simp only [play, Function.update_of_ne (by decide : (0 : Fin 5) ≠ 2)]
      rw [o5 0 (by decide), o4 0 (by decide), o3 0 (by decide), o2 0 (by decide), l10, len0 0]
      simp [Grand.Passive.base, Grand.Passive.side]
    · simp only [play, Function.update_of_ne (by decide : (1 : Fin 5) ≠ 2)]
      rw [o5 1 (by decide), o4 1 (by decide), o3 1 (by decide), l21, l1_eq 1 (by decide), len0 1]
      simp [Grand.Passive.base, Grand.Passive.side]
    · simp only [play, Function.update_self, List.length_append, List.length_singleton]
      simp [Grand.Passive.base]; omega
    · simp only [play, Function.update_of_ne (by decide : (3 : Fin 5) ≠ 2)]
      rw [o5 3 (by decide), o4 3 (by decide), l33, l2_eq 3 (by decide) (by decide), len0 3]
      simp [Grand.Passive.base, Grand.Passive.side]
    · simp only [play, Function.update_of_ne (by decide : (4 : Fin 5) ≠ 2)]
      rw [o5 4 (by decide), l44, l3_eq 4 (by decide) (by decide) (by decide), len0 4]
      simp [Grand.Passive.base, Grand.Passive.side]
  have heq : play B5 2 .white = capped m s := board_eq_of_pure_cover inv6 hlen6
  have pCap : PureCoverPlay (2 * m) B5 [2] (capped m s) := by
    rw [← heq]
    exact .finalWhite tm5 (pure_cover_no_four inv5 .white) (pure_cover_no_four inv5 .black) hlCap
  exact ⟨u0 ++ u1 ++ u3 ++ u4 ++ u2 ++ [2],
    ((((p0.append_pairs tm1 p1).append_pairs tm2 p3).append_pairs tm3 p4).append_pairs tm4 p2).append_pairs tm5 pCap⟩

/-- Corollary: `capped m s` is reachable from `emptyBoard 5` via opening `2 :: moves`,
    is `Valid (2 * m)`, has Black to move, and has no premature four-in-a-row. -/
theorem capped_reachable_from_empty (m : Nat) (hm : 1 ≤ m) (s : Seed) (hb : bounded m s) :
    ∃ moves : List (Fin 5),
      LegalPlay (2 * m) (emptyBoard 5) (2 :: moves) (capped m s) ∧
      Valid (2 * m) (capped m s) ∧
      toMove (capped m s) = .black ∧
      ¬ HasFour (2 * m) (capped m s) .white ∧
      ¬ HasFour (2 * m) (capped m s) .black := by
  obtain ⟨moves, hpc⟩ := capped_reachable m hm s hb
  have hEmptyInv : PureCoverState m (emptyBoard 5) :=
    ⟨fun _ => by simp [emptyBoard], fun _ _ hr => by simp [emptyBoard] at hr⟩
  have tmEmpty : toMove (emptyBoard 5) = .black := by
    simp [toMove, totalStones, emptyBoard]
  have hl0 : Legal (2 * m) (emptyBoard 5) 2 := by simp [Legal, emptyBoard]; omega
  have hplay : LegalPlay (2 * m) (emptyBoard 5) (2 :: moves) (capped m s) := by
    refine .cons (pure_cover_no_four hEmptyInv .white) (pure_cover_no_four hEmptyInv .black) hl0 ?_
    rw [tmEmpty]
    exact hpc.toLegalPlay
  have invCap : PureCoverState m (capped m s) := by
    rcases hb with ⟨ha, hb', hc, hd⟩
    refine ⟨?_, ?_⟩
    · intro c; fin_cases c <;> simp [capped, Grand.Passive.board, Grand.Passive.base, Grand.Passive.side] <;> omega
    · intro c r hr
      simp only [capped, Grand.Passive.board, Grand.Passive.word_length] at hr
      change stone (Grand.Passive.word s c.val (Grand.Passive.base s m c)) r = some (coverColor c r)
      rw [Grand.Passive.stone_word s c.val (Grand.Passive.base s m c) r hr]
      congr 1
      unfold coverColor Grand.Passive.ink Grand.Passive.colorB Grand.Passive.band
      fin_cases c <;> simp [Grand.Passive.base, Grand.Passive.side] at hr ⊢ <;>
        (split_ifs <;> first | rfl | omega)
  have tmCap : toMove (capped m s) = .black := by
    have htot : totalStones (capped m s) = 2 * (s.a + s.b + m + s.c + s.d) := by
      simp [totalStones, Fin.sum_univ_five, capped, Grand.Passive.board,
            Grand.Passive.base, Grand.Passive.side]
      omega
    simp [toMove, htot]
  exact ⟨moves, hplay, invCap.1, tmCap, pure_cover_no_four invCap .white, pure_cover_no_four invCap .black⟩

#print axioms pure_cover_no_four
#print axioms capped_reachable
#print axioms capped_reachable_from_empty
end Grand.Obstructions
