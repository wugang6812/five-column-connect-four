import C4W5.Base.Steps
import C4W5.Base.Mirror
import C4W5.Odd.ZoneFastGen

/-!
# Shared Core Helpers for the Compact 5-Column Odd-Height Draw Proof

Provides:
- Height monotonicity (`four_under`) and executable 4-in-a-row checking (`checkLineAt`, `hasFourBool`).
- Color-polymorphic `CanAvoidLoss` step lemmas and opponent-stone erasure (`erase_other`).
- Monomorphic `CTree` certificate wrappers built directly on `C4W5.Odd.ZoneFastGen`.
- Bit-packed balanced BST decoders (`read76`, `read84`) and canonical 5-column opening positions.
-/

namespace C4W5.OddCompact
open Connect4 (Player opponent opponent_involutive)
open Connect4.NarrowBoards C4W5 C4W5Gen

/-! ### 1. Basic Board and Four-in-a-Row Lemmas -/

theorem four_under {w M H : Nat} {B : Board w} {p : Player} (v : Valid M B)
    (t : HasFour H B p) : HasFour M B p := by
  have dir (x y dx dy : Int) (d : HasFourDir H B p x y dx dy) :
      HasFourDir M B p x y dx dy := by
    intro k
    obtain ⟨c, e, l, _, a⟩ := cellAtInt_some (d k)
    have hb := stone_bound _ _ _ a
    have hv := v c
    rw [e, cellAtInt_fin _ _ _ l (by omega)]
    exact a
  rcases t with ⟨x, y, d⟩ | ⟨x, y, d⟩ | ⟨x, y, d⟩ | ⟨x, y, d⟩
  · exact .inl ⟨x, y, dir _ _ _ _ d⟩
  · exact .inr (.inl ⟨x, y, dir _ _ _ _ d⟩)
  · exact .inr (.inr (.inl ⟨x, y, dir _ _ _ _ d⟩))
  · exact .inr (.inr (.inr ⟨x, y, dir _ _ _ _ d⟩))

theorem shiftHeight {w G H : Nat} {R V : Board w} {p : Player}
    (same : ∀ k y, y < H → stone (R k) y = some p → stone (V k) y = some p)
    (big : H ≤ G) (t : HasFour H R p) : HasFour G V p := by
  have dir (x y dx dy : Int) (d : HasFourDir H R p x y dx dy) :
      HasFourDir G V p x y dx dy := by
    intro k
    obtain ⟨c, e, l, u, v⟩ := cellAtInt_some (d k)
    rw [e, cellAtInt_fin _ _ _ l (by omega)]
    exact same c _ (by omega) v
  rcases t with ⟨x, y, d⟩ | ⟨x, y, d⟩ | ⟨x, y, d⟩ | ⟨x, y, d⟩
  · exact .inl ⟨x, y, dir _ _ _ _ d⟩
  · exact .inr (.inl ⟨x, y, dir _ _ _ _ d⟩)
  · exact .inr (.inr (.inl ⟨x, y, dir _ _ _ _ d⟩))
  · exact .inr (.inr (.inr ⟨x, y, dir _ _ _ _ d⟩))

theorem erase_other {w H : Nat} {R : Board w} {j : Fin w} {p q : Player}
    (hne : p ≠ q) (h : HasFour H (play R j p) q) : HasFour H R q := by
  refine shiftHeight ?_ le_rfl h
  intro c y _ hs
  by_cases e : c = j
  · subst c
    rw [play_eq] at hs
    exact stone_append_other hne hs
  · rwa [play_ne _ _ _ _ e] at hs

theorem erase_other_black {w H : Nat} {R : Board w} {j : Fin w}
    (h : HasFour H (play R j .white) .black) : HasFour H R .black :=
  erase_other (by decide) h

theorem erase_other_white {w H : Nat} {R : Board w} {j : Fin w}
    (h : HasFour H (play R j .black) .white) : HasFour H R .white :=
  erase_other (by decide) h

theorem player_ne_opponent (p : Player) : p ≠ opponent p := by
  cases p <;> decide

theorem opponent_ne_player (p : Player) : opponent p ≠ p := by
  cases p <;> decide

/-! ### 2. Executable 4-in-a-Row Checker -/

def checkLineAt {w : Nat} (H : Nat) (B : Board w) (p : Player) (x y dx dy : Int) : Bool :=
  (List.finRange 4).all fun k : Fin 4 =>
    let cx := x + (k : Int) * dx
    let cy := y + (k : Int) * dy
    if _ : 0 ≤ cx ∧ cx < (w : Int) ∧ 0 ≤ cy ∧ cy < (H : Int) then
      stone (B ⟨cx.toNat, by omega⟩) cy.toNat == some p
    else false

theorem checkLineAt_sound {w H : Nat} {B : Board w} {p : Player} {x y dx dy : Int}
    (h : checkLineAt H B p x y dx dy = true) : HasFourDir H B p x y dx dy := by
  unfold checkLineAt at h
  simp only [List.all_eq_true, List.mem_finRange, forall_const] at h
  intro k
  have hk := h k
  by_cases h1 : 0 ≤ x + (k : Int) * dx ∧ x + (k : Int) * dx < (w : Int) ∧
      0 ≤ y + (k : Int) * dy ∧ y + (k : Int) * dy < (H : Int)
  · rw [dite_eq_left h1, beq_iff_eq] at hk
    have hi : (⟨(x + (k : Int) * dx).toNat, by omega⟩ : Fin w).val = x + (k : Int) * dx := by
      simp [Int.toNat_of_nonneg h1.1]
    rw [← hi, cellAtInt_fin _ _ _ h1.2.2.1 h1.2.2.2]
    exact hk
  · rw [dite_eq_right h1] at hk
    cases hk

def hasFourBool {w : Nat} (H : Nat) (B : Board w) (p : Player) : Bool :=
  (List.finRange w).any fun x =>
    (List.range H).any fun y =>
      checkLineAt H B p x.val y 0 1 ||
      checkLineAt H B p x.val y 1 0 ||
      checkLineAt H B p x.val y 1 1 ||
      checkLineAt H B p x.val y 1 (-1)

theorem hasFourBool_complete {w H : Nat} {B : Board w} {p : Player}
    (h : HasFour H B p) : hasFourBool H B p = true := by
  have dir_true (x y dx dy : Int) (d : HasFourDir H B p x y dx dy)
      (hdir : (dx = 0 ∧ dy = 1) ∨ (dx = 1 ∧ dy = 0) ∨ (dx = 1 ∧ dy = 1) ∨ (dx = 1 ∧ dy = -1)) :
      hasFourBool H B p = true := by
    obtain ⟨ix, hix, hlo0, hhi0, _⟩ := cellAtInt_some (d 0)
    simp only [Fin.val_zero, Int.ofNat_zero, zero_mul, add_zero] at hix hlo0 hhi0
    have hchk : checkLineAt H B p ix.val (y.toNat : Int) dx dy = true := by
      unfold checkLineAt
      simp only [List.all_eq_true, List.mem_finRange, forall_const]
      intro k
      obtain ⟨ik, hik, hlok, hhik, hsk⟩ := cellAtInt_some (d k)
      have hcx : (ix.val : Int) + (k : Int) * dx = (ik.val : Int) := by rw [← hix, hik]
      have hcy : (y.toNat : Int) + (k : Int) * dy = y + (k : Int) * dy := by
        rw [Int.toNat_of_nonneg hlo0]
      have hcond : 0 ≤ (ix.val : Int) + (k : Int) * dx ∧ (ix.val : Int) + (k : Int) * dx < (w : Int) ∧
          0 ≤ (y.toNat : Int) + (k : Int) * dy ∧ (y.toNat : Int) + (k : Int) * dy < (H : Int) := by
        rw [hcx, hcy]
        exact ⟨Int.natCast_nonneg _, Int.ofNat_lt.mpr ik.isLt, hlok, hhik⟩
      rw [dite_eq_left hcond, beq_iff_eq]
      have hfin : (⟨((ix.val : Int) + (k : Int) * dx).toNat, by omega⟩ : Fin w) = ik := by
        apply Fin.ext
        dsimp only
        rw [hcx]
        simp
      rw [hfin, hcy]
      exact hsk
    unfold hasFourBool
    simp only [List.any_eq_true, List.mem_finRange, List.mem_range, true_and]
    refine ⟨ix, y.toNat, by omega, ?_⟩
    rcases hdir with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · simp only [hchk, Bool.true_or]
    · simp only [hchk, Bool.or_true, Bool.true_or]
    · simp only [hchk, Bool.or_true, Bool.true_or]
    · simp only [hchk, Bool.or_true]
  rcases h with ⟨x, y, d⟩ | ⟨x, y, d⟩ | ⟨x, y, d⟩ | ⟨x, y, d⟩
  · exact dir_true x y 0 1 d (Or.inl ⟨rfl, rfl⟩)
  · exact dir_true x y 1 0 d (Or.inr (Or.inl ⟨rfl, rfl⟩))
  · exact dir_true x y 1 1 d (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))
  · exact dir_true x y 1 (-1) d (Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩)))

theorem hasFourBool_false_sound {w H : Nat} {B : Board w} {p : Player}
    (h : hasFourBool H B p = false) : ¬ HasFour H B p :=
  fun h4 => by rw [hasFourBool_complete h4] at h; cases h

/-! ### 3. Color-Polymorphic `CanAvoidLoss` Step Lemmas -/

theorem canAvoidLoss_of_win {w H : Nat} {tgt : Player} {R : Board w}
    (safe : ¬HasFour H R (opponent tgt)) (win : HasFour H R tgt) :
    CanAvoidLoss H tgt R := by
  intro n
  cases n with
  | zero => exact safe
  | succ _ => exact ⟨safe, .inl win⟩

theorem canAvoidLoss_of_boardFull {w H : Nat} {tgt : Player} {R : Board w}
    (safe : ¬HasFour H R (opponent tgt)) (full : BoardFull H R) :
    CanAvoidLoss H tgt R := by
  intro n
  cases n with
  | zero => exact safe
  | succ _ => exact ⟨safe, .inr (.inl full)⟩

theorem canAvoidLoss_of_move {w H : Nat} {tgt : Player} {R : Board w} {j : Fin w}
    (safe : ¬HasFour H R (opponent tgt)) (tm : toMove R = tgt)
    (lj : Legal H R j) (next : CanAvoidLoss H tgt (play R j tgt)) :
    CanAvoidLoss H tgt R := by
  intro n
  cases n with
  | zero => exact safe
  | succ n =>
    refine ⟨safe, .inr (.inr ?_)⟩
    rw [tm, ite_eq_left rfl]
    exact ⟨j, lj, next n⟩

theorem canAvoidLoss_of_opp_all {w H : Nat} {tgt : Player} {R : Board w}
    (safe : ¬HasFour H R (opponent tgt)) (tm : toMove R = opponent tgt)
    (all : ∀ i, Legal H R i → CanAvoidLoss H tgt (play R i (opponent tgt))) :
    CanAvoidLoss H tgt R := by
  intro n
  cases n with
  | zero => exact safe
  | succ n =>
    refine ⟨safe, .inr (.inr ?_)⟩
    rw [tm, ite_eq_right (opponent_ne_player tgt)]
    exact fun i li => all i li n

theorem canAvoidLoss_mirror {w H : Nat} (p : Player) {R : Board w}
    (h : CanAvoidLoss H p R) : CanAvoidLoss H p (mirror R) :=
  fun k => safeFor_mirror p k R (h k)

/-! ### 4. Direct Monomorphic Wrappers Over `C4W5.Odd.ZoneFastGen` -/

def checkRealWhite (h : Nat) (t : CTree) : Nat → Bool :=
  realCheckW h .white t (fastOdd .white h)

theorem safe_real_odd_white {h : Nat} (t : CTree) (ms : List (Fin 5)) (q : Pos)
    (hr : Pos.run h Pos.empty .black ms = some q)
    (hall : treeAllOK (checkRealWhite h t) t = true)
    (hq : rmem t q = true) :
    SafeP h .white (playList (emptyBoard 5) .black ms) :=
  safeP_of_real_tree (claimOdd_realLeafSound h .white)
    (leafB := fastOdd .white h) (fun _ hf => fastOdd_sound hf) t ms q hr hall hq

def checkZoneWhite (K : Nat) (t : CTree) : Nat → Bool :=
  zoneCheckW K .white t (fastOdd .white K)

theorem safe_zone_odd_white {K H : Nat} (hpar : K % 2 = H % 2) (hKH : K + 2 ≤ H)
    (t : CTree) (ms : List (Fin 5)) (q : Pos)
    (hr : Pos.run K Pos.empty .black ms = some q)
    (hall : treeAllOK (checkZoneWhite K t) t = true)
    (ht : q.total % 2 = 0)
    (hd : discBG .black K q = true)
    (hmem : zmemG t q ⟨0, 0, 0, 0, 0⟩ = true) :
    SafeP H .white (playList (emptyBoard 5) .black ms) :=
  zone_safeP_of_tree hpar hKH
    (Leaf := fun k board => ∃ column : Fin 5, ClaimOddHyp .white k board column)
    (claimOdd_zoneLeafSound .white)
    (leafB := fastOdd .white K) (fun _ hf => fastOdd_sound hf) t ms q hr hall ht hd hmem

/-! ### 5. Bit-Packed Balanced BST Decoders (`CTree`) -/

noncomputable def read76 (b : Nat) : Nat → Nat → Nat → CTree
  | 0, _, _ => .leaf
  | n + 1, s, t =>
    if t = 0 then .leaf
    else
      let h := t / 2
      .node (read76 b n s h) ((b >>> ((s + h) * 76)) % 75557863725914323419136)
        (read76 b n (s + h + 1) (t - h - 1))

noncomputable def read84 (b : Nat) : Nat → Nat → Nat → CTree
  | 0, _, _ => .leaf
  | n + 1, s, t =>
    if t = 0 then .leaf
    else
      let h := t / 2
      .node (read84 b n s h) ((b >>> ((s + h) * 84)) % (2 ^ 84))
        (read84 b n (s + h + 1) (t - h - 1))

/-! ### 6. Canonical 5-Column Opening Positions -/

def first (i : Fin 5) : Board 5 := play (emptyBoard 5) i .black
def rootBlackB1 : Board 5 := play (emptyBoard 5) 1 .black
def rootWhiteB2 : Board 5 := play (play (emptyBoard 5) 2 .black) 1 .white
def rootWhiteB0 : Board 5 := play (play (emptyBoard 5) 0 .black) 3 .white
def seed : Board 5 := play (play (emptyBoard 5) 1 .black) 2 .white
def third (i : Fin 5) : Board 5 := play seed i .black
def fourth (i j : Fin 5) : Board 5 := play (third i) j .white
def fifth (i j c : Fin 5) : Board 5 := play (fourth i j) c .black
def sixth (i j : Fin 5) : Board 5 := play (fifth 2 2 i) j .white
def seventh (i j c : Fin 5) : Board 5 := play (sixth i j) c .black

theorem empty_clear {H : Nat} (p : Player) : ¬HasFour H (emptyBoard 5) p := by
  intro z
  have t := four_under (empty_valid 5 0) z
  exact hasFourBool_false_sound (by cases p <;> decide +kernel) t

theorem first_turn (i : Fin 5) : toMove (first i) = .white := by
  rw [first, toMove_play]
  decide +kernel

theorem mirror_first (i : Fin 5) :
    mirror (play (emptyBoard 5) i .black) = play (emptyBoard 5) i.rev .black := by
  funext c
  fin_cases i <;> fin_cases c <;> rfl

theorem first_safe_black {H : Nat} (i : Fin 5) :
    ¬HasFour H (play (emptyBoard 5) i .black) .black := by
  intro hf
  have v : Valid 1 (play (emptyBoard 5) i .black) :=
    play_valid (empty_valid 5 1) (by simp [Legal, emptyBoard])
  have z := four_under v hf
  have q : ¬HasFour 1 (play (emptyBoard 5) i .black) .black := by
    fin_cases i <;> apply hasFourBool_false_sound <;> decide +kernel
  exact q z

end C4W5.OddCompact
