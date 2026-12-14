import C4W5.OddCompact.Helpers

/-!
# Small Odd Heights (`H = 1` and `H = 3`) on 5 Columns

Self-contained proofs of Black and White non-loss on `5 × H` for `H ∈ {1, 3}`:
- `small_black`: exact mirror-pairing strategy (`2 ↔ 2`, `0 ↔ 4`, `1 ↔ 3`) after opening in column 2.
- `small_white`: compact bit-packed decision tree (`pack`) with horizontal blocker cards (`Block`).

Zero 7-column imports, kernel-checked proofs, standard axioms only.
-/

namespace C4W5.OddCompact
open Connect4 (Player opponent)
open Connect4.NarrowBoards C4W5

set_option maxHeartbeats 15000000
set_option maxRecDepth 32000

/-! ### 1. Black Non-Loss for Odd `H ≤ 3` (Direct Mirror-Pairing Strategy) -/

private def smallPartner : Fin 5 → Fin 5
  | 0 => 4
  | 1 => 3
  | 2 => 2
  | 3 => 1
  | 4 => 0

private structure SmallBlackInv (H : Nat) (R : Board 5) : Prop where
  valid : Valid H R
  turn : toMove R = .white
  midOdd : (R 2).length % 2 = 1
  eq04 : (R 0).length = (R 4).length
  eq13 : (R 1).length = (R 3).length
  sep13 : ∀ y, ¬(stone (R 1) y = some .white ∧ stone (R 3) y = some .white)

private theorem smallBlackInv_no_four {H : Nat} {R : Board 5}
    (low : H ≤ 3) (inv : SmallBlackInv H R) : ¬HasFour H R .white := by
  have other (x y dx dy : Int) (sy : dy = 1 ∨ dy = -1)
      (d : HasFourDir H R .white x y dx dy) : False := by
    obtain ⟨_, _, l, u, _⟩ := cellAtInt_some (d 0)
    obtain ⟨_, _, h, g, _⟩ := cellAtInt_some (d 3)
    have h3v : ((3 : Fin 4) : Int) = 3 := rfl
    rw [h3v] at h g
    simp only [Fin.val_zero, Nat.cast_zero, zero_mul, add_zero] at l u
    rcases sy with rfl | rfl <;> omega
  rintro (⟨x, y, d⟩ | ⟨x, y, d⟩ | ⟨x, y, d⟩ | ⟨x, y, d⟩)
  · exact other _ _ _ _ (.inl rfl) d
  · obtain ⟨c0, hx0, hy0l, _, hs0⟩ := cellAtInt_some (d 0)
    obtain ⟨c1, hx1, _, _, hs1⟩ := cellAtInt_some (d 1)
    obtain ⟨c2, hx2, _, _, hs2⟩ := cellAtInt_some (d 2)
    obtain ⟨c3, hx3, _, _, hs3⟩ := cellAtInt_some (d 3)
    have hc0 := c0.isLt; have hc3 := c3.isLt
    have h1v : ((1 : Fin 4) : Int) = 1 := rfl
    have h2v : ((2 : Fin 4) : Int) = 2 := rfl
    have h3v : ((3 : Fin 4) : Int) = 3 := rfl
    simp only [Fin.val_zero, Nat.cast_zero, mul_zero, mul_one, add_zero] at hx0 hx1 hx2 hx3 hs0 hs1 hs2 hs3
    rw [h1v] at hx1
    rw [h2v] at hx2
    rw [h3v] at hx3
    have hx01 : x = 0 ∨ x = 1 := by omega
    rcases hx01 with rfl | rfl
    · have e1 : c1 = 1 := Fin.ext (by omega)
      have e3 : c3 = 3 := Fin.ext (by omega)
      subst e1 e3
      exact inv.sep13 y.toNat ⟨hs1, hs3⟩
    · have e0 : c0 = 1 := Fin.ext (by omega)
      have e2 : c2 = 3 := Fin.ext (by omega)
      subst e0 e2
      exact inv.sep13 y.toNat ⟨hs0, hs2⟩
  · exact other _ _ _ _ (.inl rfl) d
  · exact other _ _ _ _ (.inr rfl) d

private theorem smallBlackInv_step {H : Nat} {R : Board 5}
    (odd : H % 2 = 1) (inv : SmallBlackInv H R) {i : Fin 5} (li : Legal H R i) :
    Legal H (play R i .white) (smallPartner i) ∧
    SmallBlackInv H (play (play R i .white) (smallPartner i) .black) := by
  have hi : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 := by
    fin_cases i <;> decide
  have lj : Legal H (play R i .white) (smallPartner i) := by
    unfold Legal at li ⊢
    rcases hi with rfl | rfl | rfl | rfl | rfl
    · dsimp only [smallPartner]; rw [play_ne _ _ _ _ (by decide)]; have := inv.eq04; omega
    · dsimp only [smallPartner]; rw [play_ne _ _ _ _ (by decide)]; have := inv.eq13; omega
    · dsimp only [smallPartner]; rw [play_eq, List.length_append, List.length_singleton]
      have := inv.midOdd; omega
    · dsimp only [smallPartner]; rw [play_ne _ _ _ _ (by decide)]; have := inv.eq13; omega
    · dsimp only [smallPartner]; rw [play_ne _ _ _ _ (by decide)]; have := inv.eq04; omega
  refine ⟨lj, play_valid (play_valid inv.valid li) lj, ?_, ?_, ?_, ?_, ?_⟩
  · rw [toMove_play, toMove_play, inv.turn]; rfl
  · rcases hi with rfl | rfl | rfl | rfl | rfl <;>
      simp [smallPartner, play_eq, play_ne, inv.midOdd]
  · rcases hi with rfl | rfl | rfl | rfl | rfl <;>
      simp [smallPartner, play_eq, play_ne, inv.eq04]
  · rcases hi with rfl | rfl | rfl | rfl | rfl <;>
      simp [smallPartner, play_eq, play_ne, inv.eq13]
  · intro y ⟨h1, h3⟩
    rcases hi with rfl | rfl | rfl | rfl | rfl
    · dsimp only [smallPartner] at h1 h3
      rw [play_ne _ _ _ _ (by decide), play_ne _ _ _ _ (by decide)] at h1 h3
      exact inv.sep13 y ⟨h1, h3⟩
    · dsimp only [smallPartner] at h1 h3
      rw [play_ne _ _ _ _ (by decide), play_eq] at h1
      rw [play_eq] at h3
      have h3' := stone_append_other (by decide : Player.black ≠ .white) h3
      rw [play_ne _ _ _ _ (by decide)] at h3'
      have hb := stone_bound _ _ _ h3'
      rw [stone_append, ite_eq_left (by have := inv.eq13; omega)] at h1
      exact inv.sep13 y ⟨h1, h3'⟩
    · dsimp only [smallPartner] at h1 h3
      rw [play_ne _ _ _ _ (by decide), play_ne _ _ _ _ (by decide)] at h1 h3
      exact inv.sep13 y ⟨h1, h3⟩
    · dsimp only [smallPartner] at h1 h3
      rw [play_eq] at h1
      rw [play_ne _ _ _ _ (by decide), play_eq] at h3
      have h1' := stone_append_other (by decide : Player.black ≠ .white) h1
      rw [play_ne _ _ _ _ (by decide)] at h1'
      have hb := stone_bound _ _ _ h1'
      rw [stone_append, ite_eq_left (by have := inv.eq13; omega)] at h3
      exact inv.sep13 y ⟨h1', h3⟩
    · dsimp only [smallPartner] at h1 h3
      rw [play_ne _ _ _ _ (by decide), play_ne _ _ _ _ (by decide)] at h1 h3
      exact inv.sep13 y ⟨h1, h3⟩

private theorem smallBlack_play {H : Nat} {R : Board 5}
    (odd : H % 2 = 1) (low : H ≤ 3) (inv : SmallBlackInv H R) :
    CanAvoidLoss H .black R := by
  apply canAvoidLoss_of_opp_all (smallBlackInv_no_four low inv) inv.turn
  intro i li
  obtain ⟨lj, inv'⟩ := smallBlackInv_step odd inv li
  have next := smallBlack_play odd low inv'
  have no1 : ¬HasFour H (play R i .white) .white :=
    fun bad => next 0 (hasFour_play_mono bad (smallPartner i) .black)
  exact canAvoidLoss_of_move no1 (by rw [toMove_play, inv.turn]; rfl) lj next
termination_by remaining H R
decreasing_by
  have r1 := remaining_play_lt (p := .white) inv.valid li
  have r2 := remaining_play_lt (p := .black) (play_valid inv.valid li) lj
  omega

theorem small_black {H : Nat} (odd : H % 2 = 1) (low : H ≤ 3) :
    CanAvoidLoss H .black (emptyBoard 5) := by
  have tm0 : toMove (emptyBoard 5) = .black := by decide +kernel
  have l2 : Legal H (emptyBoard 5) 2 := by simp [Legal, emptyBoard]; omega
  have inv0 : SmallBlackInv H (play (emptyBoard 5) 2 .black) := by
    refine ⟨play_valid (empty_valid 5 H) l2, by rw [toMove_play, tm0]; rfl, ?_, ?_, ?_, ?_⟩
    · simp [play_eq, emptyBoard]
    · simp [play_ne, emptyBoard]
    · simp [play_ne, emptyBoard]
    · intro y ⟨h1, _⟩
      rw [play_ne _ _ _ _ (by decide)] at h1
      have := stone_bound _ _ _ h1
      simp [emptyBoard] at this
  exact canAvoidLoss_of_move (empty_clear .white) tm0 l2 (smallBlack_play odd low inv0)

/-! ### 2. White Non-Loss for Odd `H ≤ 3` (Horizontal Blocker + Packed Tree) -/

private def Block (H : Nat) (B : Board 5) : Prop :=
  ∀ x : Fin 2, ∀ y : Fin H, ∃ i : Fin 4,
    cellAtInt H B (x.val + (i.val : Int)) y.val = some .white

private instance (H : Nat) (B : Board 5) : Decidable (Block H B) := by
  unfold Block
  infer_instance

private theorem protect {H : Nat} {B : Board 5} (t : Block H B) (low : H ≤ 3) :
    ¬HasFour H B .black := by
  have other (x y dx dy : Int) (sy : dy = 1 ∨ dy = -1)
      (d : HasFourDir H B .black x y dx dy) : False := by
    obtain ⟨_, _, l, u, _⟩ := cellAtInt_some (d 0)
    obtain ⟨_, _, h, g, _⟩ := cellAtInt_some (d 3)
    have h3v : ((3 : Fin 4) : Int) = 3 := rfl
    rw [h3v] at h g
    simp only [Fin.val_zero, Nat.cast_zero, zero_mul, add_zero] at l u
    rcases sy with rfl | rfl <;> omega
  rintro (⟨x, y, d⟩ | ⟨x, y, d⟩ | ⟨x, y, d⟩ | ⟨x, y, d⟩)
  · exact other _ _ _ _ (.inl rfl) d
  · obtain ⟨c, h, l, u, _⟩ := cellAtInt_some (d 0)
    obtain ⟨j, f, _, _, _⟩ := cellAtInt_some (d 3)
    have h3v : ((3 : Fin 4) : Int) = 3 := rfl
    rw [h3v] at f
    simp only [Fin.val_zero, Nat.cast_zero, mul_zero, mul_one, add_zero] at h l u f
    have hj := j.isLt
    obtain ⟨i, g⟩ := t ⟨x.toNat, by omega⟩ ⟨y.toNat, by omega⟩
    simp only [Int.toNat_of_nonneg l, Int.toNat_of_nonneg (show 0 ≤ x by omega)] at g
    have z := d i
    simp only [mul_one, mul_zero, add_zero] at z
    rw [g] at z
    cases z
  · exact other _ _ _ _ (.inl rfl) d
  · exact other _ _ _ _ (.inr rfl) d

private theorem protected_game {H : Nat} {B : Board 5}
    (t : Block H B) (low : H ≤ 3) (v : Valid H B) :
    CanAvoidLoss H .white B := by
  have go (i : Fin 5) (p : Player) (g : Legal H B i) :
      CanAvoidLoss H .white (play B i p) := by
    apply protected_game (B := play B i p) _ low (play_valid v g)
    intro x y
    obtain ⟨k, h⟩ := t x y
    exact ⟨k, cellAtInt_play_of_some h i p⟩
  by_cases full : BoardFull H B
  · exact canAvoidLoss_of_boardFull (protect t low) full
  cases q : toMove B with
  | black => exact canAvoidLoss_of_opp_all (protect t low) q (fun i g => go i _ g)
  | white =>
    obtain ⟨i, l⟩ := exists_legal v full
    exact canAvoidLoss_of_move (protect t low) q l (go i _ l)
termination_by remaining H B
decreasing_by exact remaining_play_lt v g

private def winH (H : Nat) (B : Board 5) : Bool :=
  (List.finRange 2).any fun x => (List.finRange H).any fun y =>
    checkLineAt H B .white x.val y.val 1 0

private def reply3 (z n : Nat) : Fin 5 := ⟨((z >>> (53 * n)) % 8) % 5, by omega⟩
private def kid3 (z n : Nat) (i : Fin 5) : Nat := (z >>> (53 * n + 3 + 10 * i.val)) % 1024

private def check3 (z H : Nat) : Nat → Nat → Board 5 → Bool
  | 0, _, _ => false
  | k + 1, n, R =>
    let j := reply3 z n
    let C := play R j .white
    decide ((R j).length < H) &&
    (decide (Block H C) ||
    (winH H C && !hasFourBool H C .black) ||
    (((List.finRange 5).any fun i => decide ((C i).length < H)) &&
      (List.finRange 5).all fun i =>
        decide (H ≤ (C i).length) || check3 z H k (kid3 z n i) (play C i .black)))

private theorem check3_ok {H z n k : Nat} {B : Board 5}
    (low : H ≤ 3) (v : Valid H B) (turn : toMove B = .white)
    (ok : check3 z H k n B = true) : CanAvoidLoss H .white B := by
  induction k generalizing n B with
  | zero => cases ok
  | succ k ih =>
    let j := reply3 z n
    let C := play B j .white
    simp only [check3, Bool.and_eq_true, decide_eq_true_eq, Bool.or_eq_true, Bool.not_eq_true',
      List.all_eq_true, List.mem_finRange, forall_const] at ok
    have l : Legal H B j := ok.1
    have vc := play_valid v l (p := .white)
    have next : CanAvoidLoss H .white C := by
      rcases ok.2 with (h | ⟨a, u⟩) | ⟨u, d⟩
      · exact protected_game h low vc
      · apply canAvoidLoss_of_win (hasFourBool_false_sound u)
        simp only [winH, List.any_eq_true] at a
        obtain ⟨x, _, y, _, e⟩ := a
        exact .inr (.inl ⟨_, _, checkLineAt_sound e⟩)
      · have tm : toMove C = .black := by
          rw [show C = play B j .white from rfl, toMove_play, turn]; rfl
        have all (i : Fin 5) (g : Legal H C i) : CanAvoidLoss H .white (play C i .black) :=
          ih (play_valid vc g) (by rw [toMove_play, tm]; rfl) ((d i).resolve_left g.not_ge)
        obtain ⟨i, _, l1⟩ := List.any_eq_true.mp u
        exact canAvoidLoss_of_opp_all
          (fun bad => all i (show (C i).length < H from of_decide_eq_true l1) 0
            (hasFour_play_mono bad _ _)) tm all
    exact canAvoidLoss_of_move (fun bad => next 0 (hasFour_play_mono bad _ _)) turn l next

private def pack3 : Nat :=
  0x5c14c4115c24200000000b60010005a164001620000085a000580000b4050002c0000581600010815801014000448aa0080a00020000004050000d02989e2009c0e900000000520008a200852000a00000042d0002c8010020380000000000000010008022680a0000244c12805000470258040280001011443014000000040000a00092005000480000040100000000002118440140000008a2180a0000100000005000006218000280000400000014000020822007e1f032400000000bc0020000000054001000000000500080a0287a0000a43c0043a0003701d80201000010030010d00000000400800000720010e00000000601000000000030d8010d4000000180086800001034004000000080000200000004098320c4300988000000015000800000000a800617854028000c20b829014000ac0001680a000590000b02c0001e0000000000000000807014000000520080a0004e028004050001500f0020280000001c010140000000a028020000a424074190480b200000000460010881b05c000800420100400000000078050000040f82a028000020001e014000020000280200000800000000700020d8020b0000d0008010540000002a0080a00000800000000600020b82c028000a0008150140000002a0080a00000005014010000040280a0980000200401000000018220080a0001e410004050000200680202800000038010140000001a0080a000010000140c0000040000200000002000000000a0008120400c0000000201c0500000403802028000020140500c0000100a028080000080000000000004018020000000300402000000018000000000001000000000000060000000000001

private def ptr3 : Fin 5 → Nat := ![37, 51, 66, 84, 93]

private theorem all_three (i : Fin 5) : check3 pack3 3 7 (ptr3 i) (first i) = true := by
  fin_cases i <;> decide +kernel

private theorem all_one (i : Fin 5) :
    check3 (if i = 1 then 2 else 1) 1 1 0 (first i) = true := by
  fin_cases i <;> decide +kernel

theorem small_white {H : Nat} (odd : H % 2 = 1) (low : H ≤ 3) :
    CanAvoidLoss H .white (emptyBoard 5) := by
  apply canAvoidLoss_of_opp_all (empty_clear _) (by decide +kernel)
  intro i l
  rcases (show H = 1 ∨ H = 3 by omega) with rfl | rfl
  · exact check3_ok low (play_valid (empty_valid _ _) l) (first_turn i) (all_one i)
  · exact check3_ok low (play_valid (empty_valid _ _) l) (first_turn i) (all_three i)

theorem small_draw {H : Nat} (odd : H % 2 = 1) (low : H ≤ 3) :
    IsDraw H (emptyBoard 5) :=
  ⟨small_black odd low, small_white odd low⟩

end C4W5.OddCompact
