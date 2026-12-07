import C4W5.Edge.CreditKernel
import C4W5.Edge.CreditValue

/-!
# Per-Height Active-Switch Optima Infrastructure (`SwitchSmallKernel`)

1. Generalizes `Grand.Switch.no_strategy` from `H = 8` to arbitrary real-board height `H`
   and credit budget `B` (`no_strategy_at`).
2. Generalizes `Grand.Credit.real` from fixed budget `5` to arbitrary credit budget `b`
   (`real_at`), allowing direct zero-reverification extraction of `b = 1` (`H = 2, B0`),
   `b = 2` (`H = 4, B2`), and `b = 4` (`H = 6, B0`) from the already-verified `CreditReceipt`.
3. Proves analytically (zero table) that `H = 2` from the centre opening `B2` requires
   `0` active switches (`zero_h2_center : CanWithCredit 2 0 (play (emptyBoard 5) 2 .black)`).
-/
namespace Grand.SwitchSmall
open Connect4 (Player)
open Connect4.NarrowBoards C4W5 C4W5.PackedBank Grand.Kernel Grand.Switch Grand.Credit
set_option maxHeartbeats 2000000
set_option maxRecDepth 100000
set_option linter.deprecated false

private theorem any5_sound {f : Fin 5 → Bool} (h : any5 f = true) : ∃ c, f c = true := by
  simp only [any5, Bool.or_eq_true] at h
  rcases h with ((((h | h) | h) | h) | h)
  exacts [⟨0, h⟩, ⟨1, h⟩, ⟨2, h⟩, ⟨3, h⟩, ⟨4, h⟩]

private theorem all5_sound {f : Fin 5 → Bool} (h : all5 f = true) (c : Fin 5) : f c = true := by
  simp only [all5, Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨a, b⟩, d⟩, e⟩, j⟩ := h
  fin_cases c <;> assumption

private theorem win_iff {H : Nat} {p : Pos} (wf : p.WF H) (pl : Player) :
    p.hasFourQ pl = true ↔ HasFour H p.toBoard pl := by
  rw [Pos.hasFourQ_eq]; exact hasFourF_iff wf pl

def mateBH (H : Nat) (p : Pos) : Bool :=
  any5 fun c => legalB H p c && (p.push c.val .white).hasFourQ .white

private theorem mateH_sound {H : Nat} {p : Pos} (wf : p.WF H)
    (nb : ¬ HasFour H p.toBoard .black) (h : mateBH H p = true) : Mate H p.toBoard := by
  obtain ⟨w, hw⟩ := any5_sound h
  simp only [Bool.and_eq_true] at hw
  have l := legal_eq.mp hw.1
  refine ⟨nb, w, l, ?_⟩
  rw [← Pos.toBoard_push wf]
  exact (win_iff (Pos.WF_push wf w .white (Nat.blt_eq.mp hw.1)) .white).mp hw.2

def radixH (H : Nat) : Nat := 2 ^ (5 * (H + 1) + 5)
def positionH (H x : Nat) : Pos := unpackPos H (H + 1) (x / 32 * 3125)
def budgetH (x : Nat) : Nat := x % 32 / 5
def choiceH (x : Nat) : Fin 5 := ⟨x % 32 % 5, Nat.mod_lt _ (by decide)⟩

def RelH (H : Nat) (t : Bank) (A : Board 5) (b : Nat) : Prop :=
  ∃ x, Contains (radixH H) t x ∧ (positionH H x).toBoard = A ∧ b ≤ budgetH x

def memH (H : Nat) (t : Bank) (p : Pos) (b : Nat) : Bool :=
  match find (radixH H) 32 (key H (H + 1) p zero) t with
  | none => false
  | some x => (positionH H x).beq p && decide (b ≤ budgetH x)

theorem memH_sound {H : Nat} {t : Bank} {p : Pos} {b : Nat} (h : memH H t p b = true) :
    RelH H t p.toBoard b := by
  unfold memH at h; split at h
  · cases h
  next x hit =>
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    exact ⟨x, find_sound hit, congrArg Pos.toBoard (Pos.eq_of_beq h.1), h.2⟩

def feeH (H : Nat) (a : Pos) (w e : Fin 5) : Nat :=
  if e = w ∨ legalB H a w = false then 0 else 1

private theorem feeH_eq (H : Nat) (a : Pos) (w e : Fin 5) :
    feeH H a w e = charge H a.toBoard w e := by
  have iff : legalB H a w = false ↔ ¬ Legal H a.toBoard w := by
    rw [← legal_eq]; cases legalB H a w <;> decide
  simp only [feeH, charge, iff, Legal]

def blackCheckH (H : Nat) (t : Bank) (a : Pos) (w : Fin 5) (b : Nat) (e : Fin 5) : Bool :=
  if legalB H a e then
    forceP (a.push e.val .black) fun p =>
      !p.hasFourQ .black && (decide (b < feeH H a w e) || memH H t p (b - feeH H a w e) || mateBH H p)
  else true

def rowH (H : Nat) (t : Bank) (x : Nat) : Bool :=
  forceP (positionH H x) fun p =>
    let w := choiceH x
    p.wfB H && !p.hasFourQ .black && legalB H p w &&
      (forceP (p.push w.val .white) fun a => a.hasFourQ .white ||
        (any5 (legalB H a) && all5 (blackCheckH H t a w (budgetH x))))

theorem stepH_sound {H : Nat} {t : Bank} (ok : all (radixH H) (rowH H t) t = true) :
    ∀ A b, RelH H t A b → Step H (RelH H t) A b := by
  rintro A b ⟨x, contained, rfl, small⟩
  have h := all_sound ok contained
  simp only [rowH, forceP_eq, Bool.and_eq_true, Bool.not_eq_true', Bool.or_eq_true] at h
  obtain ⟨⟨⟨hw, nb⟩, lw⟩, wins | ⟨free, choices⟩⟩ := h
  all_goals
    have wf := Pos.wfB_sound hw
    have wf1 := Pos.WF_push wf (choiceH x) .white (Nat.blt_eq.mp lw)
    have nwB : ¬ HasFour H (positionH H x).toBoard .black := by
      intro win; have yes := (win_iff wf .black).mpr win; simp_all
    refine ⟨nwB, choiceH x, legal_eq.mp lw, ?_⟩
    rw [← Pos.toBoard_push wf]
  · exact Or.inl ((win_iff wf1 .white).mp wins)
  · obtain ⟨j, lj⟩ := any5_sound free
    refine Or.inr ⟨⟨j, legal_eq.mp lj⟩, ?_⟩
    intro e l
    have hb := all5_sound choices e
    simp only [blackCheckH, legal_eq.mpr l, ite_true, forceP_eq, Bool.and_eq_true,
      Bool.not_eq_true', Bool.or_eq_true, decide_eq_true_eq] at hb
    have wf2 := Pos.WF_push wf1 e .black (Nat.blt_eq.mp (legal_eq.mpr l))
    rw [← Pos.toBoard_push wf1]
    have no : ¬ HasFour H (((positionH H x).push (choiceH x).val .white).push e.val .black).toBoard .black := by
      intro win; have yes := (win_iff wf2 .black).mpr win; simp_all
    refine ⟨no, ?_⟩
    rw [← feeH_eq]
    intro enough
    rcases hb.2 with (out | hit) | mate
    · omega
    · obtain ⟨y, hy, eq, byy⟩ := memH_sound hit
      exact Or.inl ⟨y, hy, eq, by omega⟩
    · exact Or.inr (mateH_sound wf2 no mate)

theorem no_strategy_at {H B : Nat} {t : Bank} (pos : 0 < H)
    (ok : all (radixH H) (rowH H t) t = true) (c : Fin 5)
    (rootHit : memH H t (root c) B = true) :
    ¬ CanWithCredit H B (play (emptyBoard 5) c .black) := by
  have run : Pos.run H Pos.empty .black [c] = some (root c) := by
    have lc : Nat.blt 0 H = true := Nat.blt_eq.mpr pos
    fin_cases c <;> change (if Nat.blt 0 H = true then some _ else none) = _ <;> rw [if_pos lc] <;> rfl
  obtain ⟨eq, _, _, wf⟩ := root_of_run' run
  change ¬ CanWithCredit H B (playList (emptyBoard 5) .black [c])
  rw [← eq]
  exact forces (stepH_sound ok) (fun j => (Pos.height _ j) ▸ (wf j.val).2) (memH_sound rootHit)

/-- Generalization of `Grand.Credit.real` to any root budget `b` directly from an
    already-verified `CreditData` bank (`all (radix (k+1)) (rrow k t u) t = true`). -/
theorem credit_real_at {k b : Nat} {op : Fin 5} {t u : Bank}
    (height : 0 < k) (even : k % 2 = 0)
    (rows : all (Grand.Credit.Rules.radix (k + 1)) (Grand.Credit.Rules.rrow k t u) t = true)
    (memberRoot : Grand.Credit.Rules.member k (k + 1) t b (root op) zero = true) :
    CanWithCredit k b (play (emptyBoard 5) op .black) := by
  have hit_b : ∀ {b' : Nat} {p : Pos} {l : Lab5},
      Grand.Credit.Rules.member k (k + 1) t b' p l = true →
      Grand.Credit.At k (k + 1) t b' p.toBoard l.fn := by
    intro b' p l yes
    unfold Grand.Credit.Rules.member at yes; rw [force_eq] at yes
    split at yes
    · cases yes
    next x found =>
      simp only [Bool.and_eq_true, Nat.ble_eq] at yes
      exact ⟨x, find_sound found, congrArg Pos.toBoard (Pos.eq_of_beq yes.1.2),
        congrArg Lab5.fn (Lab5.eq_of_beq yes.2), yes.1.1⟩
  have dest_b : ∀ {b0 b' : Nat} {p : Pos} {l : Lab5}, b0 ≤ b' →
      Grand.Credit.Rules.dest k (k + 1) t u b0 p l = true →
      Grand.Credit.At k (k + 1) t b' p.toBoard l.fn ∨ Grand.LongZone.Exit k p.toBoard := by
    intro b0 b' p l hb yes
    simp only [Grand.Credit.Rules.dest, Bool.or_eq_true] at yes
    rcases yes with yes | yes
    · obtain ⟨x, h, eq, el, cost⟩ := hit_b yes
      exact Or.inl ⟨x, h, eq, el, by omega⟩
    · exact Or.inr (Grand.Exits.exitB_sound yes)
  have fee_real : ∀ (a : Pos) (w e : Fin 5),
      Grand.Credit.Rules.chooseFee (legalB k a w) w.val e.val = charge k a.toBoard w e := by
    intro a w e
    by_cases same : e = w
    · subst e; simp [Grand.Credit.Rules.chooseFee, charge]
    · have ne : e.val ≠ w.val := fun h => same (Fin.ext h)
      by_cases cover : Legal k a.toBoard w
      · have yes := legal_eq.mpr cover
        change (a.toBoard w).length < k at cover
        simp [Grand.Credit.Rules.chooseFee, yes, charge, same, ne, cover]
      · have no : legalB k a w = false := Bool.eq_false_iff.mpr (fun h => cover (legal_eq.mp h))
        change ¬ (a.toBoard w).length < k at cover
        simp [Grand.Credit.Rules.chooseFee, no, charge, same, cover]
  have run : Pos.run k Pos.empty .black [op] = some (root op) := by
    have yes : Nat.blt 0 k = true := Nat.blt_eq.mpr height
    fin_cases op <;> change (if Nat.blt 0 k = true then some _ else none) = _ <;> rw [if_pos yes] <;> rfl
  obtain ⟨eq, nw, nb, _⟩ := root_of_run' run
  have tmRoot : toMove (root op).toBoard = .white := by
    have total : (root op).total % 2 = 1 := by fin_cases op <;> decide +kernel
    unfold toMove; rw [Pos.totalStones_eq, if_neg (by omega)]
  change CanWithCredit k b (playList (emptyBoard 5) .black [op]); rw [← eq]
  let I := fun R b' => toMove R = .white ∧ ¬ HasFour k R .white ∧ ¬ HasFour k R .black ∧
    Grand.Credit.At k (k + 1) t b' R zero.fn
  apply ofReplies (I := I) (fun _ _ h => h.2.1) _ ⟨tmRoot, nw, nb, hit_b memberRoot⟩
  rintro R b' ⟨tm, nw, nb, x, has, veq, _, budget⟩ w legal
  subst R
  let p := Grand.Credit.Rules.pos k (k + 1) x
  let a := p.push w.val .white
  let e := replyFin (Grand.Credit.Rules.code x) w.val
  let q := a.push e.val .black
  have raw := all_sound rows has
  have pair : p.wfB k = true ∧
      all5 (Grand.Credit.Rules.rcol k t u (Grand.Credit.Rules.credit x) (Grand.Credit.Rules.code x) p) = true := by
    simpa only [Grand.Credit.Rules.rrow, forceP_eq, Bool.and_eq_true] using raw
  have wf := Pos.wfB_sound pair.1
  have wf1 : a.WF k := Pos.WF_push wf w .white (Nat.blt_eq.mp (legal_eq.mpr legal))
  have h := all5_sound pair.2 w
  have lw : legalB k p w = true := legal_eq.mpr legal
  simp only [Grand.Credit.Rules.rcol, lw, ite_true, forceP_eq, Bool.and_eq_true,
    Bool.not_eq_true', Bool.or_eq_true] at h
  have white : ¬ HasFour k a.toBoard .white := by
    intro hw
    have yes := (win_iff wf1 .white).mpr hw
    have no : a.hasFourQ .white = false := h.1
    rw [no] at yes; cases yes
  change ¬ HasFour k (play p.toBoard w .white) .white ∧ _
  rw [← Pos.toBoard_push wf]; change ¬ HasFour k a.toBoard .white ∧ _
  rcases h.2 with full | ⟨legalE, won | ⟨cost, more⟩⟩
  · exact ⟨white, Or.inl (Pos.fullF_sound full)⟩
  all_goals
    have le : Legal k a.toBoard e := legal_eq.mp legalE
    have wf2 : q.WF k := Pos.WF_push wf1 e .black (Nat.blt_eq.mp legalE)
    refine ⟨white, Or.inr ⟨e, le, ?_⟩⟩
    rw [← Pos.toBoard_push wf1]
  · exact Or.inl ((win_iff wf2 .black).mp won)
  · have fee := Nat.ble_eq.mp cost
    change Grand.Credit.Rules.chooseFee (legalB k a w) w.val e.val ≤ Grand.Credit.Rules.credit x at fee
    rw [fee_real] at fee
    change Grand.Credit.Rules.dest k (k + 1) t u
      (Grand.Credit.Rules.credit x - Grand.Credit.Rules.chooseFee (legalB k a w) w.val e.val) q zero = true at more
    rw [fee_real] at more
    have d := dest_b (Nat.sub_le_sub_right budget (charge k a.toBoard w e)) more
    by_cases black : HasFour k q.toBoard .black
    · exact Or.inl black
    · right
      have atA : a.toBoard = play p.toBoard w .white := Pos.toBoard_push wf w .white
      have atQ : q.toBoard = play a.toBoard e .black := Pos.toBoard_push wf1 e .black
      have tm2 : toMove q.toBoard = .white := by rw [atQ, atA]; exact toMove_play_black (toMove_play_white tm w) e
      have nw2 : ¬ HasFour k q.toBoard .white := by
        rw [atQ]; exact fun h4 => white (hasFour_play_other (by decide) h4)
      refine ⟨le_trans fee budget, ?_⟩
      rcases d with state | done
      · exact Or.inl ⟨tm2, nw2, black, state⟩
      · exact Or.inr (Grand.Credit.leaf even (fun j => (Pos.height q j) ▸ (wf2 j.val).2) tm2 nw2 black done _)

/-- Single-row verified bank proving `H = 2` from the centre opening `B2` requires `0` switches.
    Every White reply either enters a `ClaimBits.fast` exit immediately after same-column cover
    or caps column `2` (free switch) into a `ClaimBits.fast` exit. -/
def h2c2Bank : Bank := .block 1 0x7126db0

theorem zero_h2_center : CanWithCredit 2 0 (play (emptyBoard 5) 2 .black) :=
  credit_real_at (k := 2) (b := 0) (op := 2) (t := h2c2Bank) (u := .block 0 0)
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)

#print axioms no_strategy_at
#print axioms credit_real_at
#print axioms zero_h2_center
end Grand.SwitchSmall
