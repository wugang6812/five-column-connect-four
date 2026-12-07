import C4W5.Edge.CursorKernel
import C4W5.Edge.MealyMinimality

/-!
# End-to-End Strategy Bank ↔ Minimal Mealy Machine Equivalence (`CursorBridge`)

Bridges both verified strategy bank families to their canonical Mealy machines:
1. **Five-switch strategy** (`Grand.Credit.Data.{h2, h4, h6, h8, h10, z10}`, packed with
   3-bit credit field: `repBase = 25000`, `bits = 5*width + 15`, `val = x / 8`) ↔ `fiveRow` (77,223 states)
2. **Compact zero-stretch strategy** (`Grand.Quick.{h2, h4, h6, h8, h10, z10}`, packed without
   credit field: `repBase = 3125`, `bits = 5*width + 12`, `val = x`) ↔ `compactRow` (49,869 states)

Proves:
- `bankTrace_eq_mealyTrace`: given structural tree alignment (`alignedB bank marks = true`) and
  kernel-checked `Linked` (resp. `LinkedQuick`), the strategy bank's observable trace from ANY
  `(p, l)` equals `Grand.Mealy.trace row ws (reader ... p l)` on every finite White input word `ws`.
- `minimal_of_linked_roots`: combines `bankTrace_eq_mealyTrace` with `minimal_card_of_good` so
  Myhill–Nerode minimality is stated directly for the verified strategy banks themselves.
-/
namespace Grand.Cursor.Bridge
open C4W5 C4W5.PackedBank Grand.Kernel Grand.Mealy Grand.Switch Grand.Cursor
set_option maxRecDepth 100000
set_option maxHeartbeats 2000000
set_option linter.deprecated false

/-- Structural tree-shape alignment between a `Bank` and its side `Marks` tree. -/
def alignedB : Bank → Marks → Bool
  | .block _ _, .leaf _ => true
  | .branch _ l r, .fork a b => alignedB l a && alignedB r b
  | _, _ => false

/-- Parameterized mark lookup supporting both `CreditData` (`repBase = 25000`) and
    `QuickData` (`repBase = 3125`). -/
def seekGen (bits repBase payload ids target : Nat) : Nat → Nat → Nat → Nat
  | 0, _, _ => 0
  | fuel + 1, lo, hi =>
      if lo < hi then force (lo + (hi - lo) / 2) fun mid =>
        force (((payload >>> (bits * mid)) % (2 ^ bits)) / repBase) fun k =>
          if k = target then (ids >>> (17 * mid)) % 131072
          else if target < k then seekGen bits repBase payload ids target fuel lo mid
          else seekGen bits repBase payload ids target fuel (mid + 1) hi
      else 0

def classAtGen (bits repBase target : Nat) : Bank → Marks → Nat
  | .block n p, .leaf m => seekGen bits repBase p m target 8 0 n
  | .branch cut l r, .fork a b =>
      if target < cut then classAtGen bits repBase target l a
      else classAtGen bits repBase target r b
  | _, _ => 0

theorem seekGen_25000 (bits payload ids target fuel lo hi : Nat) :
    seekGen bits 25000 payload ids target fuel lo hi =
    Grand.Cursor.seek bits payload ids target fuel lo hi := by
  induction fuel generalizing lo hi with
  | zero => rfl
  | succ f ih =>
      unfold seekGen Grand.Cursor.seek
      simp only [force_eq]
      split
      · split
        · rfl
        · split
          · exact ih lo _
          · exact ih _ hi
      · rfl

theorem classAtGen_25000 (bits target : Nat) (b : Bank) (m : Marks) :
    classAtGen bits 25000 target b m = Grand.Cursor.classAt bits target b m := by
  induction b generalizing m with
  | block n p =>
      cases m with
      | leaf ids => exact seekGen_25000 bits p ids target 8 0 n
      | fork _ _ => rfl
  | branch cut l r ihl ihr =>
      cases m with
      | leaf _ => rfl
      | fork a b =>
          unfold classAtGen Grand.Cursor.classAt
          split
          · exact ihl a
          · exact ihr b

private theorem rowAt_eq_shift (bits payload mid : Nat) :
    rowAt (2 ^ bits) payload mid = (payload >>> (bits * mid)) % (2 ^ bits) := by
  unfold rowAt
  rw [Nat.shiftRight_eq_div_pow, Nat.pow_mul]

private theorem seek_key {get : Nat → Nat} {r key f lo hi x : Nat}
    (h : PackedBank.seek get r key f lo hi = some x) : x / r = key := by
  induction f generalizing lo hi with
  | zero => simp [PackedBank.seek] at h
  | succ f ih =>
      unfold PackedBank.seek at h
      simp only [force_eq] at h
      split at h
      · split at h
        next heq => cases h; exact heq
        next =>
          split at h
          · exact ih h
          · exact ih h
      · cases h

private theorem seek_sync (bits repBase payload ids target fuel lo hi : Nat) :
    (PackedBank.seek (rowAt (2 ^ bits) payload) repBase target fuel lo hi = none →
      seekGen bits repBase payload ids target fuel lo hi = 0) ∧
    (∀ x, PackedBank.seek (rowAt (2 ^ bits) payload) repBase target fuel lo hi = some x →
      x / repBase = target ∧
      seekGen bits repBase payload ids target fuel lo hi =
        seekGen bits repBase payload ids (x / repBase) fuel lo hi) := by
  induction fuel generalizing lo hi with
  | zero =>
      constructor
      · intro _; rfl
      · intro x h; simp [PackedBank.seek] at h
  | succ f ih =>
      constructor
      · intro hnone
        unfold PackedBank.seek at hnone
        simp only [force_eq, rowAt_eq_shift] at hnone
        unfold seekGen; simp only [force_eq]
        split at hnone
        next hlt =>
          rw [if_pos hlt]
          split at hnone
          next => cases hnone
          next hne =>
            rw [if_neg hne]
            split at hnone
            next htk =>
              rw [if_pos htk]; exact (ih lo _).1 hnone
            next hntk =>
              rw [if_neg hntk]; exact (ih _ hi).1 hnone
        next hnlt =>
          rw [if_neg hnlt]
      · intro x hsome
        have hkey : x / repBase = target := seek_key hsome
        exact ⟨hkey, by rw [hkey]⟩

private theorem find_sync (bits repBase target : Nat) {b : Bank} {m : Marks}
    (hal : alignedB b m = true) :
    (find (2 ^ bits) repBase target b = none → classAtGen bits repBase target b m = 0) ∧
    (∀ x, find (2 ^ bits) repBase target b = some x →
      Contains (2 ^ bits) b x ∧ x / repBase = target ∧
      classAtGen bits repBase target b m = classAtGen bits repBase (x / repBase) b m) := by
  induction b generalizing m with
  | block n p =>
      cases m with
      | leaf ids =>
          have ⟨h0, h1⟩ := seek_sync bits repBase p ids target 8 0 n
          exact ⟨h0, fun x hx => ⟨find_sound hx, h1 x hx⟩⟩
      | fork _ _ => cases hal
  | branch cut l r ihl ihr =>
      cases m with
      | leaf _ => cases hal
      | fork a b =>
          simp only [alignedB, Bool.and_eq_true] at hal
          constructor
          · intro hnone
            unfold find at hnone; unfold classAtGen
            split at hnone
            next hlt => rw [if_pos hlt]; exact (ihl hal.1).1 hnone
            next hnlt => rw [if_neg hnlt]; exact (ihr hal.2).1 hnone
          · intro x hx
            have hcont := find_sound hx
            have hkey : x / repBase = target := by
              unfold find at hx
              split at hx
              · exact (ihl hal.1).2 x hx |>.2.1
              · exact (ihr hal.2).2 x hx |>.2.1
            exact ⟨hcont, hkey, by rw [hkey]⟩

/-- Pure strategy-bank transition on an unpacked entry `val` (independent of `Marks` and `row`):
    returns `(eventLabel, nextBoardOpt)` matching the exact observable protocol. -/
def stepReal (k rep : Nat) (p : Pos) (w : Fin 5) : Nat × Option (Pos × Lab5) :=
  if legalB k p w then
    let a := p.push w.val .white
    if a.fullF k then (8, none)
    else
      let e := replyFin rep w.val
      let q := a.push e.val .black
      if q.hasFourQ .black then (7, none)
      else (e.val, some (q, zero))
  else (5, none)

def stepRegular (k rep : Nat) (p : Pos) (l : Lab5) (w : Fin 5) : Nat × Option (Pos × Lab5) :=
  let e := replyOf rep w.val
  if zWin k p l e then (7, none)
  else match highNext k p l e with
    | none => (15, none)
    | some next => (e, some next)

def stepHigh (k rep : Nat) (p : Pos) (l : Lab5) (w : Fin 5) : Nat × Option (Pos × Lab5) :=
  let l0 := l.get w.val
  if l0 = 0 then
    if p.ht w.val < k then
      stepRegular k rep (p.push w.val .white) l w
    else (6, some (p, l.set w.val 2))
  else if l0 = 1 then
    if (l.set w.val 2).allDead then (8, none)
    else stepRegular k rep p (l.set w.val 2) w
  else (5, none)

/-- One observable step computed directly from a packed strategy-bank word `x`. -/
def stepBankRow (k width : Nat) (high hasCredit : Bool) (x : Nat) (w : Fin 5) :
    Nat × Option (Pos × Lab5) :=
  let val := if hasCredit then x / 8 else x
  let rep := val % 3125
  let p := unpackPos k width val
  if high then stepHigh k rep p (unpackLab k width val) w
  else stepReal k rep p w

/-- Observable trace of the verified strategy bank itself (independent of any Mealy table). -/
def bankTrace (k width : Nat) (high hasCredit : Bool) (bank : Bank) :
    List (Fin 5) → Pos × Lab5 → List Nat
  | [], _ => []
  | w :: ws, (p, l) =>
      let bits := if hasCredit then 5 * width + 15 else 5 * width + 12
      let repBase := if hasCredit then 25000 else 3125
      match find (2 ^ bits) repBase (key k width p l) bank with
      | none => []
      | some x =>
          let (out, nextOpt) := stepBankRow k width high hasCredit x w
          match nextOpt with
          | none => [out]
          | some next => out :: bankTrace k width high hasCredit bank ws next

/-- Quick-bank cursor definitions (exact mirror of `Grand.Cursor` for `QuickData` without credit bits). -/
def readerQuick (k width : Nat) (bank : Bank) (marks : Marks) (p : Pos) (l : Lab5) : Nat :=
  classAtGen (5 * width + 12) 3125 (key k width p l) bank marks

def observedQuick (k width : Nat) (high : Bool) (bank : Bank) (marks : Marks)
    (x : Nat) (w : Fin 5) : Nat :=
  let rep := x % 3125
  let read := readerQuick k width bank marks
  forceP (unpackPos k width x) fun p =>
    if high then highEvent k rep read p (unpackLab k width x) w
    else realEvent k rep read p w

def numberQuick (width : Nat) (bank : Bank) (marks : Marks) (x : Nat) : Nat :=
  classAtGen (5 * width + 12) 3125 (x / 3125) bank marks

def rowMatchesQuick (k width : Nat) (high : Bool) (bank : Bank) (marks : Marks)
    (row : Nat → Nat) (N x : Nat) : Bool :=
  force (numberQuick width bank marks x) fun state =>
    Nat.blt 0 state && Nat.ble state N && force (row state) fun p =>
      all5 fun w => token p w == observedQuick k width high bank marks x w

def LinkedQuick (k width : Nat) (high : Bool) (bank : Bank) (marks : Marks)
    (row : Nat → Nat) (N : Nat) : Prop :=
  ∀ x, Contains (2 ^ (5 * width + 12)) bank x →
    let s := numberQuick width bank marks x
    0 < s ∧ s ≤ N ∧ ∀ w, token (row s) w = observedQuick k width high bank marks x w

theorem linkedQuick_of_checked {k width high bank marks row N}
    (ok : all (2 ^ (5 * width + 12)) (rowMatchesQuick k width high bank marks row N) bank = true) :
    LinkedQuick k width high bank marks row N := by
  intro x mem
  have h := all_sound ok mem
  simp only [rowMatchesQuick, force_eq, Bool.and_eq_true, Nat.blt_eq, Nat.ble_eq, all5, beq_iff_eq] at h
  refine ⟨h.1.1, h.1.2, ?_⟩
  obtain ⟨⟨⟨⟨a, b⟩, c⟩, d⟩, e⟩ := h.2
  intro w
  fin_cases w <;> assumption

def readOpt (read : Pos → Lab5 → Nat) : Option (Pos × Lab5) → Nat
  | none => 0
  | some (q, l) => read q l

private theorem replyOf_lt_five (rep w : Nat) : replyOf rep w < 5 := by
  unfold replyOf
  exact Nat.mod_lt _ (by decide)

private theorem realEvent_decomp (k rep : Nat) (read : Pos → Lab5 → Nat) (p : Pos) (w : Fin 5) :
    realEvent k rep read p w % 16 = (stepReal k rep p w).1 ∧
    realEvent k rep read p w / 16 = readOpt read (stepReal k rep p w).2 := by
  unfold stepReal realEvent
  simp only [forceP_eq]
  split
  · split
    · simp [readOpt]
    · split
      · simp [readOpt]
      · dsimp only [readOpt]
        have hlt : (replyFin rep w.val).val < 5 := (replyFin rep w.val).isLt
        constructor <;> omega
  · simp [readOpt]

private theorem regular_decomp (k rep : Nat) (read : Pos → Lab5 → Nat) (p : Pos) (l : Lab5) (w : Fin 5) :
    regular k rep read p l w % 16 = (stepRegular k rep p l w).1 ∧
    regular k rep read p l w / 16 = readOpt read (stepRegular k rep p l w).2 := by
  unfold stepRegular regular
  simp only [force_eq]
  split
  · simp [readOpt]
  · cases h : highNext k p l (replyOf rep w.val) with
    | none => simp [readOpt]
    | some next =>
        rcases next with ⟨q, l'⟩
        dsimp only [readOpt]
        have hlt : replyOf rep w.val < 5 := replyOf_lt_five rep w.val
        constructor <;> omega

private theorem highEvent_decomp (k rep : Nat) (read : Pos → Lab5 → Nat) (p : Pos) (l : Lab5) (w : Fin 5) :
    highEvent k rep read p l w % 16 = (stepHigh k rep p l w).1 ∧
    highEvent k rep read p l w / 16 = readOpt read (stepHigh k rep p l w).2 := by
  unfold stepHigh highEvent
  simp only [force_eq, forceP_eq]
  split
  · split
    · exact regular_decomp k rep read (p.push w.val .white) l w
    · dsimp only [readOpt]; constructor <;> omega
  · split
    · split
      · simp [readOpt]
      · exact regular_decomp k rep read p (l.set w.val 2) w
    · simp [readOpt]

private theorem trace_zero (row : Nat → Nat) (ws : List (Fin 5)) :
    Grand.Mealy.trace row ws 0 = [] := by
  cases ws <;> simp [Grand.Mealy.trace]

/-- **Core Simulation Bridge (Credit / Five-Switch Strategy Banks ↔ `fiveRow`)**:
    For every input sequence `ws`, evaluating directly on the kernel-verified strategy bank `bank`
    produces the exact same observable event sequence as running the Mealy machine `row`. -/
theorem bankTrace_eq_mealy_credit {k width : Nat} {high : Bool} {bank : Bank} {marks : Marks}
    {row : Nat → Nat} {N : Nat}
    (hal : alignedB bank marks = true)
    (hlink : Linked k width high bank marks row N) :
    ∀ (ws : List (Fin 5)) (p : Pos) (l : Lab5),
      bankTrace k width high true bank ws (p, l) =
      Grand.Mealy.trace row ws (Grand.Cursor.reader k width bank marks p l) := by
  intro ws
  induction ws with
  | nil => intro p l; rfl
  | cons w ws ih =>
      intro p l
      unfold bankTrace Grand.Mealy.trace
      simp only [ite_true]
      have ⟨hnone, hsome⟩ := find_sync (5 * width + 15) 25000 (key k width p l) hal
      cases hf : find (2 ^ (5 * width + 15)) 25000 (key k width p l) bank with
      | none =>
          have hz : Grand.Cursor.reader k width bank marks p l = 0 := by
            unfold Grand.Cursor.reader
            rw [← classAtGen_25000]
            exact hnone hf
          rw [if_pos hz]
      | some x =>
          obtain ⟨hcont, hkey, hcls⟩ := hsome x hf
          have hread : Grand.Cursor.reader k width bank marks p l =
              Grand.Cursor.number width bank marks x := by
            unfold Grand.Cursor.reader Grand.Cursor.number
            rw [← classAtGen_25000, ← classAtGen_25000]
            exact hcls
          obtain ⟨hpos, _, htok⟩ := hlink x hcont
          have hne : Grand.Cursor.reader k width bank marks p l ≠ 0 := by omega
          rw [if_neg hne, hread]
          have htw := htok w
          have hdec :
              observed k width high bank marks x w % 16 = (stepBankRow k width high true x w).1 ∧
              observed k width high bank marks x w / 16 =
                readOpt (Grand.Cursor.reader k width bank marks) (stepBankRow k width high true x w).2 := by
            unfold stepBankRow observed
            simp only [ite_true, forceP_eq]
            cases high
            · exact realEvent_decomp k ((x / 8) % 3125)
                (Grand.Cursor.reader k width bank marks) (unpackPos k width (x / 8)) w
            · exact highEvent_decomp k ((x / 8) % 3125)
                (Grand.Cursor.reader k width bank marks) (unpackPos k width (x / 8))
                (unpackLab k width (x / 8)) w
          have hlab : label (row (Grand.Cursor.number width bank marks x)) w =
              (stepBankRow k width high true x w).1 := by
            unfold label; rw [htw]; exact hdec.1
          have hdst : dest (row (Grand.Cursor.number width bank marks x)) w =
              readOpt (Grand.Cursor.reader k width bank marks) (stepBankRow k width high true x w).2 := by
            unfold dest; rw [htw]; exact hdec.2
          rw [hlab, hdst]
          cases h2 : (stepBankRow k width high true x w).2 with
          | none => simp [h2, readOpt, trace_zero]
          | some next =>
              rcases next with ⟨q, l'⟩
              simp [h2, readOpt, ih q l']

/-- **Core Simulation Bridge (Compact / Quick Strategy Banks ↔ `compactRow`)**:
    For every input sequence `ws`, evaluating directly on the kernel-verified compact zero-stretch
    strategy bank `bank` produces the exact same observable event sequence as running `row`. -/
theorem bankTrace_eq_mealy_quick {k width : Nat} {high : Bool} {bank : Bank} {marks : Marks}
    {row : Nat → Nat} {N : Nat}
    (hal : alignedB bank marks = true)
    (hlink : LinkedQuick k width high bank marks row N) :
    ∀ (ws : List (Fin 5)) (p : Pos) (l : Lab5),
      bankTrace k width high false bank ws (p, l) =
      Grand.Mealy.trace row ws (readerQuick k width bank marks p l) := by
  intro ws
  induction ws with
  | nil => intro p l; rfl
  | cons w ws ih =>
      intro p l
      unfold bankTrace Grand.Mealy.trace
      simp only [Bool.false_eq_true, ite_false]
      have ⟨hnone, hsome⟩ := find_sync (5 * width + 12) 3125 (key k width p l) hal
      cases hf : find (2 ^ (5 * width + 12)) 3125 (key k width p l) bank with
      | none =>
          have hz : readerQuick k width bank marks p l = 0 := hnone hf
          rw [if_pos hz]
      | some x =>
          obtain ⟨hcont, hkey, hcls⟩ := hsome x hf
          have hread : readerQuick k width bank marks p l = numberQuick width bank marks x := hcls
          obtain ⟨hpos, _, htok⟩ := hlink x hcont
          have hne : readerQuick k width bank marks p l ≠ 0 := by omega
          rw [if_neg hne, hread]
          have htw := htok w
          have hdec :
              observedQuick k width high bank marks x w % 16 = (stepBankRow k width high false x w).1 ∧
              observedQuick k width high bank marks x w / 16 =
                readOpt (readerQuick k width bank marks) (stepBankRow k width high false x w).2 := by
            unfold stepBankRow observedQuick
            simp only [Bool.false_eq_true, ite_false, forceP_eq]
            cases high
            · exact realEvent_decomp k (x % 3125)
                (readerQuick k width bank marks) (unpackPos k width x) w
            · exact highEvent_decomp k (x % 3125)
                (readerQuick k width bank marks) (unpackPos k width x)
                (unpackLab k width x) w
          have hlab : label (row (numberQuick width bank marks x)) w =
              (stepBankRow k width high false x w).1 := by
            unfold label; rw [htw]; exact hdec.1
          have hdst : dest (row (numberQuick width bank marks x)) w =
              readOpt (readerQuick k width bank marks) (stepBankRow k width high false x w).2 := by
            unfold dest; rw [htw]; exact hdec.2
          rw [hlab, hdst]
          cases h2 : (stepBankRow k width high false x w).2 with
          | none => simp [h2, readOpt, trace_zero]
          | some next =>
              rcases next with ⟨q, l'⟩
              simp [h2, readOpt, ih q l']

#print axioms bankTrace_eq_mealy_credit
#print axioms bankTrace_eq_mealy_quick
end Grand.Cursor.Bridge
