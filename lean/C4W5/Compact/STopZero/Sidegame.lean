import C4W5.Compact.STopZero.Common

/-!
# Zero-Shard `STop` — Unified 2-Line Sidegame (Block C)

Uniform 10-state encoding per side column (`0..9`):
- `0`: `(z=0, E,  gotB=false)`   (empty, before critical cell)
- `1`: `(z=0, WT, gotB=false)`   (single uncovered White at bottom)
- `2`: `(z=0, BO, gotB=false)`   (odd len, Black top, before critical cell)
- `3`: `(z=0, WO, gotB=false)`   (even len, Black top, before critical cell)
- `4`: `(z=1, BO, gotB=false)`   (odd len, Black top, after critical cell, White owns it)
- `5`: `(z=1, BO, gotB=true)`    (odd len, Black top, after critical cell, Black owns it)
- `6`: `(z=1, WO, gotB=false)`   (even len, Black top, after critical cell, White owns it)
- `7`: `(z=1, WO, gotB=true)`    (even len, Black top, after critical cell, Black owns it)
- `8`: `(z=2, F,  gotB=false)`   (full, White owns critical cell)
- `9`: `(z=2, F,  gotB=true)`    (full, Black owns critical cell)

Under the 4-line pure analytic fallback policy (`top_order = [E, WT, WO, BO]`, `col_order = [0, 4, 2]`),
the closed invariant `inSafe` is expressed directly as a 4-line Boolean parity/flank formula
(`live`, `level`, `flanks`, `inSafe`) with zero state bitmap and zero `decide` table enumeration.
-/

namespace C4W5.STopZero.SG

def isFull (c : Nat) : Bool := decide (8 ≤ c)

def gotB (c : Nat) : Bool := c == 5 || c == 7 || c == 9

def topPrio (c : Nat) : Nat :=
  match c with
  | 0 => 0
  | 1 => 1
  | 3 | 6 | 7 => 2
  | _ => 3

def isBWin (c0 c1 c2 : Nat) : Bool :=
  (gotB c0 && gotB c1) || (gotB c1 && gotB c2)

def fbOuts (c : Nat) : List Nat :=
  match c with
  | 0 => [2]
  | 1 => [3]
  | 2 => [3]
  | 3 => [2, 5]
  | 4 => [6, 8]
  | 5 => [7, 9]
  | 6 => [4]
  | 7 => [5]
  | _ => []

/-- Returns `some 0` (real col 0), `some 2` (real col 4), `some 1` (real col 2), or `none`. -/
def chooseFb (c0 c1 c2 : Nat) : Option Nat :=
  let cand0 := if !isFull c0 then some (topPrio c0, 0) else none
  let cand2 := if !isFull c2 then some (topPrio c2, 2) else none
  let cand1 := if !isFull c1 then some (topPrio c1, 1) else none
  let pick (a b : Option (Nat × Nat)) : Option (Nat × Nat) :=
    match a, b with
    | none, x => x
    | x, none => x
    | some (pa, ia), some (pb, ib) => if pa ≤ pb then some (pa, ia) else some (pb, ib)
  (pick (pick cand0 cand2) cand1).map Prod.snd

/-- An unfilled odd column that is still on track to secure its critical cell,
    including a single uncovered bottom White stone. -/
def live (c : Nat) : Bool := c == 1 || c == 2 || c == 5

/-- A nonempty column of even height, including full columns. -/
def level (c : Nat) : Bool := c == 3 || c == 6 || c == 7 || c == 8 || c == 9

/-- Outer-flank relation while the center column remains open on odd height. -/
def flanks (a b : Nat) (ref : Bool) : Bool :=
  (ref && a == 0 && b == 0) ||
  (live a && live b && !(a == 1 && b == 1)) ||
  (a == 9 && level b) || (level a && b == 9)

/-- Pure parity invariant replacing the 112-state bitmap: before the center fills it stays
    on odd height (`2` or `5`); after a successful center cap (`9`) only one live flank (`2`)
    is needed while the other flank is empty or `level`. -/
def inSafe (a c b : Nat) (_full ref : Bool) : Bool :=
  isBWin a c b ||
  ((c == 2 || c == 5) && flanks a b ref) ||
  (c == 9 && ((a == 2 && (b == 0 || level b)) ||
    ((a == 0 || level a) && b == 2)))

def checkFb (c0 c1 c2 : Nat) (c4f ref : Bool) : Bool :=
  match chooseFb c0 c1 c2 with
  | none => c4f
  | some 0 => (fbOuts c0).all (fun nc => inSafe nc c1 c2 c4f ref)
  | some 1 => (fbOuts c1).all (fun nc => inSafe c0 nc c2 c4f ref)
  | some 2 => (fbOuts c2).all (fun nc => inSafe c0 c1 nc c4f ref)
  | some _ => false

def stateClosed (c0 c1 c2 : Nat) (c4f ref : Bool) : Bool :=
  if !inSafe c0 c1 c2 c4f ref || isBWin c0 c1 c2 then true
  else
    -- 1. Cross critical cell
    let okCross0 := match c0 with | 2 => inSafe 5 c1 c2 c4f ref | 3 => inSafe 6 c1 c2 c4f ref | _ => true
    let okCross1 := match c1 with | 2 => inSafe c0 5 c2 c4f ref | 3 => inSafe c0 6 c2 c4f ref | _ => true
    let okCross2 := match c2 with | 2 => inSafe c0 c1 5 c4f ref | 3 => inSafe c0 c1 6 c4f ref | _ => true
    -- 2. Cap
    let okCap0 := match c0 with | 4 => checkFb 8 c1 c2 c4f ref | 5 => checkFb 9 c1 c2 c4f ref | _ => true
    let okCap1 := match c1 with | 4 => checkFb c0 8 c2 c4f ref | 5 => checkFb c0 9 c2 c4f ref | _ => true
    let okCap2 := match c2 with | 4 => checkFb c0 c1 8 c4f ref | 5 => checkFb c0 c1 9 c4f ref | _ => true
    -- 3. Fill side col (including direct cross+fill from 3 -> 8)
    let okFill0 := match c0 with | 3 | 6 => inSafe 8 c1 c2 c4f ref | 7 => inSafe 9 c1 c2 c4f ref | _ => true
    let okFill1 := match c1 with | 3 | 6 => inSafe c0 8 c2 c4f ref | 7 => inSafe c0 9 c2 c4f ref | _ => true
    let okFill2 := match c2 with | 3 | 6 => inSafe c0 c1 8 c4f ref | 7 => inSafe c0 c1 9 c4f ref | _ => true
    -- 3b. Fill col 3
    let okFill3 := if !c4f then inSafe c0 c1 c2 true ref else true
    -- 4. Empty bottom of col 0 or col 2
    let okEmp0 := if c0 == 0 then
      if ref && c2 == 0 then (fbOuts c2).all (fun nc => inSafe 1 c1 nc c4f false)
      else inSafe 3 c1 c2 c4f ref
      else true
    let okEmp2 := if c2 == 0 then
      if ref && c0 == 0 then (fbOuts c0).all (fun nc => inSafe nc c1 1 c4f false)
      else inSafe c0 c1 3 c4f ref
      else true
    -- 5. Stack on WT
    let okStk0 := if c0 == 1 then inSafe 2 c1 c2 c4f ref && inSafe 5 c1 c2 c4f ref else true
    let okStk2 := if c2 == 1 then inSafe c0 c1 2 c4f ref else true
    okCross0 && okCross1 && okCross2 &&
    okCap0 && okCap1 && okCap2 &&
    okFill0 && okFill1 && okFill2 && okFill3 &&
    okEmp0 && okEmp2 && okStk0 && okStk2

set_option maxHeartbeats 3000000

theorem init_inSafe : inSafe 0 2 0 false true = true := by rfl

lemma live_cases {c : Nat} (s : live c = true) : c = 1 ∨ c = 2 ∨ c = 5 := by
  simpa [live, or_assoc] using s

lemma level_cases {c : Nat} (s : level c = true) :
    c = 3 ∨ c = 6 ∨ c = 7 ∨ c = 8 ∨ c = 9 := by
  simpa [level, or_assoc] using s

theorem stateClosed_of_lt {c0 c1 c2 : Nat} (_h0 : c0 < 10) (_h1 : c1 < 10) (_h2 : c2 < 10)
    (c4f ref : Bool) : stateClosed c0 c1 c2 c4f ref = true := by
  by_cases safe : inSafe c0 c1 c2 c4f ref = true
  · by_cases win : isBWin c0 c1 c2 = true
    · unfold stateClosed; rw [win]; simp only [Bool.or_true, ite_true]
    simp only [inSafe, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at safe
    rcases safe with ((z | ⟨k, g⟩) | ⟨rfl, g⟩)
    · contradiction
    · simp only [flanks, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at g
      rcases g with ((⟨⟨rfl, rfl⟩, rfl⟩ | ⟨⟨a, b⟩, sep⟩) | ⟨rfl, b⟩) | ⟨a, rfl⟩
      · rcases k with rfl | rfl <;> cases c4f <;> rfl
      · rcases live_cases a with rfl | rfl | rfl <;> rcases live_cases b with rfl | rfl | rfl <;>
          first | (solve | simp at sep) | (rcases k with rfl | rfl <;> cases c4f <;> cases ref <;> rfl)
      · rcases level_cases b with rfl | rfl | rfl | rfl | rfl <;>
          rcases k with rfl | rfl <;> cases c4f <;> cases ref <;> rfl
      · rcases level_cases a with rfl | rfl | rfl | rfl | rfl <;>
          rcases k with rfl | rfl <;> cases c4f <;> cases ref <;> rfl
    · rcases g with ⟨rfl, h | h⟩ | ⟨h | h, rfl⟩
      · subst c2; cases c4f <;> cases ref <;> rfl
      · rcases level_cases h with rfl | rfl | rfl | rfl | rfl <;> cases c4f <;> cases ref <;> rfl
      · subst c0; cases c4f <;> cases ref <;> rfl
      · rcases level_cases h with rfl | rfl | rfl | rfl | rfl <;> cases c4f <;> cases ref <;> rfl
  unfold stateClosed; rw [show inSafe c0 c1 c2 c4f ref = false by simpa using safe]; rfl

end C4W5.STopZero.SG
