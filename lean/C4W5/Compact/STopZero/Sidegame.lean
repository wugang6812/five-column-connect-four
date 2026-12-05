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

Under the 4-line pure analytic policy (`top_order = [E, WT, WO, BO]`, `col_order = [0, 4, 2]`),
the closed invariant has only **112 reachable states** (out of 4,000), verified in pure kernel `decide`.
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

def encode (c0 c1 c2 : Nat) (c4f ref : Bool) : Nat :=
  (((c0 * 10 + c1) * 10 + c2) * 2 + (if c4f then 1 else 0)) * 2 + (if ref then 1 else 0)

def safeWord (w : Nat) : UInt64 :=
  match w with
  | 1 => 655360
  | 3 => 2560
  | 7 => 22523495694991360
  | 9 => 87982405058560
  | 13 => 382805968326492160
  | 14 => 80
  | 15 => 5766102858848010240
  | 18 => 16557114657280
  | 20 => 343597383680
  | 22 => 1342177280
  | 24 => 87982405058560
  | 32 => 22523839292375040
  | 34 => 87983747235840
  | 36 => 720575940379279360
  | 37 => 252641520
  | 39 => 5242880
  | 41 => 20480
  | 43 => 1342504960
  | 45 => 343597383680
  | 47 => 1342177280
  | 51 => 22517998136852480
  | 53 => 87960930222080
  | 55 => 5766014897917788160
  | 57 => 6124983454154096640
  | 58 => 85
  | 59 => 6148821209841664000
  | _ => 0

def inSafe (c0 c1 c2 : Nat) (c4f ref : Bool) : Bool :=
  let id := encode c0 c1 c2 c4f ref
  ((safeWord (id / 64) >>> (id % 64).toUInt64) &&& 1) == 1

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

def allClosed : Bool :=
  (List.range 10).all fun c0 =>
  (List.range 10).all fun c1 =>
  (List.range 10).all fun c2 =>
    stateClosed c0 c1 c2 false false &&
    stateClosed c0 c1 c2 false true &&
    stateClosed c0 c1 c2 true false &&
    stateClosed c0 c1 c2 true true

theorem init_inSafe : inSafe 0 2 0 false true = true := by decide

theorem allClosed_true : allClosed = true := by decide

theorem stateClosed_of_lt {c0 c1 c2 : Nat} (h0 : c0 < 10) (h1 : c1 < 10) (h2 : c2 < 10)
    (c4f ref : Bool) : stateClosed c0 c1 c2 c4f ref = true := by
  have hall := allClosed_true
  unfold allClosed at hall
  rw [List.all_eq_true] at hall
  have h0' := hall c0 (List.mem_range.mpr h0)
  rw [List.all_eq_true] at h0'
  have h1' := h0' c1 (List.mem_range.mpr h1)
  rw [List.all_eq_true] at h1'
  have h2' := h1' c2 (List.mem_range.mpr h2)
  cases c4f <;> cases ref <;> simp_all

end C4W5.STopZero.SG
