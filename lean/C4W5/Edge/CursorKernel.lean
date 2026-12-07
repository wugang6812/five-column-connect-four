import C4W5.Edge.MealyKernel
import C4W5.Edge.CreditRules

namespace Grand.Cursor
open C4W5 C4W5.PackedBank Grand.Kernel Grand.Mealy Grand.Switch
set_option maxRecDepth 100000
set_option maxHeartbeats 2000000
set_option linter.deprecated false

/-- A side array for the existing positive bank. It contains only 17-bit class numbers. -/
inductive Marks where
  | leaf (ids : Nat)
  | fork (left right : Marks)

def seek (bits payload ids target : Nat) : Nat → Nat → Nat → Nat
  | 0,_,_ => 0
  | fuel+1,lo,hi =>
    if lo<hi then force (lo+(hi-lo)/2) fun mid =>
      force (((payload >>> (bits*mid)) % (2^bits))/25000) fun key =>
        if key=target then (ids >>> (17*mid)) % 131072
        else if target<key then seek bits payload ids target fuel lo mid
        else seek bits payload ids target fuel (mid+1) hi
    else 0

def classAt (bits target : Nat) : Bank → Marks → Nat
  | .block n p,.leaf m => seek bits p m target 8 0 n
  | .branch cut l r,.fork a b =>
    if target<cut then classAt bits target l a else classAt bits target r b
  | _,_ => 0

def highNext (k : Nat) (p : Pos) (l : Lab5) (e : Nat) : Option (Pos × Lab5) :=
  if l.get e=0 then
    if p.ht e<k then some (p.push e .black,l) else some (p,l.set e 1)
  else if l.get e=1 then some (p,l.set e 2) else none

theorem highNext_out (k : Nat) (mem : Pos → Lab5 → Bool) (p : Pos) (l : Lab5) (e : Nat) :
    zOut k mem p l e = (highNext k p l e).any (fun q => mem q.1 q.2) := by
  simp only [zOut,highNext,force_eq,forceP_eq]
  by_cases h : l.get e=0
  · by_cases low : p.ht e<k <;> simp [h,low]
  · by_cases high : l.get e=1 <;> simp [h,high]

def realEvent (k rep : Nat) (read : Pos → Lab5 → Nat) (p : Pos) (w : Fin 5) : Nat :=
  if legalB k p w then forceP (p.push w.val .white) fun a =>
    if a.fullF k then 8 else
      let e:=replyFin rep w.val
      forceP (a.push e.val .black) fun q =>
        if q.hasFourQ .black then 7 else 16*read q zero+e.val
  else 5

def regular (k rep : Nat) (read : Pos → Lab5 → Nat) (p : Pos) (l : Lab5) (w : Fin 5) : Nat :=
  force (replyOf rep w.val) fun e =>
    if zWin k p l e then 7 else
      match highNext k p l e with
      | none => 15
      | some (q,ls) => 16*read q ls+e

def highEvent (k rep : Nat) (read : Pos → Lab5 → Nat) (p : Pos) (l : Lab5) (w : Fin 5) : Nat :=
  force (l.get w.val) fun l0 =>
    if l0=0 then
      if p.ht w.val<k then forceP (p.push w.val .white) fun a => regular k rep read a l w
      else 16*read p (l.set w.val 2)+6
    else if l0=1 then
      if (l.set w.val 2).allDead then 8 else regular k rep read p (l.set w.val 2) w
    else 5

def reader (k width : Nat) (bank : Bank) (marks : Marks) (p : Pos) (l : Lab5) : Nat :=
  classAt (5*width+15) (key k width p l) bank marks

def observed (k width : Nat) (high : Bool) (bank : Bank) (marks : Marks) (x : Nat) (w : Fin 5) : Nat :=
  let val := x/8
  let rep := val%3125
  let read := reader k width bank marks
  forceP (unpackPos k width val) fun p =>
    if high then highEvent k rep read p (unpackLab k width val) w else realEvent k rep read p w

def number (width : Nat) (bank : Bank) (marks : Marks) (x : Nat) :=
  classAt (5*width+15) (x/25000) bank marks

def rowMatches (k width : Nat) (high : Bool) (bank : Bank) (marks : Marks)
    (row : Nat → Nat) (N x : Nat) : Bool :=
  force (number width bank marks x) fun state =>
    Nat.blt 0 state && Nat.ble state N && force (row state) fun p =>
      all5 fun w => token p w == observed k width high bank marks x w

def Linked (k width : Nat) (high : Bool) (bank : Bank) (marks : Marks)
    (row : Nat → Nat) (N : Nat) : Prop :=
  ∀ x, Contains (2^(5*width+15)) bank x →
    let s := number width bank marks x
    0<s ∧ s≤N ∧ ∀ w, token (row s) w=observed k width high bank marks x w

theorem linked_of_checked {k width high bank marks row N}
    (ok : all (2^(5*width+15)) (rowMatches k width high bank marks row N) bank=true) :
    Linked k width high bank marks row N := by
  intro x mem
  have h:=all_sound ok mem
  simp only [rowMatches,force_eq,Bool.and_eq_true,Nat.blt_eq,Nat.ble_eq,all5,beq_iff_eq] at h
  refine ⟨h.1.1,h.1.2,?_⟩
  obtain ⟨⟨⟨⟨a,b⟩,c⟩,d⟩,e⟩:=h.2
  intro w
  fin_cases w <;> assumption

#print axioms highNext_out
#print axioms linked_of_checked
end Grand.Cursor
