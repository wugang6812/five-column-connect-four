import C4W5.Edge.ExitKernel
import C4W5.Edge.SwitchKernel

namespace Grand.Credit.Rules
open C4W5 Connect4.NarrowBoards C4W5.PackedBank Grand.Kernel Grand.Exits Grand.Switch
set_option maxRecDepth 100000
set_option maxHeartbeats 2000000

def radix (width : Nat) := 2^(5*width+15)
def pos (k width x : Nat) := unpackPos k width (x/8)
def labels (k width x : Nat) := unpackLab k width (x/8)
def code (x : Nat) := (x/8)%3125
def credit (x : Nat) := x%8

def member (k width : Nat) (bank : Bank) (b : Nat) (p : Pos) (l : Lab5) : Bool :=
  force (key k width p l) fun y => match find (radix width) 25000 y bank with
  | none => false
  | some x => Nat.ble (credit x) b && (pos k width x).beq p && (labels k width x).beq l

def dest (k width : Nat) (bank hints : Bank) (b : Nat) (p : Pos) (l : Lab5) :=
  member k width bank b p l || exitB k hints p

def chooseFee (cover : Bool) (w e : Nat) : Nat := if cover && e != w then 1 else 0

def rcol (k : Nat) (t u : Bank) (b rep : Nat) (p : Pos) (w : Fin 5) : Bool :=
  if legalB k p w then forceP (p.push w.val .white) fun a =>
    !a.hasFourQ .white && (a.fullF k ||
      (let e := replyFin rep w.val
       legalB k a e && forceP (a.push e.val .black) fun q => q.hasFourQ .black ||
        (let cost := chooseFee (legalB k a w) w.val e.val
         Nat.ble cost b && dest k (k+1) t u (b-cost) q zero)))
  else true

def rrow (k : Nat) (t u : Bank) (x : Nat) :=
  forceP (pos k (k+1) x) fun p => p.wfB k && all5 (rcol k t u (credit x) (code x) p)

def zcol (t u : Bank) (b rep : Nat) (p : Pos) (l : Lab5) (c : Fin 5) :=
  force (l.get c.val) fun lc =>
  if lc=0 then
    (if p.ht c.val<10 then forceP (p.push c.val .white) fun a =>
      !a.hasFourQ .white && (force (replyOf rep c.val) fun e =>
        zWin 10 a l e || ((e==c.val || Nat.ble (p.ht c.val+5) 10) &&
          (let cost := chooseFee true c.val e
           Nat.ble cost b && zOut 10 (dest 10 12 t u (b-cost)) a l e)))
     else dest 10 12 t u b p (l.set c.val 2))
  else if lc=1 then (l.set c.val 2).allDead ||
    (force (replyOf rep c.val) fun e => zWin 10 p (l.set c.val 2) e || zOut 10 (dest 10 12 t u b) p (l.set c.val 2) e)
  else true

def zrow (t u : Bank) (x : Nat) :=
  forceP (pos 10 12 x) fun p => p.wfB 10 && all5 (zcol t u (credit x) (code x) p (labels 10 12 x))

def realChecked (k : Nat) (op : Fin 5) (t u : Bank) :=
  all (radix (k+1)) (rrow k t u) t && member k (k+1) t 5 (root op) zero

def highChecked (t u : Bank) := all (radix 12) (zrow t u) t && member 10 12 t 5 (root 0) zero

end Grand.Credit.Rules
