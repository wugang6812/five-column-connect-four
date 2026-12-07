import C4W5.Cert.Real
import C4W5.Cert.ZoneC

namespace Grand.Loss
open Connect4.NarrowBoards C4W5

def Bad (H k : Nat) (p : Pos) : Prop := ¬SafeFor H .black k p.toBoard
def legalAt (H : Nat) (p : Pos) (c : Fin 5) : Bool := Nat.blt (p.ht c.val) H
def pre (H parity : Nat) (p : Pos) (x : Fin 5) : Bool :=
  p.wfB H && !p.hasFourF .black && (p.total%2==parity) && legalAt H p x
def next (H k : Nat) (p : Pos) (x : Fin 5) : Prop :=
  if legalAt H p x then Bad H k (p.push x.val .black) else True

private theorem legal_iff {H : Nat} (p : Pos) (c : Fin 5) :
    legalAt H p c=true ↔ Legal H p.toBoard c := by
  simp [legalAt,Legal,Pos.height,Nat.blt_eq]

private theorem decomp {H n : Nat} {p : Pos} {x : Fin 5} (s : pre H n p x=true) :
    p.WF H ∧ ¬ HasFour H p.toBoard .black ∧ p.total%2=n ∧ Legal H p.toBoard x := by
  simp only [pre,Bool.and_eq_true,Bool.not_eq_true',beq_iff_eq] at s
  rcases s with ⟨⟨⟨wf,b⟩,par⟩,l⟩
  have v:=Pos.wfB_sound wf
  refine ⟨v,?_,par,(legal_iff _ _).mp l⟩
  intro hb
  have yes:=(hasFourF_iff v .black).mpr hb
  simp_all

theorem terminal {H k : Nat} {p : Pos} (w : p.wfB H=true) (l : p.hasFourF .white=true) :
    Bad H k p := previous_win_rejected (p:=.black) ((hasFourF_iff (Pos.wfB_sound w) .white).mp l) k

theorem white {H k : Nat} {p : Pos} (x : Fin 5) (s : pre H 1 p x=true)
    (child : Bad H k (p.push x.val .white)) : Bad H (k+1) p := by
  obtain ⟨wf,nb,par,l⟩:=decomp s
  have tm : toMove p.toBoard=.white := by
    unfold toMove; rw [Pos.totalStones_eq,if_neg (by omega)]
  have nf : ¬BoardFull H p.toBoard := fun f => by
    have := f x; unfold Legal at l; omega
  intro safe
  have path:=safe.2
  simp only [tm,reduceCtorEq,ite_false,nb,nf,false_or] at path
  apply child
  rw [Pos.toBoard_push wf]
  exact path x l

theorem five (P : Fin 5 → Prop) (a : P 0) (b : P 1) (c : P 2) (d : P 3) (e : P 4) :
    ∀ x,P x := by intro x; fin_cases x <;> assumption

theorem black {H k : Nat} {p : Pos} (someFree : Fin 5) (s : pre H 0 p someFree=true)
    (children : ∀ x,next H k p x) : Bad H (k+1) p := by
  obtain ⟨wf,nb,par,free⟩:=decomp s
  have tm : toMove p.toBoard=.black := by
    unfold toMove; rw [Pos.totalStones_eq,if_pos par]
  have nf : ¬BoardFull H p.toBoard := fun f => by
    have := f someFree; unfold Legal at free; omega
  intro safe
  have path:=safe.2
  simp only [tm,nb,nf,false_or] at path
  obtain ⟨x,l,sub⟩:=path
  have n:=children x
  simp only [next,(legal_iff _ _).mpr l,ite_true] at n
  apply n; rw [Pos.toBoard_push wf]; exact sub

#print axioms black
#print axioms white
end Grand.Loss
