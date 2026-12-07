import C4W5.Edge.CrossTransitions
import C4W5.Base.Mirror

namespace Grand.Cross
open Connect4 (Player)
open Connect4.NarrowBoards
set_option maxHeartbeats 4000000
set_option linter.deprecated false

private theorem whiteAt {m : Nat} {s : Shape} {g : Marker} {h : Fin 5 → Nat} (x y : Nat)
    (hx : x<5) (hy : y<2*m) (hl : y<h ⟨x,hx⟩) (w : ¬ colorB s g x y) :
    cellAtInt (2*m) (board s g h) (x:Int) (y:Int) = some .white := by
  unfold cellAtInt
  split
  · split
    · simpa [board,ink,w] using stone_word s g x (h ⟨x,hx⟩) y hl
    · omega
  · omega

private theorem whiteLine {m : Nat} {s : Shape} {st : Phase} {h : Fin 5 → Nat}
    (fam : family m s) (r : Ready m s st h) (height : 4≤h 0) :
    HasFour (2*m) (board s st.marker h) .white := by
  have a:=r.a; have c:=r.c; have mid:=r.mid; have top:=r.top
  unfold family at fam
  have h1 : 2*s.i≤h 1 := by
    rcases st with _ | q | ⟨q,p,z⟩
    · simp [config] at top; omega
    · simp [config] at top; omega
    · cases p <;> simp [config,Side.col,Side.other] at top <;> omega
  refine Or.inr (Or.inr (Or.inr ⟨0,3,?_⟩))
  intro j; fin_cases j
  · exact whiteAt 0 3 (by decide) (by omega) (by change 3<h 0; omega) (by norm_num [colorB,Grand.Passive.band]; omega)
  · exact whiteAt 1 2 (by decide) (by omega) (by change 2<h 1; omega)
      (by norm_num [colorB,highB]; split_ifs <;> omega)
  · exact whiteAt 2 1 (by decide) (by omega) (by change 1<h 2; omega) (by norm_num [colorB])
  · exact whiteAt 3 0 (by decide) (by omega) (by change 0<h 3; omega) (by norm_num [colorB,Grand.Passive.band]; omega)

private theorem roundLoss {H k : Nat} {b : Board 5} (tm : toMove b = .black)
    (nb : ¬ HasFour H b .black) (nf : ¬ BoardFull H b)
    (step : ∀ x, Legal H b x → ¬ HasFour H (play b x .black) .black ∧
      ∃ e, Legal H (play b x .black) e ∧ ¬ SafeFor H .black k (play (play b x .black) e .white)) :
    ¬ SafeFor H .black (k+2) b := by
  intro hs
  have path:=hs.2
  simp only [tm,nb,nf,false_or] at path
  obtain ⟨x,hl,next⟩:=path
  obtain ⟨nb',e,l,bad⟩:=step x hl
  have wt : toMove (play b x .black)=.white := by rw [toMove_play,tm]; rfl
  have nf' : ¬ BoardFull H (play b x .black) := fun h => by
    have := h e; unfold Legal at l; omega
  have continuation:=next.2
  simp only [wt,reduceCtorEq,ite_false,nb',nf',false_or] at continuation
  exact bad (continuation e l)

theorem cross_loss_depth (m : Nat) (s : Shape) (fam : family m s)
    (depth : Nat) (st : Phase) (h : Fin 5 → Nat) (r : Ready m s st h)
    (rank : depth+totalStones (board s st.marker h)=5*(2*m)) :
    ¬ SafeFor (2*m) .black depth (board s st.marker h) := by
  induction depth using Nat.strong_induction_on generalizing st h with
  | h depth ih =>
    by_cases white : HasFour (2*m) (board s st.marker h) .white
    · exact previous_win_rejected (p:=.black) white _
    have small : h 0≤2 := by
      have p:=r.evenA
      by_contra n
      exact white (whiteLine fam r (by omega))
    have hm : 3≤m := by unfold family at fam; omega
    have enough : 2≤depth := by
      have h1:=r.upper 1; have h2:=r.upper 2; have h3:=r.upper 3; have h4:=r.upper 4
      simp [totalStones,Fin.sum_univ_five,board] at rank; omega
    have nf : ¬ BoardFull (2*m) (board s st.marker h) := by
      intro f; have bound:=f 0; simp [board] at bound; omega
    suffices bad : ¬ SafeFor (2*m) .black ((depth-2)+2) (board s st.marker h) by
      simpa only [show depth-2+2=depth by omega] using bad
    apply roundLoss (blackTurn r) (no_black fam (validCut r) (by omega)) nf
    intro x legal
    have hl : h x<2*m := by simpa [Legal,board] using legal
    have hnext:=nextReady r x hl
    have colors:=dropColors r x hl
    have same:=reink r x
    generalize act : action m st h x=d at hnext colors same
    obtain ⟨st',e⟩:=d
    obtain ⟨l,r'⟩:=hnext
    obtain ⟨black,wh⟩:=colors
    have first : play (board s st.marker h) x .black=board s st'.marker (addOne h x) := by
      rw [same,←black,ink_drop]
    have both : play (play (board s st.marker h) x .black) e .white =
        board s st'.marker (addOne (addOne h x) e) := by
      rw [first,←wh,ink_drop]
    refine ⟨?_,e,?_,?_⟩
    · rw [first]
      apply no_black fam (validCut r')
      unfold addOne; split_ifs <;> omega
    · rw [first]; simpa [Legal,board] using l
    · rw [both]
      apply ih (depth-2) (by omega) _ _ r'
      have count:=congrArg totalStones both
      rw [totalStones_play,totalStones_play] at count
      change depth-2+totalStones (board s st'.marker (addOne (addOne h x) e))=5*(2*m)
      rw [←count]
      omega

def seed (s : Shape) : Grand.Passive.Seed := ⟨s.a,s.i,s.c,s.i⟩

private theorem rootEq (m : Nat) (s : Shape) :
    board s Phase.start.marker (Grand.Passive.base (seed s) m) =
    Grand.Passive.board (seed s) (Grand.Passive.base (seed s) m) := by
  have colEq (x : Fin 5) (y : Nat) (hy : y<Grand.Passive.base (seed s) m x) :
      colorB s Phase.start.marker x.val y ↔ Grand.Passive.colorB (seed s) x.val y := by
    rcases five x with rfl|rfl|rfl|rfl|rfl
    · rfl
    · change y<2*s.i at hy
      change highB s initial 1 y ↔ Grand.Passive.band s.i y
      unfold highB Grand.Passive.band
      rw [if_pos (by omega)]; omega
    · rfl
    · rfl
    · change y<2*s.i at hy
      change highB s initial 4 y ↔ Grand.Passive.band s.i y
      unfold highB Grand.Passive.band
      rw [if_pos (by omega)]; omega
  funext x
  unfold board Grand.Passive.board word Grand.Passive.word
  congr 1; funext j
  simp only [ink,Grand.Passive.ink,colEq x j.val j.isLt]

theorem capped_cross_family (m : Nat) (s : Shape) (fam : family m s) :
    ¬ CanAvoidLoss (2*m) .black (Grand.Passive.board (seed s) (Grand.Passive.base (seed s) m)) := by
  rw [←rootEq]
  let h:=Grand.Passive.base (seed s) m
  have ready : Ready m s .start h := by
    unfold family at fam
    have h0 : h 0=2*s.a := rfl
    have h1 : h 1=2*s.i := rfl
    have h2 : h 2=2*m := rfl
    have h3 : h 3=2*s.c := rfl
    have h4 : h 4=2*s.i := rfl
    refine ⟨by omega,by omega,by omega,by omega,h2,⟨h1,h4⟩,?_⟩
    intro x; rcases five x with rfl|rfl|rfl|rfl|rfl <;> omega
  have limit : totalStones (board s Phase.start.marker h)≤5*(2*m) := by
    have u0:=ready.upper 0; have u1:=ready.upper 1; have u2:=ready.upper 2
    have u3:=ready.upper 3; have u4:=ready.upper 4
    simp [totalStones,Fin.sum_univ_five,board]; omega
  intro safe
  apply cross_loss_depth m s fam (5*(2*m)-totalStones (board s Phase.start.marker h)) .start h ready (by omega)
  exact safe _

theorem capped_cross_mirror (m : Nat) (s : Shape) (fam : family m s) :
    ¬ CanAvoidLoss (2*m) .black (C4W5.mirror (Grand.Passive.board (seed s) (Grand.Passive.base (seed s) m))) :=
  fun hs => capped_cross_family m s fam (C4W5.safe_of_mirror hs)

#print axioms capped_cross_family
#print axioms capped_cross_mirror
end Grand.Cross
