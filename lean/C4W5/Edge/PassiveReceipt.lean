import C4W5.Edge.PassiveGeometry

namespace Grand.Passive
open Connect4 (Player)
open Connect4.NarrowBoards Grand.CapArithmetic
set_option maxHeartbeats 3000000
set_option linter.deprecated false

structure Ready (m : Nat) (s : Seed) (h : Fin 5 → Nat) : Prop where
  lower : ∀ i, base s m i ≤ h i
  upper : ∀ i, h i ≤ 2*m
  even : ∀ i, h i % 2 = 0

private theorem whiteAt {m : Nat} {s : Seed} {h : Fin 5 → Nat} (x y : Nat)
    (hx : x<5) (hy : y<2*m) (hl : y<h ⟨x,hx⟩) (hw : ¬ colorB s x y) :
    cellAtInt (2*m) (board s h) (x:Int) (y:Int) = some .white := by
  unfold cellAtInt
  split
  · split
    · simpa [board,ink,hw] using stone_word s x (h ⟨x,hx⟩) y hl
    · omega
  · omega

private theorem trapWhite {m : Nat} {s : Seed} {h : Fin 5 → Nat}
    (hm : 3≤m) (ready : Ready m s h) (i : Fin 5) (t : trapped s i) (high : 4≤h i) :
    HasFour (2*m) (board s h) .white := by
  have h1 := ready.lower 1; have h2 := ready.lower 2; have h3 := ready.lower 3
  change 2*s.b ≤ h 1 at h1
  change 2*m ≤ h 2 at h2
  change 2*s.c ≤ h 3 at h3
  rcases t with ⟨rfl,t⟩|⟨rfl,t⟩ <;> unfold trap at t
  · refine Or.inr (Or.inr (Or.inr ⟨0,3,?_⟩))
    intro j; fin_cases j
    · exact whiteAt 0 3 (by decide) (by omega) (by change 3 < h 0; omega) (by norm_num [colorB,side,band]; omega)
    · exact whiteAt 1 2 (by decide) (by omega) (by change 2 < h 1; omega) (by norm_num [colorB,side,band]; omega)
    · exact whiteAt 2 1 (by decide) (by omega) (by change 1 < h 2; omega) (by norm_num [colorB])
    · exact whiteAt 3 0 (by decide) (by omega) (by change 0 < h 3; omega) (by norm_num [colorB,side,band]; omega)
  · refine Or.inr (Or.inr (Or.inl ⟨1,0,?_⟩))
    intro j; fin_cases j
    · exact whiteAt 1 0 (by decide) (by omega) (by change 0 < h 1; omega) (by norm_num [colorB,side,band]; omega)
    · exact whiteAt 2 1 (by decide) (by omega) (by change 1 < h 2; omega) (by norm_num [colorB])
    · exact whiteAt 3 2 (by decide) (by omega) (by change 2 < h 3; omega) (by norm_num [colorB,side,band]; omega)
    · exact whiteAt 4 3 (by decide) (by omega) (by change 3 < h 4; omega) (by norm_num [colorB,side,band]; omega)

private theorem blackTurn {m : Nat} {s : Seed} {h : Fin 5 → Nat} (r : Ready m s h) :
    toMove (board s h) = .black := by
  have h0:=r.even 0; have h1:=r.even 1; have h2:=r.even 2
  have h3:=r.even 3; have h4:=r.even 4
  simp [toMove,totalStones,Fin.sum_univ_five,board,Nat.add_mod,h0,h1,h2,h3,h4]

def raiseBy (h : Fin 5 → Nat) (i : Fin 5) (n : Nat) := Function.update h i (h i+n)

private theorem playInk (s : Seed) (h : Fin 5 → Nat) (i : Fin 5) :
    play (board s h) i (ink s i (h i)) = board s (raiseBy h i 1) := by
  funext j
  by_cases same : j=i
  · subst j; simp [board,raiseBy,play,word_next]
  · simp [board,raiseBy,play,same]

private theorem drops {m : Nat} {s : Seed} {h : Fin 5 → Nat} (r : Ready m s h)
    {i : Fin 5} (legal : h i<2*m) :
    play (board s h) i .black = board s (raiseBy h i 1) ∧
    play (play (board s h) i .black) i .white = board s (raiseBy h i 2) := by
  have ne : i≠2 := by
    rintro rfl
    have lc:=r.lower 2
    simp [base] at lc
    omega
  have ne' : (i.val:Int)≠2 := by
    intro eq
    apply ne
    exact Fin.ext (by omega)
  have lower := r.lower i
  simp [base,ne] at lower
  have even := r.even i
  have b : ink s i (h i) = .black := by simp [ink,colorB,ne',band]; omega
  have w : ink s i (raiseBy h i 1 i) = .white := by
    simp [ink,colorB,ne',band,raiseBy]; omega
  have first : play (board s h) i .black = board s (raiseBy h i 1) := by
    rw [← b,playInk]
  refine ⟨first,?_⟩
  rw [first,← w,playInk]
  congr 1
  funext j
  by_cases same : j=i
  · subst j; simp [raiseBy,Nat.add_assoc]
  · simp [raiseBy, same]

private theorem nextReady {m : Nat} {s : Seed} {h : Fin 5 → Nat} (r : Ready m s h)
    (i : Fin 5) (hl : h i<2*m) : Ready m s (raiseBy h i 2) := by
  constructor
  · intro j; have := r.lower j
    by_cases eq : j=i <;> simp [raiseBy,eq] at * <;> omega
  · intro j; have := r.upper j; have := r.even i
    by_cases eq : j=i <;> simp [raiseBy,eq] at * <;> omega
  · intro j; have := r.even j
    by_cases eq : j=i <;> simp [raiseBy,eq] at * <;> omega

private theorem roundLoss {H k : Nat} {B : Board 5} (tm : toMove B = .black)
    (nb : ¬ HasFour H B .black) (nf : ¬ BoardFull H B)
    (step : ∀ i, Legal H B i →
      ¬ HasFour H (play B i .black) .black ∧ Legal H (play B i .black) i ∧
      ¬ SafeFor H .black k (play (play B i .black) i .white)) :
    ¬ SafeFor H .black (k+2) B := by
  intro hs
  have path:=hs.2
  simp only [tm,nb,nf,false_or] at path
  obtain ⟨i,hi,next⟩:=path
  obtain ⟨nb',hi',bad⟩:=step i hi
  have wt : toMove (play B i .black)=.white := by rw [toMove_play,tm]; rfl
  have nf' : ¬ BoardFull H (play B i .black) := fun h => by
    have := h i; unfold Legal at hi'; omega
  have path':=next.2
  simp only [wt,reduceCtorEq,ite_false,nb',nf',false_or] at path'
  exact bad (path' i hi')

theorem passive_loss_depth (m : Nat) (s : Seed) (hm : 3≤m)
    (hasTrap : trap s.a s.b s.c ∨ trap s.d s.c s.b)
    (noL : ¬canWin m s.a s.b s.c) (noR : ¬canWin m s.d s.c s.b)
    (r : Nat) (h : Fin 5 → Nat) (ready : Ready m s h)
    (rank : r + totalStones (board s h) = 5*(2*m)) :
    ¬ SafeFor (2*m) .black r (board s h) := by
  induction r using Nat.strong_induction_on generalizing h with
  | h r ih =>
    by_cases white : HasFour (2*m) (board s h) .white
    · exact previous_win_rejected (p:=.black) white _
    have small : ∀ i, trapped s i → h i≤2 := by
      intro i t; have even:=ready.even i
      by_contra bad; exact white (trapWhite hm ready i t (by omega))
    have edge : h 0≤2 ∨ h 4≤2 := hasTrap.elim
      (fun t => Or.inl (small 0 (Or.inl ⟨rfl,t⟩)))
      (fun t => Or.inr (small 4 (Or.inr ⟨rfl,t⟩)))
    have enough : 2≤r := by
      have h0:=ready.upper 0; have h1:=ready.upper 1; have h2:=ready.upper 2
      have h3:=ready.upper 3; have h4:=ready.upper 4
      simp [totalStones,Fin.sum_univ_five,board] at rank; omega
    have nf : ¬ BoardFull (2*m) (board s h) := by
      intro full; have a:=full 0; have d:=full 4; simp [board] at a d; omega
    suffices bad : ¬ SafeFor (2*m) .black ((r-2)+2) (board s h) by
      simpa only [show r-2+2=r by omega] using bad
    apply roundLoss (blackTurn ready) (no_black (fun i t => by have:=small i t; omega) noL noR) nf
    intro i legal
    have hl : h i<2*m := by simpa [Legal,board] using legal
    have even:=ready.even i
    obtain ⟨first,both⟩:=drops ready hl
    refine ⟨?_,?_,?_⟩
    · rw [first]; apply no_black _ noL noR
      intro j tj; have bound:=small j tj
      by_cases eq : j=i <;> simp [raiseBy,eq] at * <;> omega
    · rw [first]; simp only [Legal,board,word_length,raiseBy,Function.update_self]; omega
    · rw [both]
      apply ih (r-2) (by omega) _ (nextReady ready i hl)
      have stones := congrArg totalStones both
      rw [totalStones_play,totalStones_play] at stones
      omega

theorem capped_passive_families (m : Nat) (s : Seed) (hm : 3≤m)
    (ha : s.a≤m) (hb : s.b≤m) (hc : s.c≤m) (hd : s.d≤m)
    (forms : leftForms m s.a s.b s.c s.d ∨ leftForms m s.d s.c s.b s.a) :
    ¬ CanAvoidLoss (2*m) .black (board s (base s m)) := by
  obtain ⟨t,l,r⟩:= (passive_iff _ _ _ _ _ hm ha hb hc hd).mpr forms
  have ready : Ready m s (base s m) := by
    refine ⟨fun _ => le_refl _,?_,?_⟩ <;> intro i <;>
      unfold base side <;> split_ifs <;> omega
  have sum : totalStones (board s (base s m))≤5*(2*m) := by
    simp [totalStones,Fin.sum_univ_five,board,base,side]; omega
  intro safe
  apply passive_loss_depth m s hm t l r (5*(2*m)-totalStones (board s (base s m))) _ ready (by omega)
  exact safe _

#print axioms capped_passive_families
end Grand.Passive
