import C4W5.Edge.UnifiedKernel
import C4W5.Allis.Strategy

namespace Grand.Openings
open Connect4.NarrowBoards C4W5 C4W5.PackedBank C4W5.CompactZone.ClaimBank Grand.Kernel
open C4W5Gen (RealLeafSound cert_safeP_real)
set_option linter.deprecated false

def checked (h : Nat) (c : Fin 5) (t : Bank) : Bool :=
  all (fmt h (h+1)).radix (realRow h t) t && zmem (fmt h (h+1)) t (root c) zero

private theorem hit {h : Nat} {t : Bank} {p : Pos}
    (hm : zmem (fmt h (h+1)) t p zero = true) :
    ∃ w, Contains (fmt h (h+1)).radix t w ∧ unpackPos h (h+1) w = p := by
  unfold zmem at hm; rw [force_eq] at hm
  split at hm
  · cases hm
  next w found =>
    simp only [Bool.and_eq_true] at hm
    exact ⟨w,find_sound found,Pos.eq_of_beq hm.1⟩

theorem checked_after {h : Nat} {t : Bank} (c : Fin 5) (positive : 0<h)
    (ok : checked h c t=true) : Safe h (play (emptyBoard 5) c .black) := by
  simp only [checked,Bool.and_eq_true] at ok
  obtain ⟨rows,rootHit⟩:=ok
  have run : Pos.run h Pos.empty .black [c]=some (root c) := by
    have lc : Nat.blt 0 h=true := by simpa only [Nat.blt_eq] using positive
    fin_cases c <;> change (if Nat.blt 0 h=true then some _ else none)=_ <;> rw [if_pos lc] <;> rfl
  obtain ⟨eq,nw,nb,_⟩:=root_of_run' run
  change Safe h (playList (emptyBoard 5) .black [c])
  rw [←eq]
  let I:=fun p => ∃ w, Contains (fmt h (h+1)).radix t w ∧ unpackPos h (h+1) w=p
  have leaf : RealLeafSound h .black (fun b => ∃ q,ClaimHyp h b q) := by
    intro b tm hw hb ⟨q,hq⟩; exact claimHyp_safe hq tm hw hb
  intro depth
  refine cert_safeP_real leaf I ?_ depth _ (hit rootHit) nw nb
  rintro p ⟨w,hw,rfl⟩
  refine ⟨fun _ x => replyOf (w%3125) x,realDest h t,?_,?_⟩
  · intro p' dest
    simp only [realDest,Bool.or_eq_true] at dest
    exact dest.elim (fun yes => Or.inl (hit yes))
      (fun yes => Or.inr (claimB_sound (ClaimBits.fast_sound yes)))
  · simpa only [realRow,force_eq,forceP_eq] using all_sound rows hw

theorem white_after {m : Nat} (positive : 1≤m) (c : Fin 5) :
    CanAvoidLoss (2*m) .white (play (emptyBoard 5) c .black) := by
  have safe:=FiveAllis.white_nonloss_five m positive
  intro k
  have path:=(safe (k+1)).2
  have tm : toMove (emptyBoard 5)=.black := by simp [toMove,totalStones,emptyBoard]
  have nf : ¬BoardFull (2*m) (emptyBoard 5) := by
    intro f; have:=f 0; simp [emptyBoard] at this; omega
  have nw := FiveAllis.no_four_empty5 (h:=2*m) .white
  simp only [tm,reduceCtorEq,ite_false,nw,nf,false_or] at path
  exact path c (by simp [Legal,emptyBoard]; omega)

#print axioms checked_after
end Grand.Openings
