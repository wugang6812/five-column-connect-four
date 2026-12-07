import C4W5.Edge.SwitchKernel
import C4W5.Edge.LongZone

namespace Grand.Credit
open Connect4.NarrowBoards C4W5 Grand.Switch C4W5.LongThreat
set_option maxHeartbeats 2000000
set_option linter.deprecated false

theorem ofReplies {H : Nat} {I : Board 5 → Nat → Prop}
    (clean : ∀ R b, I R b → ¬HasFour H R .white)
    (step : ∀ R b, I R b → ∀ c, Legal H R c → let W := play R c .white
      ¬HasFour H W .white ∧ (BoardFull H W ∨ ∃ e, Legal H W e ∧
        (HasFour H (play W e .black) .black ∨ (charge H W c e ≤ b ∧
          (I (play W e .black) (b-charge H W c e) ∨ CanWithCredit H (b-charge H W c e) (play W e .black))))))
    {R : Board 5} {b : Nat} (root : I R b) : CanWithCredit H b R := by
  intro n
  induction n generalizing R b with
  | zero => trivial
  | succ n ih =>
    refine ⟨clean R b root, Or.inr (Or.inr ?_)⟩
    intro c legal
    obtain ⟨nw,full|⟨e,le,win|⟨fee,more|leaf⟩⟩⟩ := step R b root c legal
    · exact ⟨nw,Or.inl full⟩
    · exact ⟨nw,Or.inr ⟨e,le,Or.inl win⟩⟩
    · exact ⟨nw,Or.inr ⟨e,le,Or.inr ⟨fee,ih more⟩⟩⟩
    · exact ⟨nw,Or.inr ⟨e,le,Or.inr ⟨fee,leaf n⟩⟩⟩

private theorem free_of_cap {H : Nat} {R : Board 5} {c e : Fin 5}
    (h : e=c ∨ (R c).length+1=H) : charge H (play R c .white) c e=0 := by
  rcases h with rfl|full
  · simp [charge]
  · simp [charge,play_len_self,full]

theorem ofFree {H : Nat} {I : Board 5 → Prop}
    (clean : ∀ R, I R → ¬HasFour H R .white)
    (step : ∀ R, I R → ∀ c, Legal H R c → let W := play R c .white
      ¬HasFour H W .white ∧ (BoardFull H W ∨ ∃ e, Legal H W e ∧
        (e=c ∨ (R c).length+1=H) ∧ (HasFour H (play W e .black) .black ∨ I (play W e .black))))
    {R : Board 5} (root : I R) (b : Nat) : CanWithCredit H b R := by
  apply ofReplies (I := fun A _ => I A) (fun A _ h => clean A h) _ root
  intro A b h c legal
  obtain ⟨nw,full|⟨e,le,free,win|next⟩⟩ := step A h c legal
  · exact ⟨nw,Or.inl full⟩
  · exact ⟨nw,Or.inr ⟨e,le,Or.inl win⟩⟩
  · exact ⟨nw,Or.inr ⟨e,le,Or.inr ⟨by rw [free_of_cap free]; omega, Or.inl next⟩⟩⟩

theorem claim {H : Nat} {R : Board 5} {q : Fin 5} (hy : ClaimHyp H R q)
    (tm : toMove R=.white) (nw : ¬HasFour H R .white) (nb : ¬HasFour H R .black)
    (b : Nat) : CanWithCredit H b R := by
  let h0 := (R q).length
  have root : CInv H q h0 R := ⟨tm,nw,nb,hy.valid,le_rfl,fun _ => rfl,
      fun r lo hi _ => (Nat.not_lt_of_ge (Nat.le_of_lt lo) hi).elim,hy.ntr,hy.dead⟩
  apply ofFree (I := CInv H q h0) (fun _ inv => inv.nw) _ root b
  intro S inv c legal
  have lc : (S c).length < H := legal
  refine ⟨cinv_white inv c legal,?_⟩
  by_cases full : BoardFull H (play S c .white)
  · exact Or.inl full
  right
  have respond (e : Fin 5) (le : Legal H (play S c .white) e)
      (why : e=c ∨ ((S c).length+1=H ∧ e≠q)) :
      Legal H (play S c .white) e ∧ (e=c ∨ (S c).length+1=H) ∧
        (HasFour H (play (play S c .white) e .black) .black ∨ CInv H q h0 (play (play S c .white) e .black)) := by
    refine ⟨le,why.imp id And.left,?_⟩
    by_cases won : HasFour H (play (play S c .white) e .black) .black
    · exact Or.inl won
    · exact Or.inr (cinv_step inv c legal e le why won)
  by_cases cap : (S c).length+1=H
  · have other : ∃ e, e≠q ∧ Legal H (play S c .white) e := by
      by_contra none
      have hv := play_valid (p := .white) inv.valid legal
      have rest (e : Fin 5) (ne : e≠q) : (play S c .white e).length=H := by
        have hl : ¬Legal H (play S c .white) e := fun h => none ⟨e,ne,h⟩
        have := hv e; unfold Legal at hl; omega
      have qfree : (play S c .white q).length≠H := by
        intro eq; exact full fun e => by by_cases h : e=q; exact h ▸ eq; exact rest e h
      have ne : q≠c := by rintro rfl; apply qfree; rwa [play_len_self]
      have ht := total_of_others_full rest
      rw [totalStones_play,play_ne _ _ _ _ ne] at ht
      rw [play_ne _ _ _ _ ne] at qfree
      have orig := hy.odd
      have init : (H-h0)%2=1 := orig
      have valid := inv.valid q
      have even := hy.even
      have par := inv.par (by omega)
      have turn := totalStones_odd_of_white inv.tm
      omega
    obtain ⟨e,ne,le⟩ := other
    exact ⟨e,respond e le (Or.inr ⟨cap,ne⟩)⟩
  · exact ⟨c,respond c (by unfold Legal; rw [play_len_self]; omega) (Or.inl rfl)⟩

theorem long {H rho : Nat} {R : Board 5} {t : Fin 5} {Q : Fin 5 → Prop}
    (hy : Hyp H R t rho Q) (tm : toMove R=.white)
    (nw : ¬HasFour H R .white) (nb : ¬HasFour H R .black) (b : Nat) : CanWithCredit H b R := by
  let h0 := fun q => (R q).length
  have target : h0 t < rho := hy.target_gt
  have od : (rho-h0 t)%2=1 := hy.target_odd
  have odd : h0 t%2=1 := by
    have := hy.valid t; have := hy.odd; have := hy.even; dsimp [h0]; omega
  have aux (q : Fin 5) (mem : Q q) : h0 q%2=0 := by
    have := hy.valid q; have := hy.qpar q mem; have := hy.even; dsimp [h0]; omega
  have root : Inv H t rho Q h0 R := ⟨tm,nw,nb,hy.valid,fun _ _ => le_rfl,fun _ _ => rfl,
      fun _ _ _ lo hi _ => (Nat.not_lt_of_ge (Nat.le_of_lt lo) hi).elim,
      target,hy.ntr,hy.threat,hy.dead⟩
  apply ofFree (I := Inv H t rho Q h0) (fun _ inv => inv.nw) _ root b
  intro S inv c legal
  refine ⟨no_white legal inv.nw inv.nb (inv.ntr c legal) inv.dead (guard_not_white inv c),Or.inr ?_⟩
  have lc : (S c).length < H := legal
  have respond (e : Fin 5) (le : Legal H (play S c .white) e)
      (why : e=c ∨ ((S c).length+1=H ∧ c≠t ∧ ¬Q c ∧ e≠t ∧ ¬Q e)) :
      Legal H (play S c .white) e ∧ (e=c ∨ (S c).length+1=H) ∧
        (HasFour H (play (play S c .white) e .black) .black ∨ Inv H t rho Q h0 (play (play S c .white) e .black)) := by
    refine ⟨le,why.imp id And.left,?_⟩
    by_cases won : HasFour H (play (play S c .white) e .black) .black
    · exact Or.inl won
    · exact Or.inr (LongThreat.step inv c legal e le why target od hy.target_lt won)
  by_cases cap : (S c).length+1=H
  · obtain ⟨ct,cQ,e,et,eQ,le⟩ := fallback inv hy.even odd aux hy.target_lt c cap
    exact ⟨e,respond e le (Or.inr ⟨cap,ct,cQ,et,eQ⟩)⟩
  · exact ⟨c,respond c (by unfold Legal; rw [play_len_self]; omega) (Or.inl rfl)⟩

#print axioms ofReplies
#print axioms claim
#print axioms long
end Grand.Credit
