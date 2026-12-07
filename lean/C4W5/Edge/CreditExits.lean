import C4W5.Edge.ChargedZone

namespace Grand.Credit
open Connect4.NarrowBoards C4W5 C4W5.LongThreat Grand.Switch Grand.LongZone
set_option maxHeartbeats 2000000
set_option linter.deprecated false

private theorem clear_real {H : Nat} {R : Board 5} {t : Fin 5}
    (even : H%2=0) (hv : Valid H R) (tm : toMove R=.white) (hy : Clear H R t) :
    ∃ q, ClaimHyp H R q := by
  have odd : ∃ q, (H-(R q).length)%2=1 := by
    by_contra! none
    have allEven (q : Fin 5) : (R q).length%2=0 := by have := none q; have := hv q; omega
    have o := totalStones_odd_of_white tm
    simp only [totalStones,Fin.sum_univ_five] at o
    have := allEven 0; have := allEven 1; have := allEven 2; have := allEven 3; have := allEven 4; omega
  obtain ⟨q,par⟩ := odd
  obtain ⟨full,nt,dead⟩ := hy
  refine ⟨q,even,hv,par,nt,?_⟩
  intro c r src dy hd i
  obtain ⟨j,hb|hg|outside⟩ := dead c r src dy hd i
  · exact ⟨j,Or.inl hb⟩
  · refine ⟨j,Or.inr (Or.inr ?_)⟩
    intro inside
    rcases hg with ⟨z,hz,guard⟩|⟨_,above⟩
    · rcases hz with rfl|hf
      · obtain ⟨_,y,_⟩ := guard; dsimp only at y; rw [full] at y; omega
      · exact hf
    · omega
  · exact ⟨j,Or.inr (Or.inr outside)⟩

theorem leaf {H : Nat} {R : Board 5} (even : H%2=0) (hv : Valid H R)
    (tm : toMove R=.white) (nw : ¬HasFour H R .white) (nb : ¬HasFour H R .black)
    (hy : Exit H R) (b : Nat) : CanWithCredit H b R := by
  rcases hy with ⟨q,h⟩|⟨t,h⟩|⟨t,rho,Q,h,_⟩
  · exact claim h tm nw nb b
  · obtain ⟨q,cl⟩ := clear_real even hv tm h; exact claim cl tm nw nb b
  · exact long h tm nw nb b

private theorem claim_lift {K H : Nat} {R : Board 5} {q : Fin 5} (even : H%2=0)
    (le : K≤H) (hv : Valid H R) (he : DiscE K R) (ht : ∀ c, TCol K H R c)
    (hy : ClaimHyp K (trunc K R) q) : ClaimHyp H R q := by
  have ke := hy.even
  have odd := hy.odd
  rw [trunc_length] at odd
  have short : (R q).length<K := by by_contra far; rw [Nat.min_eq_left (by omega)] at odd; omega
  have eq : (trunc K R q).length=(R q).length := by rw [trunc_length]; omega
  rw [Nat.min_eq_right (by omega)] at odd
  refine ⟨even,hv,by omega,?_,?_⟩
  · intro c legal top
    have exc : Exceptional R c ((R c).length-1) := by
      obtain ⟨len,h1,h2,_⟩ := top
      refine ⟨h1,Or.inr ?_⟩
      have e : (R c).length-1-1=(R c).length-2 := by omega
      rwa [e]
    have low := he c _ exc
    have len := top.1
    have same : trunc K R c=R c := by exact List.take_of_length_le (by omega)
    apply hy.ntr c (by rw [same]; omega)
    unfold TopThree; rwa [same]
  · have dead := dead_of_trunc (q := q) (h0 := (trunc K R q).length) le he ht (fun c r _ src => hy.dead c r src)
    rwa [eq] at dead

theorem zoneSafe {K H : Nat} (ke : K%2=0) (even : H%2=0) (le : K+2≤H)
    {I : Nat → Board 5 → (Fin 5 → Lab) → Prop}
    (cert : ∀ b L l, I b L l → ∀ c, PaidCol K b (fun n A k => I n A k ∨ Exit K A) L l c)
    {R : Board 5} {budget : Nat} (start : ZInv K H (I budget) R) : CanWithCredit H budget R := by
  apply ofReplies (I := fun A n => ZInv K H (I n) A) (fun _ _ h => h.nw) _ start
  intro S b inv c legal
  obtain ⟨nw,full|⟨e,le',win|⟨fee,next⟩⟩⟩ := zoneStep ke even le
    (J := fun n A k => I n A k ∨ Exit K A) (fun _ _ h => Or.inl h) (cert b) inv c legal
  · exact ⟨nw,Or.inl full⟩
  · exact ⟨nw,Or.inr ⟨e,le',Or.inl win⟩⟩
  · refine ⟨nw,Or.inr ⟨e,le',Or.inr ⟨fee,?_⟩⟩⟩
    rcases next.abs with (internal|retired)|tail
    · exact Or.inl ⟨next.tm,next.nw,next.nb,next.dE,next.dT,next.valid,Or.inl internal⟩
    · right
      rcases retired with ⟨q,cl⟩|⟨t,clear⟩|⟨t,rho,Q,threat,short⟩
      · exact claim (claim_lift even (by omega) next.valid next.dE next.dT cl) next.tm next.nw next.nb _
      · obtain ⟨q,hy⟩ := clear_lift even (by omega) next.valid next.dE next.dT next.tm clear
        exact claim hy next.tm next.nw next.nb _
      · exact long (long_lift even (by omega) next.valid next.dE next.dT threat short) next.tm next.nw next.nb _
    · exact Or.inl ⟨next.tm,next.nw,next.nb,next.dE,next.dT,next.valid,Or.inr tail⟩

#print axioms leaf
#print axioms zoneSafe
end Grand.Credit
