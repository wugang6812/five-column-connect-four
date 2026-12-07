import C4W5.Edge.UnifiedKernel
import LongThreat
import LongThreatBits

namespace Grand.LongZone
open Connect4 (Player opponent)
open Connect4.NarrowBoards C4W5 C4W5.LongThreat
set_option maxHeartbeats 2000000
set_option linter.deprecated false

def TopOK (H : Nat) (R : Board 5) := ∀ c, Legal H R c → ¬ TopThree R c
def Source (H : Nat) (R : Board 5) (c : Fin 5) (r : Nat) :=
  Exceptional R c r ∨ PotExc H R c r

-- With a full dummy column and rho = K both guard alternatives lie above
-- the slice. This expresses a completely blocked board through the same scan.
def Clear (K : Nat) (A : Board 5) (t : Fin 5) : Prop :=
  (A t).length = K ∧ TopOK K A ∧
  ∀ c r, Source K A c r → Dead K A t K (fun _ => False) (fun q => (A q).length) c r

def Exit (K : Nat) (A : Board 5) : Prop :=
  (∃ q, ClaimHyp K A q) ∨ (∃ t, Clear K A t) ∨
  ∃ t rho Q, Hyp K A t rho Q ∧ ∀ q, Q q → (A q).length < K

private theorem low_source {K H : Nat} {R : Board 5} (he : DiscE K R)
    (ht : ∀ c, TCol K H R c) {c : Fin 5} {r : Nat} (h : Source H R c r) :
    r+4 ≤ K ∧ Source K (trunc K R) c r := by
  have hr : r+4 ≤ K := by
    rcases h with e | ⟨rfl,hl,hw⟩
    · exact he c r e
    · exact ht c hl hw
  refine ⟨hr,?_⟩
  rcases h with ⟨h1,h2⟩ | ⟨rfl,hl,hw⟩
  · left
    refine ⟨by simp only [trunc]; rw [stone_take _ _ _ (by omega)]; exact h1,?_⟩
    rcases h2 with h | h
    · exact Or.inl h
    · right; simp only [trunc]; rw [stone_take _ _ _ (by omega)]; exact h
  · right
    have eq : trunc K R c = R c := List.take_of_length_le (by omega)
    simpa only [PotExc,eq] using
      (show (R c).length = (R c).length ∧ (R c).length < K ∧ _ from ⟨rfl,by omega,hw⟩)

private theorem top_lift {K H : Nat} {R : Board 5} (he : DiscE K R)
    (h : TopOK K (trunc K R)) : TopOK H R := by
  intro c _ ht
  have original := ht
  obtain ⟨h3,h1,h2,_⟩ := ht
  have hexc : Exceptional R c ((R c).length-1) := by
    refine ⟨h1,Or.inr ?_⟩
    rwa [show (R c).length-1-1=(R c).length-2 by omega]
  have low := he c _ hexc
  have eq : trunc K R c = R c := List.take_of_length_le (by omega)
  apply h c (show (trunc K R c).length<K by rw [eq]; omega)
  simpa only [TopThree,eq] using original

private theorem in_slice {K H r : Nat} (hr : r+4 ≤ K) {dy : Int}
    (hd : dy ∈ ([0,1,-1] : List Int)) (i j : Fin 4) (x : Int)
    (hy : ¬(0≤x ∧ x<5 ∧ 0≤(r:Int)-(i:Int)*dy+(j:Int)*dy ∧
                      (r:Int)-(i:Int)*dy+(j:Int)*dy<(K:Int))) :
    ¬(0≤x ∧ x<5 ∧ 0≤(r:Int)-(i:Int)*dy+(j:Int)*dy ∧
                      (r:Int)-(i:Int)*dy+(j:Int)*dy<(H:Int)) := by
  intro h; apply hy
  have hi := i.isLt
  have hj := j.isLt
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hd
  rcases hd with rfl|rfl|rfl <;> simp only [mul_zero,mul_one,mul_neg] at h ⊢ <;> omega

private theorem claim_column {H : Nat} {R : Board 5} (even : H%2=0)
    (hv : Valid H R) (tm : toMove R=.white) : ∃ q, (H-(R q).length)%2=1 := by
  by_contra! none
  have allEven (q : Fin 5) : (R q).length%2=0 := by
    have := none q; have := hv q; omega
  have odd := totalStones_odd_of_white tm
  simp only [totalStones,Fin.sum_univ_five] at odd
  have := allEven 0; have := allEven 1; have := allEven 2; have := allEven 3; have := allEven 4
  omega

theorem clear_lift {K H : Nat} {R : Board 5} (even : H%2=0) (le : K≤H)
    (hv : Valid H R) (he : DiscE K R) (ht : ∀ c, TCol K H R c)
    (tm : toMove R=.white) {t : Fin 5} (h : Clear K (trunc K R) t) :
    ∃ q, ClaimHyp H R q := by
  obtain ⟨q,odd⟩ := claim_column even hv tm
  obtain ⟨full,nt,dead⟩ := h
  refine ⟨q,even,hv,odd,top_lift he nt,?_⟩
  intro c r src dy hd i
  obtain ⟨hr,hs⟩ := low_source he ht src
  obtain ⟨j,hb|hg|ho⟩ := dead c r hs dy hd i
  · refine ⟨j,Or.inl ?_⟩
    rw [← cell_trunc le R _ _ (cell_trunc_some hb)]; exact hb
  · refine ⟨j,Or.inr (Or.inr (in_slice hr hd i j _ ?_))⟩
    intro inside
    rcases hg with ⟨z,hz,hzguard⟩ | ⟨_,hhigh⟩
    · rcases hz with rfl | hf
      · obtain ⟨_,hy,_⟩ := hzguard; dsimp only at hy; rw [full] at hy; omega
      · exact hf
    · omega
  · exact ⟨j,Or.inr (Or.inr (in_slice hr hd i j _ ho))⟩

theorem long_lift {K H : Nat} {R : Board 5} (even : H%2=0) (le : K≤H)
    (hv : Valid H R) (he : DiscE K R) (ht : ∀ c, TCol K H R c)
    {t : Fin 5} {rho : Nat} {Q : Fin 5 → Prop} (h : Hyp K (trunc K R) t rho Q)
    (short : ∀ q, Q q → (trunc K R q).length<K) : Hyp H R t rho Q := by
  have eq (q : Fin 5) (hh : (trunc K R q).length<K) : (trunc K R q).length=(R q).length := by
    rw [trunc_length] at hh ⊢; omega
  have tr := h.target_gt; have rk := h.target_lt
  have et := eq t (by omega)
  have od := h.odd; have ke := h.even; have pr := h.target_odd
  refine ⟨even,hv,h.not_mem,by omega,?_,by omega,by omega,by omega,top_lift he h.ntr,?_,?_⟩
  · intro q hq
    have := h.qpar q hq
    have := eq q (short q hq)
    have := short q hq
    omega
  · obtain ⟨x,y,d,i,hd,hx,hy,black⟩ := h.threat
    refine ⟨x,y,d,i,hd,hx,hy,?_⟩
    intro j hj
    have hh := black j hj
    rw [← cell_trunc le R _ _ (cell_trunc_some hh)]; exact hh
  · intro c r src dy hd i
    obtain ⟨hr,hs⟩ := low_source he ht src
    obtain ⟨j,hb|hg|ho⟩ := h.dead c r hs dy hd i
    · refine ⟨j,Or.inl ?_⟩
      rw [← cell_trunc le R _ _ (cell_trunc_some hb)]; exact hb
    · refine ⟨j,Or.inr (Or.inl ?_)⟩
      rcases hg with ⟨q,hq,cl⟩ | hhigh
      · refine Or.inl ⟨q,hq,?_⟩
        have e : (trunc K R q).length=(R q).length :=
          hq.elim (fun same => same ▸ et) (fun mem => eq q (short q mem))
        simpa only [e] using cl
      · exact Or.inr hhigh
    · exact ⟨j,Or.inr (Or.inr (in_slice hr hd i j _ ho))⟩

theorem real_safe {H : Nat} {R : Board 5} (even : H%2=0) (hv : Valid H R)
    (tm : toMove R=.white) (nw : ¬HasFour H R .white) (nb : ¬HasFour H R .black)
    (e : Exit H R) : Safe H R := by
  rcases e with ⟨q,claim⟩|⟨t,full,nt,dead⟩|⟨t,rho,Q,hy,_⟩
  · exact claimHyp_safe claim tm nw nb
  · obtain ⟨q,odd⟩ := claim_column even hv tm
    apply claim_safe even q tm nw nb hv odd nt
    intro c r src dy hd i
    obtain ⟨j,hb|hg|ho⟩ := dead c r src dy hd i
    · exact ⟨j,Or.inl hb⟩
    · refine ⟨j,Or.inr (Or.inr ?_)⟩
      intro inside
      rcases hg with ⟨z,hz,hguard⟩|⟨_,above⟩
      · rcases hz with rfl|hf
        · obtain ⟨_,hy,_⟩ := hguard; dsimp only at hy; rw [full] at hy; omega
        · exact hf
      · omega
    · exact ⟨j,Or.inr (Or.inr ho)⟩
  · exact hyp_safe hy tm nw nb

theorem safe {K H : Nat} (hk : K%2=0) (hh : H%2=0) (le : K+2≤H)
    {I : Board 5 → (Fin 5 → Lab) → Prop}
    (cert : ZoneCert2 K I (fun A l => I A l ∨ Exit K A)) {R : Board 5}
    (inv : ZInv K H I R) : Safe H R := by
  refine safe_of_inv2L (ZInv K H I) (fun _ h => ⟨h.tm,h.nw⟩) ?_ R inv
  intro R h c hc
  obtain ⟨nw,hfull|⟨e,legal,win|next⟩⟩ := zone_step2 hk hh le (fun _ _ x => Or.inl x) cert h c hc
  · exact ⟨nw,Or.inl hfull⟩
  · exact ⟨nw,Or.inr ⟨e,legal,Or.inl win⟩⟩
  · refine ⟨nw,Or.inr ⟨e,legal,Or.inr ?_⟩⟩
    rcases next.abs with (m|exit)|tail
    · exact Or.inl ⟨next.tm,next.nw,next.nb,next.dE,next.dT,next.valid,Or.inl m⟩
    · right
      rcases exit with ⟨q,claim⟩|⟨t,clear⟩|⟨t,rho,Q,threat,short⟩
      · exact zone_leaf_safe hh (by omega) next.tm next.nw next.nb next.valid next.dE next.dT claim
      · obtain ⟨q,hy⟩ := clear_lift hh (by omega) next.valid next.dE next.dT next.tm clear
        exact claimHyp_safe hy next.tm next.nw next.nb
      · exact hyp_safe (long_lift hh (by omega) next.valid next.dE next.dT threat short) next.tm next.nw next.nb
    · exact Or.inl ⟨next.tm,next.nw,next.nb,next.dE,next.dT,next.valid,Or.inr tail⟩

#print axioms clear_lift
#print axioms long_lift
#print axioms real_safe
#print axioms safe
end Grand.LongZone
