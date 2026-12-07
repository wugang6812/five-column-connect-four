import C4W5.Edge.LongZone

namespace Grand.Exits
open Connect4 (Player opponent)
open Connect4.NarrowBoards C4W5 C4W5.PackedBank C4W5.LongThreat
open C4W5Gen (stepOKRG RealLeafSound cert_safeP_real)
open Grand.Kernel Grand.LongZone
set_option maxRecDepth 100000
set_option maxHeartbeats 2000000
set_option linter.deprecated false

def clearB (k : Nat) (p : Pos) (t : Fin 5) : Bool :=
  decide (k≤64 ∧ p.wfB k=true ∧ p.ht t.val=k ∧ ∀ c : Fin 5, ntrB k p c.val=true) &&
  scan k p t.val k 0

theorem clearB_sound {k : Nat} {p : Pos} {t : Fin 5} (h : clearB k p t=true) :
    Clear k p.toBoard t := by
  simp only [clearB,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨hh,hw,full,nt⟩,lines⟩ := h
  refine ⟨by simpa only [Pos.height] using full,?_,?_⟩
  · intro c legal; apply ntrB_sound' (nt c); simpa only [Legal,Pos.height] using legal
  · intro c r src
    have he : (excB p c.val r || potB k p c.val r)=true := by
      rw [Bool.or_eq_true]
      rcases src with exc|pot
      · exact Or.inl (excB_complete exc)
      · exact Or.inr (potB_complete pot)
    have hd := deadCheck_sound (scan_sound (Pos.wfB_sound hw) hh lines he)
    have zeroSet : selected 0 = (fun _ => False) := by funext q; simp [selected]
    rw [zeroSet] at hd; exact hd

def f5 (n : Nat) : Fin 5 := ⟨n%5,Nat.mod_lt _ (by decide)⟩
def f3 (n : Nat) : Fin 3 := ⟨n%3,Nat.mod_lt _ (by decide)⟩
def f4 (n : Nat) : Fin 4 := ⟨n%4,Nat.mod_lt _ (by decide)⟩

def longB (k : Nat) (p : Pos) (n : Nat) : Bool :=
  let mask := n/80%32
  checkBits k p (f5 n) (n/5%16) mask (f3 (n/2560)) (f4 (n/7680)) &&
    decide (∀ q : Fin 5, selected mask q → p.ht q.val<k)

theorem longB_sound {k : Nat} {p : Pos} {n : Nat} (h : longB k p n=true) : Exit k p.toBoard := by
  simp only [longB,Bool.and_eq_true,decide_eq_true_eq] at h
  exact Or.inr (Or.inr ⟨_,_,_,checkBits_sound h.1,by simpa only [Pos.height] using h.2⟩)

def test (k : Nat) (p : Pos) (n : Nat) : Bool :=
  if n<5 then clearB k p (f5 n) else longB k p (n-5)

theorem test_sound {k : Nat} {p : Pos} {n : Nat} (h : test k p n=true) : Exit k p.toBoard := by
  unfold test at h; split at h
  · exact Or.inr (Or.inl ⟨_,clearB_sound h⟩)
  · exact longB_sound h

-- The hint supplies only geometric parameters. A hit is rechecked on p itself.
def exitB (k : Nat) (hints : Bank) (p : Pos) : Bool :=
  ClaimBits.fast k p || match find (2^(5*(k+1)+15)) 32768 (key k (k+1) p zero) hints with
    | none => false
    | some w => test k p (w%32768)

theorem exitB_sound {k : Nat} {t : Bank} {p : Pos} (h : exitB k t p=true) : Exit k p.toBoard := by
  simp only [exitB,Bool.or_eq_true] at h
  rcases h with claim|h
  · exact Or.inl (claimB_sound (ClaimBits.fast_sound claim))
  · split at h
    · cases h
    · exact test_sound h

def rdest (k : Nat) (t u : Bank) (p : Pos) : Bool :=
  zmem (fmt k (k+1)) t p zero || (p.wfB k && exitB k u p)
def rrow (k : Nat) (t u : Bank) (w : Nat) : Bool :=
  force w fun w => forceP (unpackPos k (k+1) w) fun p =>
    stepOKRG k .black (rdest k t u) (fun _ c => replyOf (w%3125) c) p
def rchecked (k : Nat) (c : Fin 5) (t u : Bank) : Bool :=
  all (fmt k (k+1)).radix (rrow k t u) t && zmem (fmt k (k+1)) t (root c) zero

private theorem hit {k : Nat} {t : Bank} {p : Pos}
    (h : zmem (fmt k (k+1)) t p zero=true) :
    ∃ w, Contains (fmt k (k+1)).radix t w ∧ unpackPos k (k+1) w=p := by
  unfold zmem at h; rw [force_eq] at h
  split at h
  · cases h
  next w hw =>
    simp only [Bool.and_eq_true] at h
    exact ⟨w,find_sound hw,Pos.eq_of_beq h.1⟩

theorem real {k : Nat} {c : Fin 5} {t u : Bank} (pos : 0<k) (even : k%2=0)
    (ok : rchecked k c t u=true) : Safe k (play (emptyBoard 5) c .black) := by
  simp only [rchecked,Bool.and_eq_true] at ok
  obtain ⟨hall,member⟩ := ok
  have run : Pos.run k Pos.empty .black [c] = some (root c) := by
    have lc : Nat.blt 0 k=true := by simpa only [Nat.blt_eq] using pos
    fin_cases c <;> change (if Nat.blt 0 k=true then some _ else none)=_ <;> rw [if_pos lc] <;> rfl
  obtain ⟨eq,nw,nb,_⟩ := root_of_run' run
  change Safe k (playList (emptyBoard 5) .black [c])
  rw [← eq]
  let I := fun p => ∃ w, Contains (fmt k (k+1)).radix t w ∧ unpackPos k (k+1) w=p
  have leaf : RealLeafSound k .black (fun A => Valid k A ∧ Exit k A) := by
    intro A tm nw nb h
    exact real_safe even h.1 tm nw nb h.2
  intro depth
  refine cert_safeP_real leaf I ?_ depth _ (hit member) nw nb
  rintro p ⟨w,hw,rfl⟩
  refine ⟨fun _ c => replyOf (w%3125) c,rdest k t u,?_,?_⟩
  · intro q h; simp only [rdest,Bool.or_eq_true,Bool.and_eq_true] at h
    rcases h with h|⟨wf,ec⟩
    · exact Or.inl (hit h)
    · exact Or.inr ⟨fun j => (Pos.height q j) ▸ (Pos.wfB_sound wf j.val).2,exitB_sound ec⟩
  · have hr := all_sound hall hw
    simpa only [rrow,force_eq,forceP_eq] using hr

def zdest (t u : Bank) (p : Pos) (l : Lab5) : Bool :=
  zmem (fmt 10 12) t p l || exitB 10 u p
def zrow (t u : Bank) (w : Nat) : Bool :=
  force w fun w => forceP (unpackPos 10 12 w) fun p =>
    stepOKZ 10 (zdest t u) p (unpackLab 10 12 w) (w%3125)
def zchecked (t u : Bank) : Bool :=
  all (fmt 10 12).radix (zrow t u) t && zmem (fmt 10 12) t (root 0) zero

theorem edge {t u : Bank} {m : Nat} (hm : 6≤m) (ok : zchecked t u=true) :
    Safe (2*m) (play (emptyBoard 5) 0 .black) := by
  simp only [zchecked,Bool.and_eq_true] at ok
  obtain ⟨hall,member⟩ := ok
  let F := fmt 10 12
  have cert : ZoneCert2 10 (zrel F t) (fun A l => zrel F t A l ∨ Exit 10 A) := by
    rintro A l ⟨w,hw,rfl,rfl⟩ c
    have hr := all_sound hall hw
    simp only [zrow,force_eq,forceP_eq] at hr
    apply stepOKZ_sound (I := fun A l => zrel F t A l ∨ Exit 10 A) _ hr c
    intro p l h; simp only [zdest,Bool.or_eq_true] at h
    exact h.elim (fun h => Or.inl (zmem_sound h)) (fun h => Or.inr (exitB_sound h))
  have run : Pos.run 10 Pos.empty .black [(0 : Fin 5)]=some (root 0) := by decide +kernel
  obtain ⟨eq,nw,nb,wf⟩ := root_of_run' run
  change Safe (2*m) (playList (emptyBoard 5) .black [0])
  rw [← eq]
  have wh := Pos.WF_mono wf (show 10≤2*m by omega)
  have ⟨he,ht⟩ := Pos.discB_sound (H := 2*m) wf (show (root 0).discB 10=true by decide +kernel)
  have tr : trunc 10 (root 0).toBoard=(root 0).toBoard := by
    funext c; simp only [trunc]; exact List.take_of_length_le (by rw [Pos.height]; exact (wf c.val).2)
  have down : ∀ p, HasFour (2*m) (root 0).toBoard p → HasFour 10 (root 0).toBoard p := by
    intro p h; rw [← hasFourF_iff wh] at h; exact (hasFourF_iff wf p).mp h
  apply Grand.LongZone.safe (by decide) (by omega) (by omega) cert
  refine ⟨?_,fun h => nw (down _ h),fun h => nb (down _ h),he,ht,?_,Or.inl ?_⟩
  · have odd : (root 0).total%2=1 := by decide +kernel
    unfold toMove; rw [Pos.totalStones_eq,if_neg (by omega)]
  · intro c; rw [Pos.height]; exact (wh c.val).2
  · have labs0 : labs (2*m) 10 (root 0).toBoard=zero.fn := by
      funext c; simp only [labs,labOf,Lab5.fn]
      rw [if_pos (by rw [Pos.height]; exact (wf c.val).2)]
      fin_cases c <;> rfl
    rw [tr,labs0]; exact zmem_sound member

#print axioms real
#print axioms edge
end Grand.Exits
