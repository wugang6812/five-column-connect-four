import C4W5.CompactZone.ClaimBank
import C4W5.Odd.RealGen

/- Fixed-zone and finite real-board certificates in the same column encoding.
   Only generic soundness infrastructure is imported. -/
namespace Grand.Kernel
open Connect4 (Player opponent)
open Connect4.NarrowBoards C4W5 C4W5.PackedBank C4W5.CompactZone.ClaimBank
open C4W5Gen (stepOKRG RealLeafSound cert_safeP_real)
set_option linter.deprecated false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

def zero : Lab5 := ⟨0,0,0,0,0⟩

def digit (k : Nat) (p : Pos) (l : Lab5) (c : Nat) : Nat :=
  let h := p.ht c
  (if l.get c = 0 then 2^h else (1 + l.get c)*2^k) + (2^h - 1 - p.bm c)

def key (k width : Nat) (p : Pos) (l : Lab5) : Nat :=
  let d := digit k p l
  let base := 2^width
  ((((d 4 * base + d 3) * base + d 2) * base + d 1) * base + d 0)

def withDigit {α : Sort _} (k x : Nat) (f : Nat → Nat → α) : α :=
  force (min k x.log2) fun h =>
    f (2^h - 1 - (x % 2^h)) h

def unpackPos (k width w : Nat) : Pos :=
  let base := 2^width
  force (w / 3125) fun k0 =>
  force (k0 / base) fun k1 => force (k1 / base) fun k2 =>
  force (k2 / base) fun k3 => force (k3 / base) fun k4 =>
  withDigit k (k0 % base) fun b0 h0 => withDigit k (k1 % base) fun b1 h1 =>
  withDigit k (k2 % base) fun b2 h2 => withDigit k (k3 % base) fun b3 h3 =>
  withDigit k (k4 % base) fun b4 h4 => ⟨b0,b1,b2,b3,b4,h0,h1,h2,h3,h4⟩

def unpackLab (k width w : Nat) : Lab5 :=
  let f := fun (i : Nat) => ((w / 3125 / 2^(width*i)) % 2^width) / 2^k - 1
  ⟨f 0,f 1,f 2,f 3,f 4⟩

def fmt (k width : Nat) : ZFormat :=
  ⟨2^(5*width+12),3125,key k width,unpackPos k width,unpackLab k width⟩

def realDest (h : Nat) (t : Bank) (p : Pos) : Bool :=
  zmem (fmt h (h+1)) t p zero || ClaimBits.fast h p

def realRow (h : Nat) (t : Bank) (w : Nat) : Bool :=
  force w fun w => forceP (unpackPos h (h+1) w) fun p =>
    stepOKRG h .black (realDest h t) (fun _ c => replyOf (w % 3125) c) p

def root (c : Fin 5) : Pos := Pos.empty.push c.val .black

def realChecked (h : Nat) (t : Bank) : Bool :=
  all (fmt h (h+1)).radix (realRow h t) t && zmem (fmt h (h+1)) t (root 2) zero

def zoneChecked (t : Bank) : Bool :=
  let F := fmt 10 12
  all F.radix (zcheckRowL 10 F t) t && zmem F t (root 0) zero

theorem first {h : Nat} (hp : 0 < h) (c : Fin 5)
    (hs : Safe h (playList (emptyBoard 5) .black [c])) :
    CanAvoidLoss h .black (emptyBoard 5) := by
  apply safe_black_step (e := c)
  · simp [toMove,totalStones,emptyBoard]
  · simpa [Legal,emptyBoard] using hp
  · exact hs

private theorem realHit {h : Nat} {t : Bank} {p : Pos}
    (hm : zmem (fmt h (h+1)) t p zero = true) :
    ∃ w, Contains (fmt h (h+1)).radix t w ∧ unpackPos h (h+1) w = p := by
  unfold zmem at hm
  rw [force_eq] at hm
  split at hm
  · cases hm
  next w hit =>
    simp only [Bool.and_eq_true] at hm
    exact ⟨w, find_sound hit, Pos.eq_of_beq hm.1⟩

theorem real_sound {h : Nat} {t : Bank} (hp : 0 < h) (ok : realChecked h t = true) :
    CanAvoidLoss h .black (emptyBoard 5) := by
  simp only [realChecked,Bool.and_eq_true] at ok
  obtain ⟨hall,hm⟩ := ok
  have run : Pos.run h Pos.empty .black [(2 : Fin 5)] = some (root 2) := by
    change (if Nat.blt 0 h = true then some (root 2) else none) = _
    rw [if_pos (by simpa only [Nat.blt_eq] using hp)]
  obtain ⟨eq,nw,nb,_⟩ := root_of_run' run
  apply first hp 2
  rw [← eq]
  let I := fun p => ∃ w, Contains (fmt h (h+1)).radix t w ∧ unpackPos h (h+1) w = p
  have leaf : RealLeafSound h .black (fun b => ∃ q, ClaimHyp h b q) := by
    intro b ht hw hb ⟨q,hq⟩
    exact claimHyp_safe hq ht hw hb
  intro depth
  refine cert_safeP_real leaf I ?_ depth _ (realHit hm) nw nb
  rintro p ⟨w,hw,rfl⟩
  refine ⟨fun _ c => replyOf (w % 3125) c, realDest h t, ?_, ?_⟩
  · intro x hx
    simp only [realDest,Bool.or_eq_true] at hx
    rcases hx with hit | claim
    · exact Or.inl (realHit hit)
    · exact Or.inr (claimB_sound (ClaimBits.fast_sound claim))
  · have hr := all_sound hall hw
    simpa only [realRow,force_eq,forceP_eq] using hr

theorem edge_sound {t : Bank} {m : Nat} (hm : 6 ≤ m) (ok : zoneChecked t = true) :
    Safe (2*m) (play (emptyBoard 5) 0 .black) := by
  simp only [zoneChecked,Bool.and_eq_true] at ok
  obtain ⟨hall,hr⟩ := ok
  exact zone_safe_of_claim_bank (K := 10) (by decide) (by omega) (by omega)
    (fmt 10 12) t [0] (root 0) (by decide +kernel) hall
    (by decide +kernel) (by decide +kernel) hr

theorem unified {chunks : Nat → Bank} {zone : Bank}
    (small : ∀ m : Nat, 1 ≤ m → m ≤ 5 → realChecked (2*m) (chunks m) = true)
    (large : zoneChecked zone = true) (m : Nat) (hm : 1 ≤ m) :
    CanAvoidLoss (2*m) .black (emptyBoard 5) := by
  by_cases h : m ≤ 5
  · exact real_sound (by omega) (small m hm h)
  · exact first (by omega) 0 (edge_sound (by omega) large)

#print axioms real_sound
#print axioms edge_sound
#print axioms unified
end Grand.Kernel
