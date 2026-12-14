import C4W5.Compact.LongWallZero.CappedWords

/-! The only uncovered diagonal through a bottom exception is (2,1)--(5,4).
    One of two extra stones seals it. Coordinates in the statements start at 0. -/
namespace Phase5
open Connect4 (Player)
open Connect4.NarrowBoards C4W5
set_option maxHeartbeats 750000
variable {a b u v d e H : Nat}

namespace Cap
variable {k : Bool}

def Guard (k : Bool) (x y : Int) : Prop :=
  (x=0 ∧ y=3) ∨ (x=1 ∧ y=1) ∨ (x=2 ∧ (y=0 ∨ y=2)) ∨
  (k=true ∧ x=3 ∧ y=2) ∨ (k=false ∧ x=4 ∧ y=3)

instance (k : Bool) (x y : Int) : Decidable (Guard k x y) := by
  unfold Guard; infer_instance

lemma bottom : ∀ (k : Bool) (c : Fin 5), c≠2 →
    ∀ s ∈ ([0,1,-1] : List Int), ∀ i : Fin 4, ∃ j : Fin 4,
      let x := (c.val:Int) - i.val + j.val
      let y := -((i.val:Int)*s) + j.val*s
      x < 0 ∨ 5 ≤ x ∨ y < 0 ∨ Guard k x y := by
  decide

lemma hitQ (ha : 2≤a) (hb : 3≤b) (hv : 1≤v) (hi : 4≤H)
    (g : (k=true ∧ d=1) ∨ (k=false ∧ 2≤e))
    {x y : Int} (s : Guard k x y) :
    cellAtInt H (Q a b u v d e k) x y = some .black := by
  rcases s with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl|rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩
  · norm_num [cellAtInt,Q,pair_b]; omega
  · norm_num [cellAtInt,Q,t2b]; omega
  · norm_num [cellAtInt,Q]
    refine ⟨by omega,?_⟩
    change stone (third v k) 0 = some .black
    rw [t3b]; omega
  · norm_num [cellAtInt,Q]
    refine ⟨by omega,?_⟩
    change stone (third v k) 2 = some .black
    rw [t3b]; omega
  · simp at g
    norm_num [cellAtInt,Q]
    refine ⟨by omega,?_⟩
    change stone (fourth d true) 2 = some .black
    rw [t4b]; exact .inr ⟨rfl,by omega⟩
  · simp at g
    norm_num [cellAtInt,Q]
    refine ⟨by omega,?_⟩
    change stone (wb e) 3 = some .black
    rw [pair_b]; omega

lemma closed (ha : 2≤a) (hb : 3≤b) (hv : 1≤v) (height : H=2*b+2+2*u)
    (cap : k=true → 2+2*v=H)
    (f : Valid H (Q a b u v d e k))
    (g : (k=true ∧ d=1) ∨ (k=false ∧ 2≤e)) : Safe H (Q a b u v d e k) := by
  have bd := fitsQ.mp f
  let q : Fin 5 := if k then 3 else 2
  refine claim_safe (by omega) q (turnQ ..) (quietQ _ _ _ _ _ _ _ _ .white) (quietQ _ _ _ _ _ _ _ _ .black) f ?_ ?_ ?_
  · cases k <;> simp [Q,q] at * <;> omega
  · rintro i _ ⟨h,s,t,z⟩
    apply triple (a:=a) (b:=b) (u:=u) (v:=v) (d:=d) (e:=e) (k:=k) i
      ((Q a b u v d e k i).length-3) .white
    refine ⟨z,?_,?_⟩
    · rwa [show (Q a b u v d e k i).length-3+1 = (Q a b u v d e k i).length-2 by omega]
    · rwa [show (Q a b u v d e k i).length-3+2 = (Q a b u v d e k i).length-1 by omega]
  · intro c r z s hs j
    have low : c≠2 ∧ r=0 := by
      rcases fin5_cases c with rfl|rfl|rfl|rfl|rfl <;> cases k <;>
        simp [Exceptional,PotExc,Q,pair_w,t2w,t3w,t4w] at z cap ⊢ <;> omega
    obtain ⟨ne,rfl⟩ := low
    obtain ⟨l,hl⟩ := bottom k c ne s hs j
    refine ⟨l,?_⟩
    simp only [mul_one,Nat.cast_zero,zero_sub]
    dsimp only at hl
    rcases hl with x|x|y|s
    · right; right; omega
    · right; right; omega
    · right; right; omega
    exact .inl (hitQ ha hb hv (by omega) g s)

end Cap
end Phase5
