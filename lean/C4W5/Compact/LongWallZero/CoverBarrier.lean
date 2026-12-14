import C4W5.Compact.LongWallZero.CoverWords

/-! The outer files and the middle file have opposite parity for each
    colour. Only a single post-move stone can break that argument. -/
namespace Phase5
open Connect4 (Player)
open Connect4.NarrowBoards C4W5
set_option maxHeartbeats 750000
variable {a b u v d e H : Nat}


def Stripe (k : Nat) (i r : Nat) :=
  (i=0 ∨ i=4 → r%2=k) ∧ (i=2 → r%2≠k)

lemma stripe {p : Player} {i : Fin 5} {r : Nat} (g : stone (P a b u v d e i) r = some p) :
    Stripe (if p = .white then 0 else 1) i.val r := by
  rcases fin5_cases i with rfl|rfl|rfl|rfl|rfl <;> cases p <;>
    simp [P,Stripe,pair_b,pair_w,mid_w,mid_b] at g ⊢ <;> omega

lemma blocks {B : B5} {k : Nat} {p : Player} {x y s : Int}
    (pat : ∀ i r, stone (B i) r = some p → Stripe k i.val r)
    (h : HasFourDir H B p x y 1 s) : False := by
  have loc (j : Fin 4) : 0 ≤ x+j.val ∧ x+j.val < 5 ∧
      (x+j.val=0 ∨ x+j.val=4 → (y+j.val*s)%2=(k:Int)) ∧
      (x+j.val=2 → (y+j.val*s)%2 ≠ (k:Int)) := by
    obtain ⟨i,z,g,_,a⟩ := cellAtInt_some (h j)
    have t := pat i _ a
    simp only [mul_one] at z
    unfold Stripe at t
    omega
  have z := loc 0
  have t := loc 1
  have q := loc 2
  have r := loc 3
  norm_num at z t q r
  omega

lemma vertical {B : B5} {p : Player} {x y : Int}
    (n : ∀ i r, ¬ (stone (B i) r = some p ∧ stone (B i) (r+1) = some p ∧
        stone (B i) (r+2) = some p)) (h : HasFourDir H B p x y 0 1) : False := by
  obtain ⟨i,c,g,_,s⟩ := cellAtInt_some (h 0)
  obtain ⟨j,c',_,_,t⟩ := cellAtInt_some (h 1)
  obtain ⟨l,c'',_,_,u⟩ := cellAtInt_some (h 2)
  norm_num at c g s c' t c'' u
  have ji : j=i := Fin.ext (by omega)
  have li : l=i := Fin.ext (by omega)
  subst j; subst l
  apply n i y.toNat
  rw [← show (y+1).toNat=y.toNat+1 by omega,← show (y+2).toNat=y.toNat+2 by omega]
  exact ⟨s,t,u⟩

theorem quiet (H a b u v d e : Nat) (p : Player) : ¬ HasFour H (P a b u v d e) p := by
  rintro (⟨x,y,h⟩|⟨x,y,h⟩|⟨x,y,h⟩|⟨x,y,h⟩)
  · exact vertical (fun i r => no_triple i r p) h
  all_goals exact blocks (fun _ _ => stripe) h

end Phase5
