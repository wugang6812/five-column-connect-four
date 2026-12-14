import C4W5.Compact.LongWallZero.SlopeSwap

/-! Protecting the first file by winning on row three. When the fourth
    file passes six the two right files switch once, then stay even. -/
namespace Phase5.Slope
open Connect4 (Player)
open Connect4.NarrowBoards C4W5
set_option maxHeartbeats 1800000
variable {a b d e u v m H : Nat} {R : B5} {i j : Fin 5}
open Grid (after)
open Relay

namespace Threat

def Flag (c : Fin 5) (y : Nat) :=
  (c≠2 ∧ y=0) ∨ (c=0 ∧ y=1) ∨ (c=3 ∧ (y=1 ∨ y=7 ∨ y=8)) ∨ (c=4 ∧ (y=5 ∨ y=6))

def Pale (b : Nat) (p : Bool) (c : Nat) (y : Int) :=
  c<5 ∧ 0≤y ∧ (c=0 → y≤1) ∧ (c=1 → y≤2*(b:Int) → y%2=0) ∧
  (c=2 → y≤2*(b:Int) → y%2=1) ∧ (c=3 → y≠4 ∧ (p=true → y≠6)) ∧
  (c=4 → y≠3 ∧ y≠7 ∧ y≠9 ∧ (p=false → y≠5))

lemma no_line {p : Bool} (hb : 5≤b)
    (mask : ∀ c y, stone (R c) y = some .white → Pale b p c.val y)
    (e : ∀ c y, Exceptional R c y → Flag c y) (nb : ¬ HasFour H R .black)
    {x y s : Int} (sl : s=0 ∨ s=1 ∨ s= -1) (h : HasFourDir H R .white x y 1 s) : False := by
  have atK (k : Fin 4) : 0≤x+k.val ∧ Pale b p (x+k.val).toNat (y+k.val*s) := by
    obtain ⟨c,eq,lo,_,z⟩ := cellAtInt_some (h k)
    simp only [mul_one] at eq
    have v := mask c _ z
    rw [Int.toNat_of_nonneg lo] at v
    rw [eq,Int.toNat_natCast]
    exact ⟨by omega,v⟩
  have l := atK 0
  have u := atK 1
  have n := atK 2
  have r := atK 3
  have x0 : x=0 ∨ x=1 := by have := r.2.1; omega
  rcases x0 with rfl|rfl
  · simp [Pale] at l u n r
    rcases sl with rfl|rfl|rfl <;> omega
  obtain ⟨k,c,eq,bad⟩ := exists_exceptional_in_line
    (Or.inr (by rcases sl with rfl|rfl|rfl <;> simp)) nb h
  have fl := e c _ bad
  have lo := (atK k).2.2.1
  simp only [mul_one] at eq
  unfold Flag at fl
  cases p <;> simp [Pale] at l u n r <;> rcases sl with rfl|rfl|rfl <;> omega

theorem exclude {p : Bool} (hb : 5≤b)
    (mask : ∀ c y, stone (R c) y = some .white → Pale b p c.val y)
    (e : ∀ c y, Exceptional R c y → Flag c y) (nb : ¬ HasFour H R .black) :
    ¬ HasFour H R .white := by
  rintro (⟨x,y,p⟩|⟨x,y,p⟩|⟨x,y,p⟩|⟨x,y,p⟩)
  · obtain ⟨i,c1,g,_,s⟩ := cellAtInt_some (p 1)
    obtain ⟨j,c2,_,_,t⟩ := cellAtInt_some (p 2)
    obtain ⟨l,c3,_,_,u⟩ := cellAtInt_some (p 3)
    obtain ⟨z,cz,lo,_,w⟩ := cellAtInt_some (p 0)
    norm_num at c1 g s c2 t c3 u lo cz w
    have ji : j=i := Fin.ext (by omega)
    have li : l=i := Fin.ext (by omega)
    subst j; subst l
    have k := e i _ ⟨t,.inr (by rwa [show (y+2).toNat-1=(y+1).toNat by omega])⟩
    have d := e i _ ⟨u,.inr (by rwa [show (y+3).toNat-1=(y+2).toNat by omega])⟩
    have zi : z=i := Fin.ext (by omega)
    subst z
    have v := e i _ ⟨s,.inr (by rwa [show (y+1).toNat-1=y.toNat by omega])⟩
    unfold Flag at v k d;omega
  all_goals exact no_line hb mask e nb (by decide) p

end Threat
end Phase5.Slope
