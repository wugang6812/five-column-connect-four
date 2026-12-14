import C4W5.Compact.LongWallZero.RelayRow

/-! Once file four has both anchors, all low White lines are blocked by parity
    or by the bottom of file three. For high lines use shift-down. -/
namespace Phase5.Roof
open Connect4 (Player)
open Connect4.NarrowBoards C4W5
set_option maxHeartbeats 1250000
variable {b H : Nat} {R : B5} {i j : Fin 5}
open Grid (after)
open Relay

def Light (b : Nat) (i : Nat) (y : Int) : Prop :=
  i<5 ∧ 0≤y ∧ (i=0 → y≠3) ∧ (i=1 → y≤2*(b:Int) → y%2=0) ∧
    (i=2 → y≠0) ∧ (i=3 → y≤2*(b:Int) → y=0 ∨ y%2=1)

def Mask (b : Nat) (R : B5) := ∀ c y, stone (R c) y = some .white → Light b c.val y
def Spot (b : Nat) (i : Fin 5) (y : Nat) := y≤1 ∨ (i=4 ∧ y+1=2*b)

lemma stop_line (hb : 3≤b) (m : Mask b R)
    (e : ∀ c y, Exceptional R c y → Spot b c y) (nb : ¬ HasFour H R .black)
    {x y s : Int} (sl : s=0 ∨ s=1 ∨ s= -1) (h : HasFourDir H R .white x y 1 s) : False := by
  have atK (k : Fin 4) : 0≤x+k.val ∧ Light b (x+k.val).toNat (y+k.val*s) := by
    obtain ⟨c,eq,lo,_,z⟩ := cellAtInt_some (h k)
    simp only [mul_one] at eq
    have v := m c _ z
    rw [Int.toNat_of_nonneg lo] at v
    rw [eq,Int.toNat_natCast]
    exact ⟨by omega,v⟩
  obtain ⟨k,c,eq,bad⟩ := exists_exceptional_in_line
    (Or.inr (by rcases sl with rfl|rfl|rfl <;> simp)) nb h
  have p := e c _ bad
  have lo := (atK k).2.2.1
  have l := atK 0
  have u := atK 1
  have n := atK 2
  have r := atK 3
  have x0 : x=0 ∨ x=1 := by have := r.2.1; omega
  unfold Spot at p
  simp only [mul_one] at eq
  rcases x0 with rfl|rfl
  · have a : y ≠ 3 := by simpa using l.2.2.2.1 (by decide)
    have d : y+s ≤ 2*(b:Int) → (y+s)%2=0 := by simpa using u.2.2.2.2.1 (by decide)
    have t : y+2*s≠0 := by simpa using n.2.2.2.2.2.1 (by decide)
    have w : y+3*s≤2*(b:Int) → y+3*s=0 ∨ (y+3*s)%2=1 := by simpa using r.2.2.2.2.2.2 (by decide)
    have low : 0 ≤ y := by simpa using l.2.2.1
    clear l u n r
    rcases sl with rfl|rfl|rfl <;> omega
  · have d : y ≤ 2*(b:Int) → y%2=0 := by simpa using l.2.2.2.2.1 (by decide)
    have t : y+s≠0 := by simpa using u.2.2.2.2.2.1 (by decide)
    have w : y+2*s≤2*(b:Int) → y+2*s=0 ∨ (y+2*s)%2=1 := by simpa using n.2.2.2.2.2.2 (by decide)
    have low : 0 ≤ y+3*s := by simpa using r.2.2.1
    have low' : 0 ≤ y := by simpa using l.2.2.1
    clear l u n r
    rcases sl with rfl|rfl|rfl <;> omega

theorem stop (hb : 3≤b) (m : Mask b R)
    (e : ∀ c y, Exceptional R c y → Spot b c y) (nb : ¬ HasFour H R .black) :
    ¬ HasFour H R .white := by
  rintro (⟨x,y,p⟩|⟨x,y,p⟩|⟨x,y,p⟩|⟨x,y,p⟩)
  · obtain ⟨i,c1,g,_,s⟩ := cellAtInt_some (p 1)
    obtain ⟨j,c2,_,_,t⟩ := cellAtInt_some (p 2)
    obtain ⟨l,c3,_,_,u⟩ := cellAtInt_some (p 3)
    obtain ⟨_,_,lo,_,_⟩ := cellAtInt_some (p 0)
    norm_num at c1 g s c2 t c3 u lo
    have ji : j=i := Fin.ext (by omega)
    have li : l=i := Fin.ext (by omega)
    subst j; subst l
    have a := e i _ ⟨t,.inr (by rwa [show (y+2).toNat-1=(y+1).toNat by omega])⟩
    have d := e i _ ⟨u,.inr (by rwa [show (y+3).toNat-1=(y+2).toNat by omega])⟩
    unfold Spot at a d;omega
  all_goals exact stop_line hb m e nb (by decide) p

end Phase5.Roof
