import C4W5.Compact.LongWallZero.CrownSpots
import C4W5.Compact.LongWallZero.Victory

/-! White lines with a single new exceptional level in the fifth file.
    Levels use zero-based coordinates. The parameter m=0 allows no new level. -/
namespace Phase5.Slope
open Connect4 (Player)
open Connect4.NarrowBoards C4W5
set_option maxHeartbeats 1800000
variable {a b d e u v m H : Nat} {R : B5} {i j : Fin 5}
open Grid (after)
open Relay

def Light (b m i : Nat) (y : Int) : Prop :=
  i<5 ∧ 0≤y ∧ (i=0 → y≠3) ∧ (i=1 → y≤2*(b:Int) → y%2=0) ∧
  (i=2 → y≤2*(b:Int) → y%2=1) ∧
  (i=3 → (1≤m → y≠2*(m:Int)) ∧ (2≤m → y+2≠2*(m:Int)))

def Mask (b m : Nat) (R : B5) := ∀ c y, stone (R c) y = some .white → Light b m c.val y
def Spot (m : Nat) (c : Fin 5) (y : Nat) :=
  (c≠2 ∧ y=0) ∨ (c=3 ∧ y=1) ∨ (c=4 ∧ y+1=2*m)

def Block (R : B5) := Aim R 3 2 ∨ Aim R 4 3

def Shield (R : B5) (c : Fin 5) (y : Nat) :=
  c=3 ∧ (y=2 ∨ y=4) ∧
  (∀ t, t=y+3 ∨ t+3=y → Aim R 0 t) ∧ (∀ t, t=y+1 ∨ t+1=y → Held R 4 t)

def Sites (R : B5) (m : Nat) (c : Fin 5) (y : Nat) := Spot m c y ∨ Shield R c y

lemma ordinary (hb : 3≤b) (mask : Mask b m R)
    {x y s : Int} (sl : s=0 ∨ s=1 ∨ s= -1) (h : HasFourDir H R .white x y 1 s)
    {k : Fin 4} {c : Fin 5} (eq : x+k.val=c.val) (start : x=0 ∨ x=1)
    (p : Sites R m c (y+k.val*s).toNat) (lo : 0≤y+k.val*s) :
    Spot m c (y+k.val*s).toNat := by
  rcases p with p|⟨rfl,y4,left,right⟩
  · exact p
  have at0 := h 0
  have at3 := h 3
  obtain ⟨i,ei,li,_,wi⟩ := cellAtInt_some at0
  obtain ⟨j,ej,lj,_,wj⟩ := cellAtInt_some at3
  norm_num at eq ei ej li lj wi wj
  rcases start with rfl|rfl
  · have a : i=0 := Fin.ext (by omega)
    subst i
    by_cases hor : s=0
    · subst s
      obtain ⟨t,et,lt,_,wt⟩ := cellAtInt_some (h 2)
      norm_num at et wt
      have a : t=2 := Fin.ext (by omega)
      subst t
      have par := (mask 2 _ wt).2.2.2.2.1 (by decide)
      omega
    have a := left y.toNat (by rcases sl with rfl|rfl|rfl <;> omega) (stone_bound _ _ _ wi)
    unfold Held at a; rw [a] at wi; contradiction
  · have a : j=4 := Fin.ext (by omega)
    subst j
    by_cases hor : s=0
    · subst s
      obtain ⟨t,et,lt,_,wt⟩ := cellAtInt_some (h 1)
      norm_num at et wt
      have a : t=2 := Fin.ext (by omega)
      subst t
      have par := (mask 2 _ wt).2.2.2.2.1 (by decide)
      omega
    have a := right (y+3*s).toNat (by rcases sl with rfl|rfl|rfl <;> omega)
    unfold Held at a;rw [a] at wj;contradiction

lemma stop_line (hb : 3≤b) (hm : m≤b) (mask : Mask b m R) (block : Block R)
    (e : ∀ c y, Exceptional R c y → Sites R m c y) (nb : ¬ HasFour H R .black)
    {x y s : Int} (sl : s=0 ∨ s=1 ∨ s= -1) (h : HasFourDir H R .white x y 1 s) : False := by
  have atK (k : Fin 4) : 0≤x+k.val ∧ Light b m (x+k.val).toNat (y+k.val*s) := by
    obtain ⟨c,eq,lo,_,z⟩ := cellAtInt_some (h k)
    simp only [mul_one] at eq
    have v := mask c _ z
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
  simp only [mul_one] at eq
  have p := ordinary hb mask sl h (k:=k) (c:=c) (by omega) x0 p lo
  unfold Spot at p
  rcases x0 with rfl|rfl
  · have a : y ≠ 3 := by simpa using l.2.2.2.1 (by decide)
    have d : y+s ≤ 2*(b:Int) → (y+s)%2=0 := by simpa using u.2.2.2.2.1 (by decide)
    have t : y+2*s≤2*(b:Int) → (y+2*s)%2=1 := by simpa using n.2.2.2.2.2.1 (by decide)
    have low : 0 ≤ y := by simpa using l.2.2.1
    have low4 : 0 ≤ y+3*s := by simpa using r.2.2.1
    clear l u n r
    rcases sl with rfl|rfl|rfl <;> omega
  · have no : y≠0 ∨ s≠1 := by
      by_contra! z
      obtain ⟨rfl,rfl⟩ := z
      have p := h 2
      have q := h 3
      norm_num [cellAtInt] at p q
      rcases block with b|b
      · have h : stone (R 3) 2 = some .white := p.2
        have t : stone (R 3) 2 = some .black := b (stone_bound _ _ _ h)
        rw [t] at h; contradiction
      · have h : stone (R 4) 3 = some .white := q.2
        have t : stone (R 4) 3 = some .black := b (stone_bound _ _ _ h)
        rw [t] at h; contradiction
    have d : y ≤ 2*(b:Int) → y%2=0 := by simpa using l.2.2.2.2.1 (by decide)
    have t : y+s≤2*(b:Int) → (y+s)%2=1 := by simpa using u.2.2.2.2.2.1 (by decide)
    have w : (1≤m → y+2*s≠2*(m:Int)) ∧ (2≤m → y+2*s+2≠2*(m:Int)) := by
      simpa using n.2.2.2.2.2.2 (by decide)
    have low : 0 ≤ y+3*s := by simpa using r.2.2.1
    have low' : 0 ≤ y := by simpa using l.2.2.1
    clear l u n r
    rcases sl with rfl|rfl|rfl <;> omega

theorem stop (hb : 3≤b) (hm : m≤b) (mask : Mask b m R) (block : Block R)
    (e : ∀ c y, Exceptional R c y → Sites R m c y) (nb : ¬ HasFour H R .black) :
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
    unfold Sites Shield Spot at a d;omega
  all_goals exact stop_line hb hm mask block e nb (by decide) p

end Phase5.Slope
