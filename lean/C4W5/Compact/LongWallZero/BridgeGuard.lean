import C4W5.Compact.LongWallZero.LowerFamily

/-! Three races for file four. The target t uses zero-based rows.
    In the lower race five may contain a white triple, in the upper
    race it cannot contain a third white stone. -/
namespace Phase5.Slope.Bridge
open Connect4 (Player)
open Connect4.NarrowBoards C4W5
set_option maxHeartbeats 1800000
variable {a b d e u v m H : Nat} {R : B5} {i j : Fin 5}
open Grid (after)
open Relay
variable {q t : Nat}


def Target (b t : Nat) := t+2=2*b ∨ t=2*b

def Flag (b t : Nat) (c : Fin 5) (y : Nat) :=
  (c≠2 ∧ y=0) ∨ (c=3 ∧ (y=1 ∨ y=2 ∨ y=5 ∨ y=7 ∨ y=9 ∧ y<t)) ∨
    (c=4 ∧ (y+1=2*b ∨ y=t+2))

def Pale (b t c : Nat) (y : Int) :=
  c<5 ∧ 0≤y ∧ (c=0 → y≠3 ∧ y≠5) ∧ (c=1 → y≤2*(b:Int) → y%2=0) ∧
  (c=2 → y≤t → y%2=1) ∧ (c=3 → y<t ∧ y+2≠2*(b:Int)) ∧ (c=4 → y≠1 ∧ y≠3)

lemma no_line (hb : 5≤b) (ht : Target b t)
    (mask : ∀ c y, stone (R c) y = some .white → Pale b t c.val y)
    (e : ∀ c y, Exceptional R c y → Flag b t c y) (nb : ¬ HasFour H R .black)
    {x y s : Int} (sl : s=0 ∨ s=1 ∨ s= -1) (h : HasFourDir H R .white x y 1 s) : False := by
  have atK (k : Fin 4) : 0≤x+k.val ∧ Pale b t (x+k.val).toNat (y+k.val*s) := by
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
  obtain ⟨k,c,eq,bad⟩ := exists_exceptional_in_line
    (Or.inr (by rcases sl with rfl|rfl|rfl <;> simp)) nb h
  have fl := e c _ bad
  have lo := (atK k).2.2.1
  simp only [mul_one] at eq
  unfold Flag at fl
  unfold Target at ht
  rcases x0 with rfl|rfl <;> simp [Pale] at l u n r <;> rcases sl with rfl|rfl|rfl <;> omega

theorem exclude (hb : 5≤b) (ht : Target b t)
    (mask : ∀ c y, stone (R c) y = some .white → Pale b t c.val y)
    (e : ∀ c y, Exceptional R c y → Flag b t c y) (nb : ¬ HasFour H R .black) :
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
  all_goals exact no_line hb ht mask e nb (by decide) p


lemma update (old : ∀ c y, Exceptional R c y ∨ PotExc H R c y → Flag b t c y)
    (g : Legal H R i)
    (extra : i≠j → (R i).length+1<H → Flag b t i ((R i).length+1)) :
    ∀ c y, Exceptional (after R i j) c y ∨ PotExc H (after R i j) c y → Flag b t c y := by
  intro c y h
  rcases h with z|pot
  · rcases exceptional_play z with z|⟨_,_,bad,_⟩
    · rcases exceptional_play z with k|⟨rfl,r,_,low⟩
      · exact old _ _ (.inl k)
      · exact old _ _ (.inr ⟨r,g,low⟩)
    · contradiction
  by_cases cj : c=j
  · subst c;exact False.elim (not_exc_top_black pot)
  by_cases ci : c=i
  · subst c
    have ht := pot.2.1
    have hit := pot.1
    rw [size,ite_eq_left rfl,ite_eq_right cj] at ht hit
    rw [hit];exact extra cj ht
  · unfold PotExc after at pot
    rw [play_ne _ _ _ _ cj,play_ne _ _ _ _ ci] at pot
    exact old c y (.inr pot)



end Phase5.Slope.Bridge
