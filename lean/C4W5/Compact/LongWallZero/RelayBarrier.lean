import C4W5.Compact.LongWallZero.CoverBarrier
import C4W5.Compact.LongWallZero.CoverGrid

/-! Below q, alternating files rule out the low attacks. Above it,
    files two and four separate White while one target is still low. -/
namespace Phase5.Relay
open Connect4 (Player)
open Connect4.NarrowBoards C4W5
set_option maxHeartbeats 1000000
variable {b H k q : Nat} {R : B5}

def Low (b q i : Nat) (r : Int) : Prop :=
  i<5 ∧ 0≤r ∧ (i=0 → r%2=0) ∧ (i=1 → r≤2*(b:Int) → r%2=0) ∧
  (i=2 → r<(q:Int) → r%2=1) ∧ (i=3 → r+2≤(q:Int) ∨ r%2=1) ∧
  (i=4 → r<(q:Int) → r%2=0)

def Mark (b q : Nat) (R : B5) : Prop :=
  ∀ i y, stone (R i) y = some .white → Low b q i.val y

def Short (b : Nat) (R : B5) : Prop :=
  (R 2).length ≤ 2*b ∨ (R 3).length < 2*b

def Clean (R : B5) : Prop :=
  ∀ i y, 1≤y → ¬ (stone (R i) y = some .white ∧ stone (R i) (y+1) = some .white ∧
    stone (R i) (y+2) = some .white)

def Top (H : Nat) (R : B5) : Prop :=
  ∀ i y, 1≤y → Legal H R i → y+2=(R i).length →
    ¬(stone (R i) y = some .white ∧ stone (R i) (y+1) = some .white)

theorem quiet_ext (m : Mark b q R) (c : Clean R)
    (sh : Short b R ∨ ((R 3).length ≤ 2*b ∧ stone (R 2) (2*b) = some .black)) :
    ¬HasFour H R .white := by
  have cut {x y s : Int} (slope : s=0 ∨ s=1 ∨ s= -1)
      (p : HasFourDir H R .white x y 1 s) : False := by
    have atK (j : Fin 4) : 0 ≤ x+j.val ∧ Low b q (x+j.val).toNat (y+j.val*s) ∧
        (x+j.val=2 → y+j.val*s<(R 2).length ∧ (Short b R ∨ y+j.val*s≠2*(b:Int))) ∧
        (x+j.val=3 → y+j.val*s<(R 3).length) := by
      obtain ⟨i,eq,lo,_,t⟩ := cellAtInt_some (p j)
      simp only [mul_one] at eq
      rw [eq,Int.toNat_natCast]
      have q := m i _ t
      rw [Int.toNat_of_nonneg lo] at q
      have hi := stone_bound _ _ _ t
      refine ⟨by omega,q,?_,?_⟩
      · intro h
        have eq : i=2 := Fin.ext (by omega)
        subst i
        refine ⟨by omega,?_⟩
        rcases sh with a|⟨_,a⟩
        · exact .inl a
        right
        intro bad
        rw [show (y+j.val*s).toNat=2*b by omega,a] at t
        contradiction
      · intro h; rw [show (3:Fin 5)=i from Fin.ext (by omega)]; omega
    have l := atK 0
    have u := atK 1
    have n := atK 2
    have r := atK 3
    have hx : x=0 ∨ x=1 := by have := r.2.1.1; omega
    unfold Short at sh l u n r
    rcases hx with rfl|rfl
    · have z1 : y%2=0 := by simpa using l.2.1.2.2.1 (by decide)
      have z2 : y+s ≤ 2*(b:Int) → (y+s)%2=0 := by
        simpa using u.2.1.2.2.2.1 (by decide)
      have z3 : y+2*s<(q:Int) → (y+2*s)%2=1 := by
        simpa using n.2.1.2.2.2.2.1 (by decide)
      have z4 : y+3*s+2≤(q:Int) ∨ (y+3*s)%2=1 := by
        simpa using r.2.1.2.2.2.2.2.1 (by decide)
      have z5 : y+2*s<(R 2).length ∧ ((R 2).length ≤ 2*b ∨ (R 3).length < 2*b ∨ y+2*s≠2*(b:Int)) := by simpa [or_assoc] using n.2.2.1 (by decide)
      have z6 : y+3*s<(R 3).length := by simpa using r.2.2.2 (by decide)
      clear l u n r
      rcases slope with rfl|rfl|rfl <;> omega
    · have z2 : y ≤ 2*(b:Int) → y%2=0 := by simpa using l.2.1.2.2.2.1 (by decide)
      have z3 : y+s<(q:Int) → (y+s)%2=1 := by
        simpa using u.2.1.2.2.2.2.1 (by decide)
      have z4 : y+2*s+2≤(q:Int) ∨ (y+2*s)%2=1 := by
        simpa using n.2.1.2.2.2.2.2.1 (by decide)
      have z5 : y+3*s<(q:Int) → (y+3*s)%2=0 := by
        simpa using r.2.1.2.2.2.2.2.2 (by decide)
      have z6 : y+s<(R 2).length ∧ ((R 2).length ≤ 2*b ∨ (R 3).length < 2*b ∨ y+s≠2*(b:Int)) := by simpa [or_assoc] using u.2.2.1 (by decide)
      have z7 : y+2*s<(R 3).length := by simpa using n.2.2.2 (by decide)
      clear l u n r
      rcases slope with rfl|rfl|rfl <;> omega
  rintro (⟨x,y,p⟩|⟨x,y,p⟩|⟨x,y,p⟩|⟨x,y,p⟩)
  · obtain ⟨i,c1,g,_,s⟩ := cellAtInt_some (p 1)
    obtain ⟨j,c2,_,_,t⟩ := cellAtInt_some (p 2)
    obtain ⟨l,c3,_,_,u⟩ := cellAtInt_some (p 3)
    obtain ⟨_,_,lo,_,_⟩ := cellAtInt_some (p 0)
    norm_num at c1 g s c2 t c3 u lo
    have ji : j=i := Fin.ext (by omega)
    have li : l=i := Fin.ext (by omega)
    subst j; subst l
    apply c i (y+1).toNat (by omega)
    rw [show (y+1).toNat+1=(y+2).toNat by omega,show (y+1).toNat+2=(y+3).toNat by omega]
    exact ⟨s,t,u⟩
  · exact cut (by decide) p
  · exact cut (by decide) p
  · exact cut (by decide) p

theorem quiet (m : Mark b q R) (c : Clean R) (sh : Short b R) :
    ¬HasFour H R .white := quiet_ext m c (.inl sh)

lemma raiseW (m : Mark b q R) (i : Fin 5) (ok : Low b q i.val (R i).length) :
    Mark b q (play R i .white) := by
  intro j y t
  by_cases h : j=i
  · subst j; rw [play_eq,stone_append] at t
    split at t
    · exact m _ _ t
    · split at t
      · subst y; exact ok
      · contradiction
  · rw [play_ne _ _ _ _ h] at t; exact m _ _ t

lemma old {i j : Fin 5} {y : Nat}
    (s : stone (play R i .black j) y = some .white) : stone (R j) y = some .white := by
  by_cases eq : j=i
  · subst j; rw [play_eq] at s; exact stone_append_other (by decide) s
  · rwa [play_ne _ _ _ _ eq] at s

lemma cleanW (c : Clean R) (t : Top H R) {i : Fin 5} (h : Legal H R i) :
    Clean (play R i .white) := by
  rintro j y pos ⟨x,z,w⟩
  by_cases eq : j=i
  · subst j
    have hi := stone_bound _ _ _ w
    rw [play_len_self] at hi
    rw [play_eq,stone_append,ite_eq_left (by omega)] at x
    rw [play_eq,stone_append,ite_eq_left (by omega)] at z
    by_cases last : y+2=(R i).length
    · exact t i y pos h last ⟨x,z⟩
    · rw [play_eq,stone_append,ite_eq_left (by omega)] at w
      exact c i y pos ⟨x,z,w⟩
  · rw [play_ne _ _ _ _ eq] at x z w
    exact c j y pos ⟨x,z,w⟩

lemma topAfter (t : Top H R) (i j : Fin 5) (allowed : i=j ∨ (R i).length+1=H ∨ (R i).length=1) :
    Top H (Grid.after R i j) := by
  intro a y pos l eq
  rintro ⟨z,w⟩
  unfold Grid.after at *
  by_cases ab : a=j
  · subst a
    rw [play_len_self] at eq
    rw [play_eq,stone_append] at w
    split_ifs at w <;> first | contradiction | omega
  · unfold Legal at l
    rw [play_ne _ _ _ _ ab] at l eq z w
    by_cases aw : a=i
    · subst a; rw [play_len_self] at l eq; omega
    · rw [play_ne _ _ _ _ aw] at l eq z w
      exact t _ _ pos l eq ⟨z,w⟩

end Phase5.Relay
