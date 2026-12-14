import C4W5.Compact.LongWallZero.SlopeGuard
namespace Phase5.Slope
open Connect4 (Player)
open Connect4.NarrowBoards C4W5
set_option maxHeartbeats 1800000
variable {a b d e u v m H : Nat} {R : B5} {i j : Fin 5}
open Grid (after)
open Relay

variable {wide : Bool}

structure Base (H b m : Nat) (R : B5) (wide : Bool := false) : Prop where
  valid : Valid H R
  turn : toMove R=.white
  now : ¬HasFour H R .white
  first : (R 0).length%2=0
  left : Aim R 0 3
  wall : ∀ y, y<2*b → y%2=1 → Held R 1 y
  top : Held R 1 (2*b)
  center : ∀ y, y≤2*b → y%2=0 → Held R 2 y
  spots : ∀ c y, Exceptional R c y ∨ PotExc H R c y → if wide then Sites R m c y else Spot m c y
  bound : m≤b

def Lock (m : Nat) (R : B5) :=
  (1≤m → Aim R 3 (2*m)) ∧ (2≤m → Aim R 3 (2*m-2))

lemma mask_of (first : Aim R 0 3) (wall : ∀ y, y<2*b → y%2=1 → Held R 1 y)
    (cen : ∀ y, y≤2*b → y%2=0 → Held R 2 y) (lock : Lock m R) : Mask b m R := by
  intro c y h
  have g := stone_bound _ _ _ h
  rcases fin5_cases c with rfl|rfl|rfl|rfl|rfl <;> simp [Light]
  · intro eq;have : y=3 := by omega
    subst y;have t := first g;unfold Held at t;rw [t] at h;contradiction
  · intro lt
    by_contra z
    have t := wall y (by omega) (by omega)
    unfold Held at t;rw [t] at h;contradiction
  · intro lt
    by_contra z
    have t := cen y (by omega) (by omega)
    unfold Held at t;rw [t] at h;contradiction
  · constructor
    · intro pos eq
      have e : y=2*m := by omega
      subst y; have t := lock.1 pos g; unfold Held at t; rw [t] at h; contradiction
    · intro pos eq
      have e : y=2*m-2 := by omega
      subst y; have t := lock.2 pos g; unfold Held at t; rw [t] at h; contradiction

lemma wAim {k : Fin 5} {y : Nat} (t : Aim R k y) (skip : k=i → (R k).length≠y) :
    Aim (play R i .white) k y := by
  intro h
  rw [play_len] at h
  exact retained (t (by split at h <;> omega)) i

def Guard (m : Nat) (R : B5) (i : Fin 5) :=
  Block (play R i .white) ∧ Lock m (play R i .white)

lemma Base.white (s : Base H b m R wide) (hb : 3≤b) (nb : ¬HasFour H R .black)
    (g : Legal H R i) (ok : Guard m R i) :
    ¬ HasFour H (play R i .white) .white := by
  have ev := s.first
  refine stop hb s.bound (mask_of (wAim s.left (by omega))
    (fun y r o => retained (s.wall y r o) i)
    (fun y r o => retained (s.center y r o) i) ok.2)
    ok.1 ?_ (fun h => nb (hasFour_play_other (by decide) h))
  intro c y t
  have e : Exceptional R c y ∨ PotExc H R c y := by
    rcases exceptional_play t with k|⟨rfl,r,_,low⟩
    · exact .inl k
    · exact .inr ⟨r,g,low⟩
  have v := s.spots c y e
  split at v
  · rcases v with v|⟨rfl,t,left,right⟩
    · exact .inl v
    exact .inr ⟨rfl,t,fun a h => wAim (left a h) (by omega),fun a h => retained (right a h) i⟩
  · exact .inl v

lemma Base.step {n : Nat} (s : Base H b m R wide) (hb : 3≤b) (nb : ¬HasFour H R .black)
    (g : Legal H R i) (l : Legal H (play R i .white) j)
    (ok : Guard m R i)
    (how : (n=m ∧ i=j) ∨ (i≠0 ∧ j≠0 ∧
      ((n=m ∧ (R i).length+1=H) ∨ (m=0 ∧ i=4 ∧ (R i).length+2=2*n ∧ n≤b)))) :
    Base H b n (after R i j) wide := by
  have ev := s.first
  have bd := s.bound
  have sub : ∀ c y, (if wide then Sites R m c y else Spot m c y) →
      (if wide then Sites (after R i j) n c y else Spot n c y) := by
    intro c y h
    split at h <;> rename_i hw
    · rw [ite_eq_left hw]
      rcases h with ordinary|⟨rfl,t,left,right⟩
      · left;unfold Spot at *;omega
      exact .inr ⟨rfl,t,fun a h => aim (left a h) i j (by omega),fun a h => keep (right a h) i j⟩
    · rw [ite_eq_right hw];unfold Spot at *;omega
  refine ⟨play_valid (play_valid s.valid g) l,toMove_play_black (toMove_play_white s.turn i) j,
    fun h => s.white hb nb g ok (hasFour_play_other (by decide) h),?_,aim s.left i j (by omega),
    fun y r o => keep (s.wall y r o) ..,keep s.top ..,fun y r o => keep (s.center y r o) ..,
    ?_,by omega⟩
  · rcases how with ⟨_,rfl⟩|⟨x,y,_⟩
    · rw [size];split <;> omega
    · rw [size,ite_eq_right (Ne.symm x),ite_eq_right (Ne.symm y)];omega
  intro c y h
  rcases h with z|pot
  · rcases exceptional_play z with z|⟨_,_,bad,_⟩
    · rcases exceptional_play z with k|⟨rfl,r,_,low⟩
      · exact sub _ _ (s.spots _ _ (.inl k))
      · exact sub _ _ (s.spots _ _ (.inr ⟨r,g,low⟩))
    · contradiction
  by_cases cj : c=j
  · subst c;exact False.elim (not_exc_top_black pot)
  by_cases ci : c=i
  · subst c
    have ht := pot.2.1
    have hit := pot.1
    rw [size,ite_eq_left rfl,ite_eq_right cj] at ht hit
    split
    · left;unfold Spot;omega
    · unfold Spot;omega
  · unfold PotExc after at pot
    rw [play_ne _ _ _ _ cj,play_ne _ _ _ _ ci] at pot
    exact sub _ _ (s.spots c y (.inr pot))

end Phase5.Slope
