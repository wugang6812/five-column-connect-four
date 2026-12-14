import C4W5.Compact.LongWallZero.SlopeBase

/-! The rising diagonal uses rows 2b-2,2b-1,2b,2b+1.
    A premature cap of file five shifts the target to a horizontal. -/
namespace Phase5.Slope
open Connect4 (Player)
open Connect4.NarrowBoards C4W5
set_option maxHeartbeats 1800000
variable {a b d e u v m H : Nat} {R : B5} {i j : Fin 5}
open Grid (after)
open Relay

variable {wide : Bool}

def Seal (R : B5) := Held R 3 2 ∨ Held R 4 3
def Pins (m : Nat) (R : B5) :=
  (1≤m → Held R 3 (2*m)) ∧ (2≤m → Held R 3 (2*m-2))

lemma Seal.next (z : Seal R) (i j) : Seal (after R i j) :=
  z.imp (fun h => keep h i j) (fun h => keep h i j)

lemma Seal.white (z : Seal R) (i) : Block (play R i .white) :=
  z.imp (fun h _ => retained h i) (fun h _ => retained h i)

lemma Pins.next (p : Pins m R) (i j) : Pins m (after R i j) :=
  ⟨fun h => keep (p.1 h) .., fun h => keep (p.2 h) ..⟩

lemma Pins.guard (p : Pins m R) (z : Seal R) (i) : Guard m R i :=
  ⟨z.white i,fun h _ => retained (p.1 h) i,fun h _ => retained (p.2 h) i⟩

lemma line (s : Base H b m R wide) (hi : 2*b+2≤H)
    (x : Held R 3 (2*b)) (z : Held R 4 (2*b)) : HasFour H R .black := by
  have h : 2*b<H := by omega
  refine .inr (.inl ⟨1,((2*b:Nat):Int),?_⟩)
  intro k
  fin_cases k <;> simp only [mul_zero,add_zero]
  · exact cell s.top h
  · exact cell (s.center _ (by omega) (by omega)) h
  · exact cell x h
  · exact cell z h

lemma rising (s : Base H b m R wide) (hb : 3≤b) (hi : 2*b+2≤H)
    (x : Held R 3 (2*b-1)) (z : Held R 4 (2*b)) : HasFour H R .black := by
  refine .inr (.inr (.inl ⟨1,((2*b-3:Nat):Int),?_⟩))
  intro k
  fin_cases k
  · exact cell (s.wall (2*b-3) (by omega) (by omega)) (by omega)
  · convert cell (s.center (2*b-2) (by omega) (by omega)) (H:=H) (by omega) using 2 <;> norm_num;omega
  · convert cell x (H:=H) (by omega) using 2 <;> norm_num;omega
  · convert cell z (H:=H) (by omega) using 2 <;> norm_num;omega

theorem finish (hh : H%2=0) (hb : 3≤b) (hi : 2*b+2≤H)
    {R : B5} (s : Base H b m R wide) (z : Seal R) (lock : Lock m R)
    (tie : Twinned R)
    (h4 : (R 3).length%2=1) (h5 : (R 4).length=H)
    (x : Aim R 3 (2*b)) (y : Held R 4 (2*b)) : Victory H R := by
  by_cases nb : HasFour H R .black
  · exact victory_end s.now nb
  have f := s.first
  have low : (R 3).length<2*b := by
    by_cases hit : 2*b<(R 3).length
    · exact False.elim (nb (line s hi (x hit) y))
    omega
  refine victory_reply s.valid s.turn ⟨3,by unfold Legal;omega⟩ ?_
  intro i g
  have len : (R i).length<H := g
  obtain ⟨j,l,sel⟩ : ∃ j, Legal H (play R i .white) j ∧
      (i=j ∨ ((R i).length+1=H ∧ Twins i j)) := by
    by_cases cap : (R i).length+1=H
    · have which : i=1 ∨ i=2 := by rcases fin5_cases i with rfl|rfl|rfl|rfl|rfl <;> omega
      obtain ⟨j,l,t⟩ := twin_cap hh s.valid tie cap which
      exact ⟨j,l,.inr ⟨cap,t⟩⟩
    · exact ⟨i,by rw [Legal,play_len_self];omega,.inl rfl⟩
  have how : (m=m ∧ i=j) ∨ (i≠0 ∧ j≠0 ∧
      ((m=m ∧ (R i).length+1=H) ∨ (m=0 ∧ i=4 ∧ (R i).length+2=2*m ∧ m≤b))) := by
    unfold Twins at sel;omega
  have guard : Guard m R i := ⟨z.white i,fun h => wAim (lock.1 h) (by omega),
    fun h => wAim (lock.2 h) (by omega)⟩
  refine ⟨j,l,finish hh hb hi (R:=after R i j) (s.step hb nb g l guard how)
    (z.next ..) ⟨fun h => aim (lock.1 h) i j (by omega),fun h => aim (lock.2 h) i j (by omega)⟩
    (twin_next tie (sel.imp_right (fun h => .inl h.2))) ?_ ?_ (aim x i j (by omega)) (keep y ..)⟩
  all_goals rcases sel with rfl|⟨_,⟨rfl,rfl⟩|⟨rfl,rfl⟩⟩
  all_goals simp only [size]; split_ifs <;> first | omega | (subst i;omega)
termination_by remaining H R
decreasing_by all_goals exact less s.valid g l

theorem ascend (hh : H%2=0) (hb : 3≤b) (hi : 2*b+2≤H)
    {R : B5} (s : Base H b m R wide) (z : Seal R) (lock : Pins m R)
    (tie : Twinned R)
    (h4 : (R 3).length%2=0) (h5 : (R 4).length%2=1)
    (x : Aim R 3 (2*b-1)) (y : Aim R 4 (2*b)) : Victory H R := by
  by_cases nb : HasFour H R .black
  · exact victory_end s.now nb
  have f := s.first
  have v := s.valid 4
  have miss : (R 3).length<2*b ∨ (R 4).length<2*b := by
    by_contra! both
    exact nb (rising s hb hi (x (by omega)) (y (by omega)))
  refine victory_reply s.valid s.turn ⟨4,by unfold Legal;omega⟩ ?_
  intro i g
  have len : (R i).length<H := g
  by_cases cap : (R i).length+1=H
  · by_cases mid : i=1 ∨ i=2
    · obtain ⟨j,l,k⟩ := twin_cap hh s.valid tie cap mid
      refine ⟨j,l,ascend hh hb hi (R:=after R i j)
        (s.step hb nb g l (lock.guard z i)
          (.inr ⟨by omega,by unfold Twins at k;omega,.inl ⟨rfl,cap⟩⟩))
        (z.next ..) (lock.next ..) (twin_next tie (.inr (.inl k)))
        ?_ ?_ (aim x i j (by omega)) (aim y i j (by omega))⟩
      all_goals rcases k with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> simp [size] <;> omega
    have eq : i=4 := by rcases fin5_cases i with rfl|rfl|rfl|rfl|rfl <;> omega
    subst i
    have l : Legal H (play R 4 .white) 3 := by simp [Legal,play_len];omega
    have p := lock.next 4 3
    refine ⟨3,l,finish hh hb hi (R:=after R 4 3)
      (s.step hb nb g l (lock.guard z 4) (.inr ⟨by decide,by decide,.inl ⟨rfl,cap⟩⟩))
      (z.next ..) ⟨fun h _ => p.1 h,fun h _ => p.2 h⟩
        (twin_next tie (.inr (.inr ⟨rfl,rfl⟩))) ?_ ?_ ?_ (keep (y (by omega)) ..)⟩
    all_goals simp [Aim,size];omega
  have l : Legal H (play R i .white) i := by rw [Legal,play_len_self];omega
  refine ⟨i,l,ascend hh hb hi (R:=after R i i)
    (s.step hb nb g l (lock.guard z i) (.inl ⟨rfl,rfl⟩)) (z.next ..) (lock.next ..)
      (twin_next tie (.inl rfl)) ?_ ?_ (aim x i i (by omega)) (aim y i i (by omega))⟩
  all_goals rw [size];split <;> omega
termination_by remaining H R
decreasing_by all_goals exact less s.valid g l

end Phase5.Slope
