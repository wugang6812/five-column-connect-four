import C4W5.Compact.LongWallZero.SlopeRise
namespace Phase5.Slope
open Connect4 (Player)
open Connect4.NarrowBoards C4W5
set_option maxHeartbeats 1800000
variable {a b d e u v m H : Nat} {R : B5} {i j : Fin 5}
open Grid (after)
open Relay

def Cross (R : B5) := (R 1).length%2 ≠ (R 2).length%2
def Mid (i : Fin 5) := i=1 ∨ i=2

lemma pins0 : Pins 0 R := ⟨by omega,by omega⟩

lemma Cross.playable (hh : H%2=0) (v : Valid H R) (c : Cross R) (_g : Legal H R 4) :
    ∃ j, Mid j ∧ Legal H (play R 4 .white) j ∧ (after R 4 j 1).length%2=0 ∧
      (after R 4 j 2).length%2=0 := by
  have h := v 1
  have t := v 2
  unfold Cross at c
  by_cases one : (R 1).length%2=1
  · refine ⟨1,.inl rfl,?_,?_,?_⟩
    all_goals simp [Legal,play_len,size];omega
  · refine ⟨2,.inr rfl,?_,?_,?_⟩
    all_goals simp [Legal,play_len,size];omega

lemma Cross.cap (hh : H%2=0) (h : Cross R) (p : Mid i) (cap : (R i).length+1=H) :
    (after R i 4 1).length%2=0 ∧ (after R i 4 2).length%2=0 := by
  unfold Cross at h
  rcases p with rfl|rfl <;> simp [size] <;> omega

lemma cap_rise (hh : H%2=0) (hb : 3≤b) (hi : 2*b+2≤H)
    (s : Base H b 0 R) (nb : ¬HasFour H R .black) (z : Seal R)
    (t : Cross R) (h4 : (R 3).length%2=0)
    (lo : (R 4).length+2≤2*b) (x : Aim R 3 (2*b-1))
    (g : Legal H R i) (cap : (R i).length+1=H) (p : Mid i) (h5 : (R 4).length%2=0) :
    Legal H (play R i .white) 4 ∧ Victory H (after R i 4) := by
  have l : Legal H (play R i .white) 4 := by rw [Legal,play_len];split <;> omega
  have m := t.cap hh p cap
  refine ⟨l,ascend hh hb hi (R:=after R i 4)
    (s.step hb nb g l (pins0.guard z i) (.inr ⟨by unfold Mid at p;omega,by decide,.inl ⟨rfl,cap⟩⟩))
    (z.next ..) pins0 (m.1.trans m.2.symm) ?_ ?_ (aim x i 4 (by omega)) (aim (by unfold Aim;omega) i 4 (by omega))⟩
  all_goals rcases p with rfl|rfl <;> simp [size] <;> omega

theorem early (hh : H%2=0) (hb : 3≤b) (hi : 2*b+2≤H)
    {R : B5} (s : Base H b 0 R) (z : Seal R) (lock : Pins m R)
    (t : Cross R) (h4 : (R 3).length%2=0)
    (lo : (R 4).length+2=2*m) (bound : m≤b) (x : Aim R 3 (2*b-1)) : Victory H R := by
  by_cases nb : HasFour H R .black
  · exact victory_end s.now nb
  have f := s.first
  refine victory_reply s.valid s.turn ⟨4,by unfold Legal;omega⟩ ?_
  intro i g
  have len : (R i).length < H := g
  by_cases cap : (R i).length+1=H
  · have p : Mid i := by unfold Mid; rcases fin5_cases i with rfl|rfl|rfl|rfl|rfl <;> omega
    exact ⟨4,cap_rise hh hb hi s nb z t h4 (by omega) x g cap p (by omega)⟩
  by_cases edge : i=4
  · subst i
    obtain ⟨j,p,l,h2,h3⟩ := t.playable hh s.valid g
    refine ⟨j,l,ascend hh hb hi (R:=after R 4 j)
      (s.step hb nb g l (pins0.guard z 4) (.inr ⟨by decide,by unfold Mid at p;omega,
        .inr ⟨rfl,rfl,lo,bound⟩⟩))
      (z.next ..) (lock.next ..) (h2.trans h3.symm) ?_ ?_ (aim x 4 j (by omega))
        (aim (by unfold Aim;omega) 4 j (by omega))⟩
    all_goals rcases p with rfl|rfl <;> simp [size] <;> omega
  have l : Legal H (play R i .white) i := by rw [Legal,play_len_self];omega
  refine ⟨i,l,early hh hb hi (R:=after R i i)
    (s.step hb nb g l (pins0.guard z i) (.inl ⟨rfl,rfl⟩)) (z.next ..) (lock.next ..)
    ?_ ?_ ?_ bound (aim x i i (by omega))⟩
  · unfold Cross at *;rw [size,size];split_ifs <;> omega
  · rw [size];split <;> omega
  · rw [size,ite_eq_right (Ne.symm edge)];omega
termination_by remaining H R
decreasing_by exact less s.valid g l

end Phase5.Slope
