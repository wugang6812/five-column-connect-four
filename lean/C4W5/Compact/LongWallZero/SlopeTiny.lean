import C4W5.Compact.LongWallZero.SlopeCorner
namespace Phase5.Slope
open Connect4 (Player)
open Connect4.NarrowBoards C4W5
set_option maxHeartbeats 1800000
variable {a b d e u v m H : Nat} {R : B5} {i j : Fin 5}
open Grid (after)
open Relay

theorem tiny (hh : H%2=0) (hb : 5≤b) (hi : 2*b+2≤H)
    {R : B5} (s : Base H b 0 R) (t : Cross R)
    (full : (R 1).length=H ∨ (R 2).length=H)
    (h4 : (R 3).length=2) (h5 : (R 4).length=0 ∨ (R 4).length=2)
    (x : Held R 3 1) (first : Clear R) (last : Clear5 R) : Safe H R := by
  by_cases nb : HasFour H R .black
  · exact safeFor_of_blackFour s.now nb
  have f := s.first
  refine safe_white_reply s.turn ⟨4,by unfold Legal;omega⟩ ?_
  intro i g
  have len : (R i).length<H := g
  have ok : Guard 0 R i := by
    refine ⟨.inr ?_,by unfold Lock;omega⟩
    unfold Aim;rw [play_len];split <;> omega
  by_cases win : i≠4 ∧ (R 4).length=0
  · exact take_fifth hb hi s nb g ok win.1 (e:=0) win.2 (by omega) x
  by_cases cap : (R i).length+1=H
  · have p : Mid i := by unfold Mid;rcases fin5_cases i with rfl|rfl|rfl|rfl|rfl <;> omega
    have l : Legal H (play R i .white) 3 := by rw [Legal,play_len];split <;> omega
    have gt : (R 4).length=2 := by unfold Mid at p;omega
    have a := s.step (by omega) nb g l ok (.inr ⟨by unfold Mid at p;omega,by decide,.inl ⟨rfl,cap⟩⟩)
    have c : (after R i 3 4).length=2 := by rcases p with rfl|rfl <;> simp [size,gt]
    refine ⟨3,l,corner hh hb hi (R:=after R i 3) a ?_ ?_ (by omega) (by omega)
      (by omega) ?_ (first.next f i 3) (fun y o => aim (last y o) i 3 (by omega))⟩
    · rcases p with rfl|rfl <;> simp [Twinned,size] <;> omega
    · rcases p with rfl|rfl <;> simp [size,h4]
    · rcases p with rfl|rfl <;> simp [Held,after,play_ne,play_eq,stone_append,h4]
  have l : Legal H (play R i .white) i := by rw [Legal,play_len_self];omega
  have a := s.step (by omega) nb g l ok (.inl ⟨rfl,rfl⟩)
  have tt : Cross (after R i i) := by unfold Cross at *;rw [size,size];split_ifs <;> omega
  have marks : Marks R := by intro y k;unfold Aim;omega
  by_cases high : i=4 ∧ (R 4).length=2
  · obtain ⟨rfl,ht⟩ := high
    refine ⟨4,l,short hh hb hi (R:=after R 4 4) a
      ((aim (last 3 rfl) 4 4 (by omega)) (by simp [size,ht]))
      tt ?_ ?_ ?_ (marks.next (by omega) 4 4) ?_⟩
    all_goals simp [size,h4,ht] <;> omega
  by_cases move : i=3
  · subst i
    refine ⟨3,l,one hh hb hi (R:=after R 3 3) a tt ?_ ?_ (marks.next (by omega) 3 3)⟩
    all_goals simp [size];omega
  refine ⟨i,l,tiny hh hb hi (R:=after R i i) a tt ?_ ?_ ?_ (keep x ..)
    (first.next f i i) (fun y o => aim (last y o) i i (by omega))⟩
  · rcases full with h|h
    · left;rw [size];split <;> first | omega | (subst i;omega)
    · right;rw [size];split <;> first | omega | (subst i;omega)
  all_goals rw [size];split <;> omega
termination_by remaining H R
decreasing_by exact less s.valid g l

end Phase5.Slope
