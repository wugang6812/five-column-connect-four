import C4W5.Compact.LongWallZero.SlopeLate
namespace Phase5.Slope
open Connect4 (Player)
open Connect4.NarrowBoards C4W5
set_option maxHeartbeats 1800000
variable {a b d e u v m H : Nat} {R : B5} {i j : Fin 5}
open Grid (after)
open Relay

theorem short (hh : H%2=0) (hb : 5≤b) (hi : 2*b+2≤H)
    {R : B5} (s : Base H b 0 R) (right : Held R 4 3)
    (t : Cross R) (h4 : (R 3).length%2=0) (h5 : (R 4).length%2=0)
    (small : (R 3).length≤6) (marks : Marks R) (lo : (R 4).length+2≤2*b) : Safe H R := by
  by_cases nb : HasFour H R .black
  · exact safeFor_of_blackFour s.now nb
  have f := s.first
  have z : Seal R := .inr right
  refine safe_white_reply s.turn ⟨3,by unfold Legal;omega⟩ ?_
  intro i g
  have len : (R i).length<H := g
  have ok := pins0.guard z i
  by_cases move : i=3 ∧ (R 3).length=6
  · obtain ⟨rfl,h⟩ := move
    exact pivot hh hb hi s (.inl rfl) nb ok g right h marks (by omega)
  by_cases cap : (R i).length+1=H
  · have p : Mid i := by unfold Mid; rcases fin5_cases i with rfl|rfl|rfl|rfl|rfl <;> omega
    obtain ⟨l,v⟩ := cap_rise hh (by omega) hi s nb z t h4 lo (by unfold Aim;omega) g cap p h5
    exact ⟨4,l,v.1⟩
  by_cases edge : i=4 ∧ (R 4).length+2=2*b
  · obtain ⟨rfl,eq⟩ := edge
    obtain ⟨j,p,l,h2,h3⟩ := t.playable hh s.valid g
    refine ⟨j,l,late hh hb hi (R:=after R 4 j)
      (s.step (by omega) nb g l ok (.inr ⟨by decide,by unfold Mid at p;omega,
        .inr ⟨rfl,rfl,eq,le_rfl⟩⟩)) (keep right ..) (h2.trans h3.symm) ?_ ?_ ?_ (marks.next h4 4 j)
        (aim (by unfold Aim;omega) 4 j (by omega))⟩
    all_goals rcases p with rfl|rfl <;> simp [size] <;> omega
  have l : Legal H (play R i .white) i := by rw [Legal,play_len_self];omega
  refine ⟨i,l,short hh hb hi (R:=after R i i)
    (s.step (by omega) nb g l ok (.inl ⟨rfl,rfl⟩)) (keep right ..)
    ?_ ?_ ?_ ?_ (marks.next h4 i i) ?_⟩
  · unfold Cross at *;rw [size,size];split_ifs <;> omega
  all_goals rw [size];split <;> omega
termination_by remaining H R
decreasing_by exact less s.valid g l

end Phase5.Slope
