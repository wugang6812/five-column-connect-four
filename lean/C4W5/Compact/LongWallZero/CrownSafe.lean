import C4W5.Compact.LongWallZero.CrownGate
namespace Phase5.Relay
open Connect4 (Player)
open Connect4.NarrowBoards C4W5
set_option maxHeartbeats 1250000
variable {b H : Nat} {R : B5} {i j : Fin 5}
open Grid (after)

theorem high_safe (hh : H%2=0) (hb : 5≤b) (hi : 2*b+2≤H) {R : B5}
    (p : Crown H b R) : Safe H R := by
  have small := p.small
  have lag := p.lag
  have v5 := p.s.valid 4
  have odd := p.h5
  have even := p.s.first
  refine safe_white_reply p.s.turn ⟨3,by unfold Legal;omega⟩ ?_
  intro i g
  by_cases win : i≠0 ∧ (R 3).length=(R 0).length+4
  · exact ⟨0,p.punish hb hi g win.1 win.2⟩
  by_cases claim : i=3 ∧ 4≤(R 0).length
  · obtain ⟨rfl,high⟩ := claim
    have l : Legal H (play R 3 .white) 4 := by simp [Legal,play_len];omega
    exact ⟨4,l,switch_claim hh hb hi p.s p.a p.e p.m p.right (p.first (by omega)) small p.h4 g l⟩
  have allow : i=3 → (R 0).length<4 ∧ (R 3).length<(R 0).length+4 := by rintro rfl;omega
  have len : (R i).length<H := g
  by_cases last : i=4 ∧ (R i).length+1=H
  · obtain ⟨rfl,cap⟩ := last
    exact ⟨3,p.last_cap hh hb hi g cap⟩
  obtain ⟨j,l,sel⟩ : ∃ j, Legal H (play R i .white) j ∧ (i=j ∨ ((R i).length+1=H ∧ Twins i j)) := by
    by_cases cap : (R i).length+1=H
    · have which : i=1 ∨ i=2 := by rcases fin5_cases i with rfl|rfl|rfl|rfl|rfl <;> omega
      obtain ⟨j,l,t⟩ := twin_cap hh p.s.valid p.tie cap which
      exact ⟨j,l,.inr ⟨cap,t⟩⟩
    · exact ⟨i,by unfold Legal;rw [play_len_self];omega,.inl rfl⟩
  exact ⟨j,l,high_safe hh hb hi (R:=after R i j) (p.next hb g l sel allow)⟩
termination_by remaining H R
decreasing_by exact less p.s.valid g l

end Phase5.Relay
