import C4W5.Compact.LongWallZero.SlopeFamily

/-! No bounded height or decision table. A second cap or an advance
    on either wing always has a reply once the center reaches row 2b+1. -/
namespace Phase5.Slope
open Connect4 (Player)
open Connect4.NarrowBoards C4W5
set_option maxHeartbeats 1800000
variable {a b d e u v m H : Nat} {R : B5} {i j : Fin 5}
open Grid (after)
open Relay

theorem high (hh : H%2=0) (hb : 5≤b) (hi : 2*b+2≤H)
    {a u v d e : Nat} (center : b≤v+1) (dom : e<b ∧ (d≤1 ∨ e<d))
    (f : Valid H (P a b u v d e)) : Safe H (P a b u v d e) := by
  by_cases tall : b≤d
  · exact (Roof.tall_fourth hh (by omega) hi tall dom.1 f).1
  by_cases band : d=1 ∧ 1≤e
  · obtain ⟨rfl,lo⟩ := band
    exact one_band hh hb hi center lo dom.1 f
  have bd := fits.mp f
  refine safe_white_reply (turn ..) ⟨4,by simp [Legal,P];omega⟩ ?_
  intro i g
  have len : (P a b u v d e i).length<H := g
  by_cases cap : (P a b u v d e i).length+1=H
  · have mid : Mid i := by
      rcases fin5_cases i with rfl|rfl|rfl|rfl|rfl <;> simp [P] at cap <;> unfold Mid <;> omega
    exact cap_range hh hb hi dom (by omega) center f g mid cap
  have step (n : Nat) : wb n ++ [Player.white] ++ [Player.black] = wb (n+1) := by
    rw [wb_succ,List.append_assoc]; rfl
  rcases fin5_cases i with rfl|rfl|rfl|rfl|rfl <;> simp [P] at len cap
  · refine ⟨0,by simp [Legal,P,play_ofCols_0]; omega,?_⟩
    rw [P,play_ofCols_0,play_ofCols_0,step]
    change Safe H (P (a+1) b u v d e)
    exact high hh hb hi center dom (fits.mpr (by omega))
  · refine ⟨1,by simp [Legal,P,play_ofCols_1]; omega,?_⟩
    have up : wall b u ++ [Player.white] ++ [Player.black] = wall b (u+1) := by
      simp [wall,wb_succ]
    rw [P,play_ofCols_1,play_ofCols_1,up]
    change Safe H (P a b (u+1) v d e)
    exact high hh hb hi center dom (fits.mpr (by omega))
  · refine ⟨2,by simp [Legal,P,play_ofCols_2]; omega,?_⟩
    have up : mid v ++ [Player.white] ++ [Player.black] = mid (v+1) := by
      unfold mid; rw [wb_succ (v+1)]; simp
    rw [P,play_ofCols_2,play_ofCols_2,up]
    change Safe H (P a b u (v+1) d e)
    exact high hh hb hi (by omega) dom (fits.mpr (by omega))
  · by_cases cross : d=0 ∧ 2≤e
    · obtain ⟨rfl,lo⟩ := cross
      obtain ⟨l,w⟩ := rise_four hh hb hi center f lo dom.1
      exact ⟨4,l,w.1⟩
    refine ⟨3,by simp [Legal,P,play_ofCols_3]; omega,?_⟩
    have up : right d ++ [Player.white] ++ [Player.black] = right (d+1) := by
      simp [right,wb_succ]
    rw [P,play_ofCols_3,play_ofCols_3,up]
    change Safe H (P a b u v (d+1) e)
    exact high hh hb hi center (by omega) (fits.mpr (by omega))
  · by_cases cross : e<d
    · obtain ⟨l,w⟩ := rise_five hh hb hi (by omega) center f cross
      exact ⟨3,l,w.1⟩
    have zero : d=0 := by omega
    subst d
    by_cases edge : e=b-1
    · subst e
      exact ⟨3,five_four hh hb hi center f⟩
    refine ⟨4,by simp [Legal,P,play_ofCols_4]; omega,?_⟩
    rw [P,play_ofCols_4,play_ofCols_4,step]
    change Safe H (P a b u v 0 (e+1))
    exact high hh hb hi center (by omega) (fits.mpr (by omega))
termination_by 5*H - (a+u+v+d+e)
decreasing_by all_goals omega

end Phase5.Slope
