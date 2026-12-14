import C4W5.Compact.LongWallZero.RoofHigh
import C4W5.Compact.LongWallZero.FifthEdge

/-! An unconditional exit for all d≥b, e<b. This removes every
    dependence on tall fourth files from the six boundary obligations. -/
namespace Phase5.Roof
open Connect4 (Player)
open Connect4.NarrowBoards C4W5
set_option maxHeartbeats 1250000
variable {b H : Nat} {R : B5} {i j : Fin 5}
open Grid (after)
open Relay

theorem tall_fourth (hh : H%2=0) (hb : 3≤b) (hi : 2*b+2≤H)
    {a u v d e : Nat} (hd : b≤d) (le : e<b) (f : Valid H (P a b u v d e)) :
    Victory H (P a b u v d e) := by
  have bd := fits.mp f
  refine victory_reply f (turn ..) ⟨4,by simp [Legal,P];omega⟩ ?_
  intro i h
  have step (n : Nat) : wb n ++ [Player.white] ++ [Player.black] = wb (n+1) := by
    rw [wb_succ,List.append_assoc]; rfl
  rcases fin5_cases i with rfl|rfl|rfl|rfl|rfl <;> simp [Legal,P] at h
  · refine ⟨0,by simp [Legal,P,play_ofCols_0]; omega,?_⟩
    rw [P,play_ofCols_0,play_ofCols_0,step]
    change Victory H (P (a+1) b u v d e)
    exact tall_fourth hh hb hi hd le (fits.mpr (by omega))
  · by_cases cap : 2*b+2+2*u=H
    · exact ⟨3,cap_two hb hi cap hd le f⟩
    refine ⟨1,by simp [Legal,P,play_ofCols_1]; omega,?_⟩
    have up : wall b u ++ [Player.white] ++ [Player.black] = wall b (u+1) := by
      simp [wall,wb_succ]
    rw [P,play_ofCols_1,play_ofCols_1,up]
    change Victory H (P a b (u+1) v d e)
    exact tall_fourth hh hb hi hd le (fits.mpr (by omega))
  · by_cases cap : 4+2*v=H
    · exact ⟨1,cap_three hb hi cap hd le f⟩
    refine ⟨2,by simp [Legal,P,play_ofCols_2]; omega,?_⟩
    have up : mid v ++ [Player.white] ++ [Player.black] = mid (v+1) := by
      unfold mid; rw [wb_succ (v+1)]; simp
    rw [P,play_ofCols_2,play_ofCols_2,up]
    change Victory H (P a b u (v+1) d e)
    exact tall_fourth hh hb hi hd le (fits.mpr (by omega))
  · by_cases cap : 2+2*d=H
    · exact ⟨1,cap_four hb hi cap le f⟩
    refine ⟨3,by simp [Legal,P,play_ofCols_3]; omega,?_⟩
    have up : right d ++ [Player.white] ++ [Player.black] = right (d+1) := by
      simp [right,wb_succ]
    rw [P,play_ofCols_3,play_ofCols_3,up]
    change Victory H (P a b u v (d+1) e)
    exact tall_fourth hh hb hi (by omega) le (fits.mpr (by omega))
  · by_cases eq : e+1=b
    · exact ⟨2,cross_fifth hh hb hi hd eq f⟩
    refine ⟨4,by simp [Legal,P,play_ofCols_4]; omega,?_⟩
    rw [P,play_ofCols_4,play_ofCols_4,step]
    change Victory H (P a b u v d (e+1))
    exact tall_fourth hh hb hi hd (by omega) (fits.mpr (by omega))
termination_by 5*H - (a+u+v+d+e)
decreasing_by all_goals omega

def OpenFaces (H b : Nat) : Prop :=
  ∀ a u v d e, Box b a d e → d<b → Valid H (P a b u v d e) →
    ∀ i, Legal H (P a b u v d e) i →
      ((i=1 ∧ 2*b+2+2*u=H) ∨ (i=2 ∧ 4+2*v=H) ∨
       (i=3 ∧ d=0 ∧ 2≤e) ∨ (i=4 ∧ 1≤d ∧ e=1)) →
      Respond H (P a b u v d e) i

theorem four_left (hh : H%2=0) (hb : 5≤b) (hi : 2*b+2≤H)
    (ob : OpenFaces H b) : Safe H (G b) := by
  apply five_left hh hb hi
  intro a u v d e dom f i l gate
  have le : e<b := by unfold Box at dom;omega
  by_cases h : d<b
  · exact ob _ _ _ _ _ dom h f i l (by omega)
  have hd : b≤d := by omega
  rcases gate with ⟨rfl,cap⟩|⟨rfl,cap⟩|⟨rfl,cap⟩|grow|⟨rfl,_,rfl⟩
  · exact ⟨3,(cap_two (by omega) hi cap hd le f).1,(cap_two (by omega) hi cap hd le f).2.1⟩
  · exact ⟨1,(cap_three (by omega) hi cap hd le f).1,(cap_three (by omega) hi cap hd le f).2.1⟩
  · exact ⟨1,(cap_four (by omega) hi cap le f).1,(cap_four (by omega) hi cap le f).2.1⟩
  · omega
  · have bd := fits.mp f
    refine ⟨4,by simp [Legal,P,play_ofCols_4];omega,?_⟩
    rw [after,P,play_ofCols_4,play_ofCols_4]
    change Safe H (P a b u v d 2)
    exact (tall_fourth hh (by omega) hi hd (by omega) (fits.mpr (by omega))).1

end Phase5.Roof
