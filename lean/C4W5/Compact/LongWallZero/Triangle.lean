import C4W5.Compact.LongWallZero.ShortFamily
import C4W5.Compact.LongWallZero.FirstFifth
namespace Phase5.Slope.Triangle
open Connect4 (Player)
open Connect4.NarrowBoards C4W5
set_option maxHeartbeats 1800000
variable {a b d e u v m H : Nat} {R : B5} {i j : Fin 5}
open Grid (after)
open Relay


def Track (b d e : Nat) := e<b ∧ (d=0 ∨ e=0 ∨ (2≤d ∧ e=1))

def Remaining (H b : Nat) : Prop :=
  ∀ a u v d e, a≤1 → 3≤d → d<b → v+1<d → e≤1 → Valid H (P a b u v d e) →
    ∀ i, Legal H (P a b u v d e) i →
      ((i=1 ∧ 2*b+2+2*u=H) ∨ (i=4 ∧ e=1)) → Respond H (P a b u v d e) i

theorem line (hh : H%2=0) (hb : 5≤b) (hi : 2*b+2≤H) (ob : Remaining H b)
    {a u v d e : Nat} (dom : Track b d e)
    (f : Valid H (P a b u v d e)) : Safe H (P a b u v d e) := by
  unfold Track at dom
  by_cases tall : b≤d
  · exact (Roof.tall_fourth hh (by omega) hi tall dom.1 f).1
  by_cases left : 2≤a
  · exact Phase5.safe hh (by omega) f (.inl left)
  by_cases center : b≤v+1
  · exact high hh hb hi center (by omega) f
  have bd := fits.mp f
  refine safe_white_reply (turn ..) ⟨4,by simp [Legal,P];omega⟩ ?_
  intro i g
  have step (n : Nat) : wb n ++ [Player.white] ++ [Player.black] = wb (n+1) := by
    rw [wb_succ,List.append_assoc]; rfl
  rcases fin5_cases i with rfl|rfl|rfl|rfl|rfl <;> simp [Legal,P] at g
  · refine ⟨0,by simp [Legal,P,play_ofCols_0]; omega,?_⟩
    rw [P,play_ofCols_0,play_ofCols_0,step]
    change Safe H (P (a+1) b u v d e)
    exact line hh hb hi ob (by unfold Track;omega) (fits.mpr (by omega))
  · by_cases cap : 2*b+2+2*u=H
    · by_cases small : d≤1
      · exact ⟨3,Lower.second_short hh hb hi f cap small (by omega)⟩
      have g : Legal H (P a b u v d e) 1 := by simp [Legal,P];omega
      by_cases two : d=2
      · subst d;exact ⟨3,Stake.sixth hh (by omega) hi f g (.inl ⟨rfl,cap⟩)⟩
      by_cases good : d≤v+1
      · have r := LocalRise.take hh (by omega) (by omega) hi good f g (.inl ⟨rfl,cap,by omega⟩)
        exact ⟨3,r.1,r.2.1⟩
      exact ob _ _ _ _ _ (by omega) (by omega) (by omega) (by omega) (by omega) f 1 g (.inl ⟨rfl,cap⟩)
    refine ⟨1,by simp [Legal,P,play_ofCols_1]; omega,?_⟩
    have up : wall b u ++ [Player.white] ++ [Player.black] = wall b (u+1) := by
      simp [wall,wb_succ]
    rw [P,play_ofCols_1,play_ofCols_1,up]
    change Safe H (P a b (u+1) v d e)
    exact line hh hb hi ob (by unfold Track;omega) (fits.mpr (by omega))
  · refine ⟨2,by simp [Legal,P,play_ofCols_2]; omega,?_⟩
    have up : mid v ++ [Player.white] ++ [Player.black] = mid (v+1) := by
      unfold mid; rw [wb_succ (v+1)]; simp
    rw [P,play_ofCols_2,play_ofCols_2,up]
    change Safe H (P a b u (v+1) d e)
    exact line hh hb hi ob (by unfold Track;omega) (fits.mpr (by omega))
  · by_cases z : d=0 ∧ 1≤e
    · obtain ⟨rfl,lo⟩ := z
      exact ⟨1,Bridge.Short.fourth hh hb hi f lo dom.1⟩
    refine ⟨3,by simp [Legal,P,play_ofCols_3]; omega,?_⟩
    have up : right d ++ [Player.white] ++ [Player.black] = right (d+1) := by
      simp [right,wb_succ]
    rw [P,play_ofCols_3,play_ofCols_3,up]
    change Safe H (P a b u v (d+1) e)
    exact line hh hb hi ob (by unfold Track;omega) (fits.mpr (by omega))
  · by_cases zero : d=0
    · subst d
      by_cases edge : e=b-1
      · subst e;exact ⟨_,(Relay.fifth_edge hh hb hi f).2⟩
      refine ⟨4,by simp [Legal,P,play_ofCols_4];omega,?_⟩
      rw [P,play_ofCols_4,play_ofCols_4,step]
      change Safe H (P a b u v 0 (e+1))
      exact line hh hb hi ob (by unfold Track;omega) (fits.mpr (by omega))
    by_cases empty : e=0
    · subst e
      by_cases good : d≤v+1
      · have r := FirstRise.take hh (by omega) (by omega) hi good f
        exact ⟨3,r.1,r.2.1⟩
      refine ⟨4,by simp [Legal,P,play_ofCols_4];omega,?_⟩
      rw [P,play_ofCols_4,play_ofCols_4,step]
      change Safe H (P a b u v d 1)
      exact line hh hb hi ob (by unfold Track;omega) (fits.mpr (by omega))
    have g : Legal H (P a b u v d e) 4 := by simp [Legal,P];omega
    by_cases two : d=2
    · subst d;exact ⟨3,Stake.sixth hh (by omega) hi f g (.inr ⟨rfl,by omega⟩)⟩
    by_cases good : d≤v+1
    · have r := LocalRise.take hh (by omega) (by omega) hi good f g (.inr ⟨rfl,by omega⟩)
      exact ⟨3,r.1,r.2.1⟩
    exact ob _ _ _ _ _ (by omega) (by omega) (by omega) (by omega) (by omega) f 4 g (.inr ⟨rfl,by omega⟩)
termination_by 5*H - (a+u+v+d+e)
decreasing_by all_goals omega

theorem reduce (hh : H%2=0) (hb : 5≤b) (hi : 2*b+2≤H)
    (ob : Remaining H b) : Safe H (G b) := by
  rw [←root]
  exact line hh hb hi ob (by unfold Track;omega) (fits.mpr (by omega))

end Phase5.Slope.Triangle
