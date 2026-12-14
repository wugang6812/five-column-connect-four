import C4W5.Compact.LongWallZero.CoverForce

/-! Six boundary obligations for the conjectured first phase. These obligations
    are hypotheses, not consequences of the finite controller. -/
namespace Phase5
open Connect4 (Player)
open Connect4.NarrowBoards C4W5
set_option maxHeartbeats 750000
variable {a b u v d e H : Nat}

def Box (b a d e : Nat) : Prop := a≤1 ∧ ((d=0 ∧ e<b) ∨ e≤1)

def Boundary (H b u v d e : Nat) (i : Fin 5) : Prop :=
  (i=1 ∧ 2*b+2+2*u=H) ∨ (i=2 ∧ 4+2*v=H) ∨ (i=3 ∧ 2+2*d=H) ∨
  (i=3 ∧ d=0 ∧ 2≤e) ∨ (i=4 ∧ d=0 ∧ e+1=b) ∨ (i=4 ∧ 1≤d ∧ e=1)

def Faces (H b : Nat) : Prop :=
  ∀ a u v d e, Box b a d e → Valid H (P a b u v d e) →
    ∀ i, Legal H (P a b u v d e) i → Boundary H b u v d e i →
      ∃ j, Legal H (play (P a b u v d e) i .white) j ∧
        Safe H (play (play (P a b u v d e) i .white) j .black)

theorem forced_in_box (hh : H%2=0) (hb : 3≤b) (f : Valid H (P 1 b u v d e))
    (dom : Box b 1 d e) (j : Fin 5) :
    (Legal H (ask b u v d e) j ∧ Safe H (reply b u v d e j)) ↔ j=0 := by
  unfold Box at dom
  exact only hh (by omega) f (by omega) j

theorem reduce_box (hh : H%2=0) (hb : 3≤b) (ob : Faces H b)
    {a u v d e : Nat} (dom : Box b a d e) (f : Valid H (P a b u v d e)) :
    Safe H (P a b u v d e) := by
  have bd := fits.mp f
  unfold Box at dom
  refine safe_white_reply (turn ..) ⟨0,by simp [Legal,P]; omega⟩ ?_
  intro i h
  by_cases gate : Boundary H b u v d e i
  · exact ob a u v d e dom f i h gate
  have step (n : Nat) : wb n ++ [Player.white] ++ [Player.black] = wb (n+1) := by
    rw [wb_succ,List.append_assoc]; rfl
  rcases fin5_cases i with rfl|rfl|rfl|rfl|rfl <;>
    simp [Legal,P,Boundary] at h gate
  · refine ⟨0,by simp [Legal,P,play_ofCols_0]; omega,?_⟩
    rw [P,play_ofCols_0,play_ofCols_0,step]
    change Safe H (P (a+1) b u v d e)
    by_cases big : 2≤a+1
    · exact safe hh (by omega) (fits.mpr (by omega)) (.inl big)
    · exact reduce_box hh hb ob (by unfold Box; omega) (fits.mpr (by omega))
  · refine ⟨1,by simp [Legal,P,play_ofCols_1]; omega,?_⟩
    have up : wall b u ++ [Player.white] ++ [Player.black] = wall b (u+1) := by
      simp [wall,wb_succ]
    rw [P,play_ofCols_1,play_ofCols_1,up]
    change Safe H (P a b (u+1) v d e)
    exact reduce_box hh hb ob dom (fits.mpr (by omega))
  · refine ⟨2,by simp [Legal,P,play_ofCols_2]; omega,?_⟩
    have up : mid v ++ [Player.white] ++ [Player.black] = mid (v+1) := by
      unfold mid; rw [wb_succ (v+1)]; simp
    rw [P,play_ofCols_2,play_ofCols_2,up]
    change Safe H (P a b u (v+1) d e)
    exact reduce_box hh hb ob dom (fits.mpr (by omega))
  · refine ⟨3,by simp [Legal,P,play_ofCols_3]; omega,?_⟩
    have up : right d ++ [Player.white] ++ [Player.black] = right (d+1) := by
      simp [right,wb_succ]
    rw [P,play_ofCols_3,play_ofCols_3,up]
    change Safe H (P a b u v (d+1) e)
    exact reduce_box hh hb ob (by unfold Box; omega) (fits.mpr (by omega))
  · refine ⟨4,by simp [Legal,P,play_ofCols_4]; omega,?_⟩
    rw [P,play_ofCols_4,play_ofCols_4,step]
    change Safe H (P a b u v d (e+1))
    exact reduce_box hh hb ob (by unfold Box; omega) (fits.mpr (by omega))
termination_by 5*H - (a+u+v+d+e)
decreasing_by all_goals omega

theorem reduce_root (hh : H%2=0) (hb : 3≤b) (height : 2*b+2≤H) (ob : Faces H b) :
    Safe H (G b) := by
  rw [←root]
  exact reduce_box hh hb ob (by unfold Box; omega) (fits.mpr (by omega))

end Phase5
