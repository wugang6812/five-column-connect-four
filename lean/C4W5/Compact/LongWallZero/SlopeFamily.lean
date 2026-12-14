import C4W5.Compact.LongWallZero.SlopeMiddle

/-! The middle cap, fourth-file and fifth-file results as one remaining
    obligation on the original board. The root theorem is conditional. -/
namespace Phase5.Slope
open Connect4 (Player)
open Connect4.NarrowBoards C4W5
set_option maxHeartbeats 1800000
variable {a b d e u v m H : Nat} {R : B5} {i j : Fin 5}
open Grid (after)
open Relay

theorem one_band (hh : H%2=0) (hb : 5≤b) (hi : 2*b+2≤H)
    (high : b≤v+1) (lo : 1≤e) (up : e<b) (f : Valid H (P a b u v 1 e)) :
    Safe H (P a b u v 1 e) := by
  refine corner hh hb hi (root_base high f) ?_ rfl ?_ ?_ ?_ ?_ ?_ ?_
  · simp [Twinned,P]
  · simp [P]
  · simp [P];omega
  · simp [P];omega
  · simp [Held,P,right_b]
  · intro t o;simp [Aim,Held,P,pair_b,o]
  · intro t o;simp [Aim,Held,P,pair_b,o]

def Remaining (H b : Nat) : Prop :=
  ∀ a u v d e, Box b a d e → d<b → Valid H (P a b u v d e) →
    ∀ i, Legal H (P a b u v d e) i →
      ((i=1 ∧ 2*b+2+2*u=H ∧ v+1<b) ∨
       (i=3 ∧ d=0 ∧ 2≤e ∧ v+1<b) ∨
       (i=4 ∧ 1≤d ∧ e=1 ∧ v+1<b)) →
      Respond H (P a b u v d e) i

theorem three_left (hh : H%2=0) (hb : 5≤b) (hi : 2*b+2≤H)
    (ob : Remaining H b) : Safe H (G b) := by
  apply Roof.four_left hh hb hi
  intro a u v d e dom hd f i g gate
  have bound : e<b := by unfold Box at dom;omega
  have task := ob a u v d e dom hd f i g
  rcases gate with ⟨rfl,cap⟩|⟨rfl,cap⟩|⟨rfl,rfl,low⟩|⟨rfl,pos,rfl⟩
  · by_cases high : b≤v+1
    · exact cap_middle hh hb hi dom hd high f g (.inl rfl) (by simp [P];omega)
    exact task (by omega)
  · exact third_resolved hh hb hi dom hd f cap
  · by_cases high : b≤v+1
    · obtain ⟨l,w⟩ := rise_four hh hb hi high f low bound
      exact ⟨4,l,w.1⟩
    exact task (by omega)
  · by_cases high : b≤v+1
    · by_cases large : 1<d
      · obtain ⟨l,w⟩ := rise_five hh hb hi hd high f large
        exact ⟨3,l,w.1⟩
      have one : d=1 := by omega
      subst d
      have bd := fits.mp f
      refine ⟨4,by simp [Legal,P,play_ofCols_4];omega,?_⟩
      rw [after,P,play_ofCols_4,play_ofCols_4]
      change Safe H (P a b u v 1 2)
      exact one_band hh hb hi high (by omega) (by omega) (fits.mpr (by omega))
    exact task (by omega)

end Phase5.Slope
