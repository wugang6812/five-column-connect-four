import C4W5.Compact.LongWallZero.RelayStart
import C4W5.Compact.LongWallZero.RelayLanding
import C4W5.Compact.LongWallZero.FirstPhase

/-! A uniform, certificate-free answer to the fifth-file edge of the
    first box whenever the third file has not yet reached the wall. -/
namespace Phase5.Relay
open Connect4 (Player)
open Connect4.NarrowBoards C4W5
set_option maxHeartbeats 1000000
variable {b H k : Nat} {R : B5}

variable {a u v : Nat}

theorem five_three (hh : H%2=0) (hb : 3≤b) (hi : 2*b+2≤H)
    (hv : v+2≤b) (f : Valid H (P a b u v 0 (b-1))) :
    Legal H (play (P a b u v 0 (b-1)) 4 .white) 2 ∧
    Safe H (Landing a b u v 0) := by
  by_cases eq : v+2=b
  · exact immediate hh hb hi eq f
  have range : 4≤4+2*v ∧ 4+2*v+2≤2*b := by omega
  obtain ⟨front,mark⟩ := setup_at (q:=4+2*v) (by omega) (by omega) (by omega) hb hi hv f
  have low : LowRow b (4+2*v) (Landing a b u v 0) := by
    refine ⟨mark,?_,?_,?_,?_,?_⟩
    · simp [Landing,size,P]; omega
    · simp [Landing,size,P]; omega
    · apply keep
      simp [Held,P,wall_b]; omega
    · unfold Held Landing Grid.after
      rw [P,play_ofCols_4,play_ofCols_2]
      simp [stone_append]
    · apply keep
      simp [Held,P,pair_b]; omega
  exact ⟨by simp [Legal,P,play_ofCols_4]; omega,
    start hh hb hi (by omega) range front low (by simp [Landing,size,P])⟩

/-- The still open part of the fifth-column boundary requires a center
    already reaching the high part of the wall. -/
def Remaining (H b : Nat) : Prop :=
  ∀ a u v d e, Box b a d e → Valid H (P a b u v d e) →
    ∀ i, Legal H (P a b u v d e) i → Boundary H b u v d e i →
      (i=4 → d=0 → e+1=b → b≤v+1) → Respond H (P a b u v d e) i

theorem reduce_root (hh : H%2=0) (hb : 3≤b) (hi : 2*b+2≤H)
    (ob : Remaining H b) : Safe H (G b) := by
  apply Phase5.reduce_root hh hb hi
  intro a u v d e box f i g face
  by_cases hard : i=4 → d=0 → e+1=b → b≤v+1
  · exact ob a u v d e box f i g face hard
  have z : i=4 ∧ d=0 ∧ e+1=b ∧ v+1<b := by omega
  obtain ⟨rfl,rfl,hv,l⟩ := z
  have he : e=b-1 := by omega
  subst e
  exact ⟨2,five_three hh hb hi (by omega) f⟩

end Phase5.Relay
