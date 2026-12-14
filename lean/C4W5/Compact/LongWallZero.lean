import C4W5.Compact.LongWallZero.EarlySwap

/-!
# Zero-Table Analytic Closure for All Long-Wall Roots `G b` (`b ≥ 5`)

Replaces both sharded projection-table subsystems from `v1.2.0–v1.3.4`:
- `SG5Zero` (`g5_tight`, `g5_mid`: 60 projection shards / 77 modules)
- `SGZZero` (`g5_wide`: 77 projection shards / 89 modules)

with a single **0-shard, 0-table** pure analytic proof (`Phase5.PreUCap.from_G`):
for every even height `H ≥ 2 * b + 2` and every `b ≥ 5`, `Safe H (G b)` holds via
the mobile-`Y` early-swap shield (`intercept`), pre-cap defensive cone (`safe_cone`),
and triangle track lift (`safe_track`).
-/

namespace Phase5.PreUCap
open Connect4 (Player)
open Connect4.NarrowBoards C4W5 Relay Slope Grid
set_option maxHeartbeats 3800000
variable {a b u v d e H : Nat}

/-- A mobile `Y` exception at height `2e + 1`. The two sloping lines hit
    `X` at `2e` and `2e + 2`. The flat line hits the black wall at `2e + 1`. -/
theorem intercept (hh : H%2=0) (hb : 5≤b) (hi : 2*b+2≤H)
    (hd : 2≤d) (he : e+3≤b) (lead : e<d) (f : Valid H (P a b u v d e)) :
    let R := P a b u v d e
    (Legal H R 4 ∧ Legal H (play R 4 .white) 1 ∧
      WinFor H .black (remaining H (after R 4 1)) (after R 4 1)) ∧
    ((R 1).length+1=H → Legal H (play R 1 .white) 4 ∧
      WinFor H .black (remaining H (after R 1 4)) (after R 1 4)) := by
  have g : Legal H (P a b u v d e) 4 := by simp [Legal,P];omega
  obtain ⟨l,w⟩ := Shield.early_swap (j:=1) hh hb hi hd he lead f g (.inr ⟨rfl,rfl⟩)
  refine ⟨⟨g,l,w.2 _ le_rfl⟩,?_⟩
  intro cap
  simp [P] at cap
  have h : Legal H (P a b u v d e) 1 := by simp [Legal,P];omega
  obtain ⟨m,z⟩ := Shield.early_swap (j:=4) hh hb hi hd he lead f h (.inl ⟨rfl,rfl,by omega⟩)
  exact ⟨m,z.2 _ le_rfl⟩

/-- A full pre-cap cone. Advance `X` and `U` normally until a trigger.
    In particular at `b = 5, d = 3, e = 2` this covers `A = 0, 2` and every legal `C`.
    Other attacks need no enumeration of heights. -/
theorem safe_cone (hh : H%2=0) (hb : 5≤b) (hi : 2*b+2≤H)
    {a u v d e : Nat} (hd : 2≤d) (he : e+3≤b) (lead : e<d)
    (f : Valid H (P a b u v d e)) : Safe H (P a b u v d e) := by
  by_cases tall : b≤d
  · exact (Roof.tall_fourth hh (by omega) hi tall (by omega) f).1
  by_cases center : b≤v+1
  · exact Slope.high hh hb hi center (by omega) f
  by_cases large : 2≤a
  · exact Phase5.safe hh (by omega) f (.inl large)
  have bd := fits.mp f
  refine safe_white_reply (turn ..) ⟨4,by simp [Legal,P];omega⟩ ?_
  intro i g
  rcases fin5_cases i with rfl|rfl|rfl|rfl|rfl
  · refine ⟨0,by simp [Legal,P,play_ofCols_0];omega,?_⟩
    have step : wb a ++ [Player.white] ++ [Player.black] = wb (a+1) := by
      rw [wb_succ,List.append_assoc];rfl
    rw [P,play_ofCols_0,play_ofCols_0,step]
    change Safe H (P (a+1) b u v d e)
    exact safe_cone hh hb hi hd he lead (fits.mpr (by omega))
  · by_cases cap : 2*b+2+2*u=H
    · obtain ⟨l,w⟩ := Shield.early_swap (j:=4) hh hb hi hd he lead f g (.inl ⟨rfl,rfl,cap⟩)
      exact ⟨4,l,w.1⟩
    refine ⟨1,by simp [Legal,P,play_ofCols_1];omega,?_⟩
    have step : wall b u ++ [Player.white] ++ [Player.black] = wall b (u+1) := by
      simp [wall,wb_succ]
    rw [P,play_ofCols_1,play_ofCols_1,step]
    change Safe H (P a b (u+1) v d e)
    exact safe_cone hh hb hi hd he lead (fits.mpr (by omega))
  · refine ⟨2,by simp [Legal,P,play_ofCols_2];omega,?_⟩
    have step : mid v ++ [Player.white] ++ [Player.black] = mid (v+1) := by
      unfold mid;rw [wb_succ (v+1)];simp
    rw [P,play_ofCols_2,play_ofCols_2,step]
    change Safe H (P a b u (v+1) d e)
    exact safe_cone hh hb hi hd he lead (fits.mpr (by omega))
  · refine ⟨3,by simp [Legal,P,play_ofCols_3];omega,?_⟩
    have step : right d ++ [Player.white] ++ [Player.black] = right (d+1) := by
      simp [right,wb_succ]
    rw [P,play_ofCols_3,play_ofCols_3,step]
    change Safe H (P a b u v (d+1) e)
    exact safe_cone hh hb hi (by omega) he (by omega) (fits.mpr (by omega))
  · obtain ⟨l,w⟩ := Shield.early_swap (j:=1) hh hb hi hd he lead f g (.inr ⟨rfl,rfl⟩)
    exact ⟨1,l,w.1⟩
termination_by 5*H-(a+u+v+d+e)
decreasing_by all_goals omega

/-- The thin track lifts into the mobile-`Y` pre-cap shield guard. -/
theorem safe_track (hh : H%2=0) (hb : 5≤b) (hi : 2*b+2≤H)
    (f : Valid H (P a b u v d e))
    (s : Triangle.Track b d e ∨ (2≤d ∧ e+3≤b ∧ e<d)) : Safe H (P a b u v d e) := by
  rcases s with tr|⟨hd,he,l⟩
  · apply Triangle.line hh hb hi _ tr f
    intro a u v d e _ hd _ _ he f i g gate
    rcases gate with ⟨rfl,cap⟩|⟨rfl,_⟩
    · have r := Shield.early_swap (j:=4) hh hb hi (by omega) (by omega) (by omega)
        f g (.inl ⟨rfl,rfl,cap⟩)
      exact ⟨4,r.1,r.2.1⟩
    · have r := Shield.early_swap (j:=1) hh hb hi (by omega) (by omega) (by omega)
        f g (.inr ⟨rfl,rfl⟩)
      exact ⟨1,r.1,r.2.1⟩
  exact safe_cone hh hb hi hd he l f

/-- The `G b` entry needs neither a pre-existing `A` anchor nor a
    fifth-file landing with `X ≥ 7`. -/
theorem from_G (hh : H%2=0) (hb : 5≤b) (hi : 2*b+2≤H) : Safe H (G b) :=
  safe_track (a:=0) (u:=0) (v:=0) (d:=0) (e:=0) hh hb hi (fits.mpr (by omega))
    (.inl (by unfold Triangle.Track;omega))

end Phase5.PreUCap

namespace C4W5.Compact.LongWallZero
open C4W5

/-- Unified zero-table analytic safety for all long-wall roots `G b` (`b ≥ 5`, even `H ≥ 2*b + 2`). -/
theorem from_G {H b : Nat} (hh : H % 2 = 0) (hb : 5 ≤ b) (hi : 2 * b + 2 ≤ H) :
    Safe H (G b) :=
  Phase5.PreUCap.from_G hh hb hi

/-- Drop-in analytic replacement for `SG5Zero.g5_tight`. -/
theorem g5_tight : ∀ b : Nat, 5 ≤ b → Safe (2 * b + 2) (G b) :=
  fun b hb => from_G (by omega) hb (by omega)

/-- Drop-in analytic replacement for `SG5Zero.g5_mid`. -/
theorem g5_mid : ∀ b : Nat, 5 ≤ b → Safe (2 * b + 4) (G b) :=
  fun b hb => from_G (by omega) hb (by omega)

/-- Drop-in analytic replacement for `SGZZero.g5_wide`. -/
theorem g5_wide : ∀ m b : Nat, 5 ≤ b → b + 3 ≤ m → Safe (2 * m) (G b) :=
  fun m b hb hm => from_G (by omega) hb (by omega)

#print axioms from_G
#print axioms g5_tight
#print axioms g5_mid
#print axioms g5_wide
end C4W5.Compact.LongWallZero
