import C4W5.Compact.LongWallZero.RelayDiagonal
import C4W5.Compact.LongWallZero.TrapGrid

/-! When a right file fills first, reply on the wall. If the wall
    fills first, use file five provided either high target is secured. -/
namespace Phase5.Relay
open Connect4 (Player)
open Connect4.NarrowBoards C4W5
set_option maxHeartbeats 1000000
variable {b H k : Nat} {R : B5}

open Grid (after extend)

structure Front (H b : Nat) (R : B5) : Prop where
  s : Core H b R
  t : Goals b R
  wall : (R 1).length%2=1
  center : (R 2).length%2=0
  left : (R 3).length%2=1
  right : (R 4).length%2=1
  level : 2*b-1 ≤ (R 4).length

def Ready (b : Nat) (R : B5) : Prop :=
  2*b ≤ (R 2).length ∨ 2*b+1 ≤ (R 4).length

def Respond (H : Nat) (R : B5) (i : Fin 5) : Prop :=
  ∃ j, Legal H (play R i .white) j ∧ Safe H (after R i j)

lemma right_cap (hh : H%2=0) (hb : 3≤b) (hi : 2*b+2≤H)
    (p : Front H b R) (sh : (R 2).length < 2*b ∨ (R 3).length+1 < 2*b)
    {i : Fin 5} (g : Legal H R i) (cap : (R i).length+1=H)
    (which : i=3 ∨ i=4) : Legal H (play R i .white) 1 ∧ Safe H (after R i 1) := by
  obtain ⟨s,t,h2,h3,h4,h5,_⟩ := p
  have f := s.valid 1
  have lg : Legal H (play R i .white) 1 := by
    rcases which with rfl|rfl <;> simp [Legal,play_len] <;> omega
  have s' := s.step hh (.inr h4) g lg (.inr ⟨cap,.inl rfl⟩) sh
  have t' := t.advance hb hi h3 (.inr h4) (.inl h5) i 1
  refine ⟨lg,diagonal hh hb hi s' t' ?_ ?_ ?_⟩
  · rcases which with rfl|rfl <;> simp [size] <;> omega
  · rcases which with rfl|rfl <;> simp [size] <;> omega
  · unfold Right
    rcases which with rfl|rfl <;> simp [size] <;> omega

lemma wall_cap (hh : H%2=0) (hb : 3≤b) (hi : 2*b+2≤H)
    (p : Front H b R) (sh : (R 2).length < 2*b ∨ (R 3).length+1 < 2*b)
    (g : Legal H R 1) (cap : (R 1).length+1=H) (rd : Ready b R) :
    Legal H (play R 1 .white) 4 ∧ Safe H (after R 1 4) := by
  obtain ⟨s,t,h2,h3,h4,h5,_⟩ := p
  have f := s.valid 4
  have lg : Legal H (play R 1 .white) 4 := by simp [Legal,play_len]; omega
  have s' := s.step hh (.inr h4) g lg (.inr ⟨cap,.inr (.inl rfl)⟩) sh
  have t' := t.advance hb hi h3 (.inr h4) (.inl h5) 1 4
  unfold Ready at rd
  refine ⟨lg,diagonal hh hb hi s' t' ?_ ?_ ?_⟩
  · simp [size]; omega
  · simp [size]; omega
  · unfold Right; simp [size]; omega

lemma next (hh : H%2=0) (hb : 3≤b) (hi : 2*b+2≤H)
    (p : Front H b R) (sh : (R 2).length < 2*b ∨ (R 3).length+1 < 2*b)
    {i : Fin 5} (g : Legal H R i) (l : Legal H (play R i .white) i) :
    Front H b (after R i i) := by
  obtain ⟨s,t,h2,h3,h4,h5,le⟩ := p
  refine ⟨s.step hh (.inr h4) g l (.inl rfl) sh,t.advance hb hi h3 (.inr h4) (.inl h5) i i,
    ?_,?_,?_,?_,le_trans le (grown ..)⟩
  all_goals rw [size]; split <;> omega

/-- Only the wall cap with file five stationary and the center still low
    is delegated to the caller. The domain includes every ordinary prefix. -/
def Pending (H b : Nat) (R : B5) : Prop :=
  ∀ n, let B := extend R n
       Front H b B → (B 1).length+1=H → (B 2).length<2*b →
       (B 4).length=2*b-1 → Respond H B 1

theorem reduce (hh : H%2=0) (hb : 3≤b) (hi : 2*b+2≤H)
    {R : B5} (p : Front H b R) (ob : Pending H b R) : Safe H R := by
  rcases progress hb hi p.s p.t with done|sh
  · exact done
  have first := p.s.first
  have h2 := p.wall
  have h3 := p.center
  have h5 := p.right
  have lv := p.level
  have f := p.s.valid 1
  apply safe_white_reply p.s.turn ⟨1,by unfold Legal; omega⟩
  intro i g
  have len : (R i).length < H := g
  by_cases cap : (R i).length+1=H
  · by_cases wall : i=1
    · subst i
      by_cases ready : Ready b R
      · exact ⟨4,wall_cap hh hb hi p sh g cap ready⟩
      · have zero : extend R (fun _ => 0) = R := by funext x; simp [extend,wb]
        specialize ob (fun _ => 0)
        rw [zero] at ob
        unfold Ready at ready
        exact ob p cap (by omega) (by omega)
    · have which : i=3 ∨ i=4 := by rcases fin5_cases i with rfl|rfl|rfl|rfl|rfl <;> omega
      exact ⟨1,right_cap hh hb hi p sh g cap which⟩
  · have lg : Legal H (play R i .white) i := by unfold Legal; rw [play_len_self]; omega
    refine ⟨i,lg,reduce hh hb hi (R:=after R i i) (next hh hb hi p sh g lg) ?_⟩
    intro n
    have z : after R i i = extend R (fun j => if j=i then 1 else 0) := by
      funext j
      by_cases eq : j=i
      · subst j; simp [after,play_eq,extend,wb]
      · rw [after,play_ne _ _ _ _ eq,play_ne _ _ _ _ eq]; simp [extend,eq,wb]
    rw [z,Grid.add_grid]
    exact ob _
termination_by remaining H R
decreasing_by exact less p.s.valid g lg

theorem ready_safe (hh : H%2=0) (hb : 3≤b) (hi : 2*b+2≤H)
    (p : Front H b R) (rd : Ready b R) : Safe H R := by
  apply reduce hh hb hi p
  intro n B _ _ h l
  unfold Ready at rd
  simp [B,extend] at h l
  omega

end Phase5.Relay
