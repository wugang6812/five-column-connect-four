import C4W5.Compact.LongWallZero.RelayRow

/-! The diagonal 2b+1,2b,2b-1,2b-2 has two pending cells.
    If White caps the last right file first, Black plays three and
    changes the target to the horizontal four. -/
namespace Phase5.Relay
open Connect4 (Player)
open Connect4.NarrowBoards C4W5
set_option maxHeartbeats 1000000
variable {b H k : Nat} {R : B5}

open Grid (after)

def Right (H b : Nat) (R : B5) : Prop :=
  ((R 3).length=H ∧ (R 4).length%2=1) ∨
  ((R 3).length%2=1 ∧ (R 4).length%2=0 ∧
    (2*b+1 ≤ (R 4).length ∨ 2*b ≤ (R 2).length))

structure Goals (b : Nat) (R : B5) : Prop where
  x : Aim R 2 (2*b-1)
  y : Aim R 3 (2*b-2)
  z : Held R 4 (2*b-3)
  y' : Aim R 3 (2*b)
  z' : (R 2).length<2*b → Aim R 4 (2*b)

lemma Goals.advance (hb : 3≤b) (hi : 2*b+2≤H) (t : Goals b R)
    (h3 : (R 2).length%2=0) (h4 : (R 3).length=H ∨ (R 3).length%2=1)
    (h5 : (R 4).length%2=1 ∨ (2*b+1≤(R 4).length ∨ 2*b≤(R 2).length)) (i j) :
    Goals b (after R i j) :=
  ⟨aim t.x i j (by omega),aim t.y i j (by omega),keep t.z i j,
    aim t.y' i j (by omega),fun small => by
      have := grown R i j 2
      exact aim (t.z' (by omega)) i j (by omega)⟩

lemma progress (hb : 3≤b) (hi : 2*b+2≤H) (s : Core H b R) (t : Goals b R) :
    Safe H R ∨ ((R 2).length < 2*b ∨ (R 3).length+1 < 2*b) := by
  by_cases q : 2*b-1 < (R 2).length ∧ 2*b-2 < (R 3).length
  · exact .inl (diag s hi hb (t.x q.1) (t.y q.2) t.z)
  · right; omega

theorem diagonal (hh : H%2=0) (hb : 3≤b) (hi : 2*b+2≤H)
    {R : B5} (s : Core H b R) (t : Goals b R)
    (h2 : (R 1).length%2=0) (h3 : (R 2).length%2=0)
    (side : Right H b R) : Safe H R := by
  rcases progress hb hi s t with done|sh
  · exact done
  have first := s.first
  have side' := side
  unfold Right at side'
  have fourth : (R 3).length=H ∨ (R 3).length%2=1 := by omega
  have fifth : (R 4).length%2=1 ∨ (2*b+1≤(R 4).length ∨ 2*b≤(R 2).length) := by omega
  have f4 := s.valid 3
  have f5 := s.valid 4
  have openFile : ∃ i, Legal H R i := by
    rcases side' with t|t
    · exact ⟨4,by unfold Legal; omega⟩
    · exact ⟨3,by unfold Legal; omega⟩
  apply safe_white_reply s.turn openFile
  intro i g
  have len : (R i).length < H := g
  by_cases cap : (R i).length+1=H
  · have which : i=3 ∨ i=4 := by
      rcases fin5_cases i with rfl|rfl|rfl|rfl|rfl <;> omega
    have short : (R 2).length+1 < 2*b := by
      rcases which with rfl|rfl <;> omega
    have lg : Legal H (play R i .white) 2 := by
      unfold Legal; rw [play_len]; split <;> omega
    have s' := s.step hh fourth g lg (.inr ⟨cap,.inr (.inr rfl)⟩) sh
    have t' := t.advance hb hi h3 fourth fifth i 2
    have f : (after R i 2 3).length=H := by
      rcases which with rfl|rfl <;> simp [size] <;> omega
    have g5 : (after R i 2 4).length%2=0 ∧ 2*b+1≤(after R i 2 4).length := by
      rcases which with rfl|rfl <;> simp [size] <;> omega
    refine ⟨2,lg,horizontal hh hi (R:=after R i 2) s' ?_ ?_ f g5.1 ?_ (t'.y' (by omega)) (t'.z' (by rcases which with rfl|rfl <;> simp [size] <;> omega) (by omega))⟩
    · rcases which with rfl|rfl <;> simp [size] <;> omega
    · rcases which with rfl|rfl <;> simp [size] <;> omega
    · unfold Aim
      rcases which with rfl|rfl <;> simp [size] <;> omega
  · have lg : Legal H (play R i .white) i := by unfold Legal; rw [play_len_self]; omega
    refine ⟨i,lg,diagonal hh hb hi (R:=after R i i) (s.step hh fourth g lg (.inl rfl) sh)
      (t.advance hb hi h3 fourth fifth i i) ?_ ?_ ?_⟩
    · rw [size]; split <;> omega
    · rw [size]; split <;> omega
    · unfold Right
      rcases fin5_cases i with rfl|rfl|rfl|rfl|rfl <;> simp [size] <;> omega
termination_by remaining H R
decreasing_by exact less s.valid g lg

end Phase5.Relay
