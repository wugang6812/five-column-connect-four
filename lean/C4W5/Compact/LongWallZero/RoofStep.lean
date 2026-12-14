import C4W5.Compact.LongWallZero.RoofGuard

/-! Transfer the common safety invariant through ordinary covers,
    a cap, or a change of file at the last low pair in file five. -/
namespace Phase5.Roof
open Connect4 (Player)
open Connect4.NarrowBoards C4W5
set_option maxHeartbeats 1250000
variable {b H : Nat} {R : B5} {i j : Fin 5}
open Grid (after)
open Relay

structure Base (H b : Nat) (R : B5) : Prop where
  valid : Valid H R
  turn : toMove R=.white
  now : ¬HasFour H R .white
  mask : Mask b R
  spots : ∀ c y, Exceptional R c y ∨ PotExc H R c y → Spot b c y
  first : (R 0).length%2=0
  tall : 3≤(R 2).length
  wall : Held R 1 (2*b)
  diag : Held R 3 (2*b-2)
  row : Held R 3 (2*b)

lemma Base.white (s : Base H b R) (g : Legal H R i) :
    Mask b (play R i .white) ∧
    ∀ c y, Exceptional (play R i .white) c y → Spot b c y := by
  have h2 := stone_bound _ _ _ s.wall
  have h1 := s.first
  have h3 := s.tall
  have h4 := stone_bound _ _ _ s.row
  have ok : Light b i.val (R i).length := by
    unfold Legal at g
    rcases fin5_cases i with rfl|rfl|rfl|rfl|rfl <;> simp [Light] <;> first | omega | (intro t; rw [t] at h3; contradiction)
  constructor
  · intro c y p
    by_cases eq : c=i
    · subst c;rw [play_eq,stone_append] at p
      split at p
      · exact s.mask _ _ p
      · split at p
        · subst y;exact ok
        · contradiction
    · rw [play_ne _ _ _ _ eq] at p;exact s.mask _ _ p
  · intro c y z
    rcases exceptional_play z with k|⟨rfl,hit,_,low⟩
    · exact s.spots c y (.inl k)
    · exact s.spots c y (.inr ⟨hit,g,low⟩)

lemma Base.step (s : Base H b R) (hb : 3≤b) (nb : ¬HasFour H R .black)
    (g : Legal H R i) (l : Legal H (play R i .white) j)
    (how : i=j ∨ (i≠0 ∧ j≠0 ∧ ((R i).length+1=H ∨ (i=4 ∧ (R i).length+2=2*b)))) :
    Base H b (after R i j) := by
  obtain ⟨m,e⟩ := s.white g
  have quiet := stop hb m e (H:=H) (fun z => nb (hasFour_play_other (by decide) z))
  have f := s.first
  have v := play_valid (p:=.black) (play_valid s.valid g) l
  refine ⟨v,toMove_play_black (toMove_play_white s.turn i) j,
    fun z => quiet (hasFour_play_other (by decide) z), fun _ _ h => m _ _ (old h),
    ?_,?_,le_trans s.tall (grown ..),keep s.wall ..,keep s.diag ..,keep s.row ..⟩
  · intro c y z
    rcases z with k|pot
    · rcases exceptional_play k with k|⟨_,_,bad,_⟩
      · exact e c y k
      · contradiction
    by_cases cj : c=j
    · subst c;exact False.elim (not_exc_top_black pot)
    by_cases ci : c=i
    · subst c
      have ht := pot.2.1
      have hit := pot.1
      rw [size,ite_eq_left rfl,ite_eq_right cj] at ht hit
      rcases how with eq|⟨_,_,cap|⟨rfl,_⟩⟩
      · contradiction
      · omega
      · right;exact ⟨rfl,by omega⟩
    · unfold PotExc after at pot
      rw [play_ne _ _ _ _ cj,play_ne _ _ _ _ ci] at pot
      exact s.spots c y (.inr pot)
  · rcases how with rfl|⟨n,k,_⟩
    · rw [size];split <;> omega
    · rw [size,ite_eq_right (Ne.symm n),ite_eq_right (Ne.symm k)];omega

end Phase5.Roof
