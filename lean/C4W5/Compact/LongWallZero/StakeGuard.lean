import C4W5.Compact.LongWallZero.LowerClaim

/-! One diagonal wins on the first file if the center caps while the
    first file is short. Only the bottom six rows are used. -/
namespace Phase5.Slope.Stake
open Connect4 (Player)
open Connect4.NarrowBoards C4W5
set_option maxHeartbeats 1800000
variable {a b d e u v m H : Nat} {R : B5} {i j : Fin 5}
open Grid (after)
open Relay


structure Guard (H : Nat) (R : B5) : Prop where
  valid : Valid H R
  turn : toMove R=.white
  now : ¬HasFour H R .white
  first : (R 0).length≠3
  third : (R 2).length%2=1 ∨ (R 2).length=H
  ht : 3≤(R 2).length
  left : Aim R 0 3
  wall : ∀ y, y<6 → y%2=1 → Held R 1 y
  center : ∀ y, y%2=0 → Aim R 2 y
  lo : Held R 3 2
  mid : Held R 3 4
  hi : Held R 3 5
  spots : ∀ c y, Exceptional R c y ∨ PotExc H R c y → Spot 2 c y

lemma Guard.white (s : Guard H R) (nb : ¬HasFour H R .black)
    (g : Legal H R i) : ¬HasFour H (play R i .white) .white := by
  have f := s.first
  have c3 := s.third
  have len : (R i).length<H := g
  have mask : Mask 3 2 (play R i .white) := by
    intro c y h
    have l := stone_bound _ _ _ h
    have bad : Held R c y → False := by
      intro a
      have z : Held (play R i .white) c y := retained a i
      unfold Held at z;rw [z] at h;contradiction
    rcases fin5_cases c with rfl|rfl|rfl|rfl|rfl <;> simp [Light]
    · intro eq;apply bad
      have e : y=3 := by omega
      subst y;apply s.left
      rw [play_len] at l;split at l <;> omega
    · intro le;by_contra ne;exact bad (s.wall y (by omega) (by omega))
    · intro le;by_contra ne;apply bad;apply s.center y (by omega)
      rw [play_len] at l;split at l <;> first | omega | (subst i;omega)
    · constructor <;> intro ne <;> apply bad
      · rw [show y=4 by omega];exact s.mid
      · rw [show y=2 by omega];exact s.lo
  refine stop le_rfl (by decide) mask (.inl (fun _ => retained s.lo i)) ?_
    (fun h => nb (hasFour_play_other (by decide) h))
  intro c y h
  left
  rcases exceptional_play h with k|⟨rfl,r,_,lo⟩
  · exact s.spots c y (.inl k)
  · exact s.spots _ _ (.inr ⟨r,g,lo⟩)

lemma advance (old : ∀ c y, Exceptional R c y ∨ PotExc H R c y → Spot 2 c y)
    (g : Legal H R i)
    (extra : i≠j → (R i).length+1<H → Spot 2 i ((R i).length+1)) :
    ∀ c y, Exceptional (after R i j) c y ∨ PotExc H (after R i j) c y → Spot 2 c y := by
  intro c y h
  rcases h with z|pot
  · rcases exceptional_play z with z|⟨_,_,bad,_⟩
    · rcases exceptional_play z with k|⟨rfl,r,_,low⟩
      · exact old _ _ (.inl k)
      · exact old _ _ (.inr ⟨r,g,low⟩)
    · contradiction
  by_cases cj : c=j
  · subst c;exact False.elim (not_exc_top_black pot)
  by_cases ci : c=i
  · subst c
    have ht := pot.2.1
    have hit := pot.1
    rw [size,ite_eq_left rfl,ite_eq_right cj] at ht hit
    rw [hit];exact extra cj ht
  · unfold PotExc after at pot
    rw [play_ne _ _ _ _ cj,play_ne _ _ _ _ ci] at pot
    exact old c y (.inr pot)




lemma Guard.step (s : Guard H R) (g : Legal H R i) (l : Legal H (play R i .white) j)
    (nw : ¬HasFour H (play R i .white) .white) (act : i=j ∨ (R i).length+1=H)
    (first : (after R i j 0).length≠3)
    (c : (after R i j 2).length%2=1 ∨ (after R i j 2).length=H)
    (avoid : i=2 → (R 2).length%2=1) : Guard H (after R i j) := by
  refine ⟨play_valid (play_valid s.valid g) l,toMove_play_black (toMove_play_white s.turn i) j,
    fun h => nw (hasFour_play_other (by decide) h),first,c,s.ht.trans (grown ..),
    aim s.left i j s.first,fun y h o => keep (s.wall y h o) ..,?_,
    keep s.lo ..,keep s.mid ..,keep s.hi ..,advance s.spots g (by omega)⟩
  intro y o
  exact aimB (wAim (s.center y o) (by rintro rfl;have := avoid rfl;omega)) j

end Phase5.Slope.Stake
