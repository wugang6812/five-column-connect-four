import C4W5.Compact.LongWallZero.ShortSeed
namespace Phase5.Slope.Bridge
open Connect4 (Player)
open Connect4.NarrowBoards C4W5
set_option maxHeartbeats 1800000
variable {a b d e u v m H : Nat} {R : B5} {i j : Fin 5}
open Grid (after)
open Relay
variable {q t : Nat}

namespace Short

lemma Seed.cap (hh : H%2=0) (hb : 5≤b) (hi : 2*b+2≤H) (s : Seed H b R)
    (g : Legal H R 2) (cap : (R 2).length+1=H) (e : (R 4).length=2)
    (nw : ¬HasFour H (play R 2 .white) .white) : Respond H R 2 := by
  have u := s.second
  have x := s.fourth
  have f := s.first
  have min := s.min4
  by_cases big : 4≤(R 3).length
  · have l : Legal H (play R 2 .white) 4 := by simp [Legal,play_len,e];omega
    have z : Held (after R 2 4) 4 2 := by simp [Held,after,play_eq,play_ne,stone_append,e]
    refine ⟨4,l,safeFor_of_blackFour (fun h => nw (hasFour_play_other (by decide) h))
      (.inr (.inr (.inr ⟨1,5,?_⟩)))⟩
    intro k;fin_cases k
    · exact cell (keep (s.wall 5 (by omega) rfl) 2 4) (by omega)
    · exact cell (keep (s.center 4 rfl (by omega)) 2 4) (by omega)
    · exact cell (keep (s.marks 3 le_rfl rfl big) 2 4) (by omega)
    · exact cell z (by omega)
  have two : (R 3).length=2 := by omega
  have l : Legal H (play R 2 .white) 3 := by simp [Legal,play_len];omega
  have y : Held (after R 2 3) 3 2 := by simp [Held,after,play_eq,play_ne,stone_append,two]
  have a : Base H b 0 (after R 2 3) := by
    refine ⟨play_valid (play_valid s.valid g) l,toMove_play_black (toMove_play_white s.turn 2) 3,
      fun h => nw (hasFour_play_other (by decide) h),by simp [size,f],
      aim (s.left 3 rfl) 2 3 (by omega),fun z h o => keep (s.wall z h o) ..,keep s.top ..,
      fun z h o => keep (s.center z o (by omega)) ..,?_,by omega⟩
    intro c z h
    change Spot 0 c z
    rcases advance s.spots g (i:=2) (j:=3) (by omega) c z h with k|k|⟨rfl,rfl⟩
    · exact .inl k
    · exact .inr (.inl k)
    rcases h with p|p
    · have z := p.1;unfold Held at y;rw [y] at z;contradiction
    exact False.elim (not_exc_top_black p)
  refine ⟨3,l,corner hh hb hi a ?_ ?_ ?_ ?_ ?_ y
    (s.left.next f 2 3) (fun y o => aim (s.right y o) 2 3 (by omega))⟩
  all_goals simp [Twinned,size];omega

theorem hold (hh : H%2=0) (hb : 5≤b) (hi : 2*b+2≤H)
    {R : B5} (s : Seed H b R) (w : Wall b H R) (e : 2≤(R 4).length) : Safe H R := by
  by_cases big : 4≤(R 4).length
  · exact hold_safe hh hb hi (s.ready big) w
  by_cases nb : HasFour H R .black
  · exact safeFor_of_blackFour s.now nb
  have a := s.first
  have u := s.second
  have c := s.third
  have x := s.fourth
  have y := s.fifth
  refine safe_white_reply s.turn ⟨4,by unfold Legal;omega⟩ ?_
  intro i g
  have nw := s.white hb nb g
  have len : (R i).length<H := g
  by_cases cap : (R i).length+1=H
  · have k : i=2 := by rcases fin5_cases i with rfl|rfl|rfl|rfl|rfl <;> omega
    subst i;exact s.cap hh hb hi g cap (by omega) nw
  have l : Legal H (play R i .white) i := by rw [Legal,play_len_self];omega
  exact ⟨i,l,hold hh hb hi (R:=after R i i) (s.next g l nw (by omega)) (w.next i)
    (e.trans (grown ..))⟩
termination_by remaining H R
decreasing_by exact less s.valid g l

end Short
end Phase5.Slope.Bridge
