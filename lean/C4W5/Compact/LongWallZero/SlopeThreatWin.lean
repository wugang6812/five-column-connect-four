import C4W5.Compact.LongWallZero.SlopeThreatStep
namespace Phase5.Slope
open Connect4 (Player)
open Connect4.NarrowBoards C4W5
set_option maxHeartbeats 1800000
variable {a b d e u v m H : Nat} {R : B5} {i j : Fin 5}
open Grid (after)
open Relay

namespace Threat

lemma take (hi : 2*b+2≤H) (hb : 5≤b) (s : State H b R)
    (nw : ¬HasFour H (play R 0 .white) .white) (h : (R 0).length=1) :
    Legal H (play R 0 .white) 0 ∧ Victory H (after R 0 0) := by
  have a : Held (after R 0 0) 0 2 := by
    unfold Held after;rw [play_eq,stone_append,play_len_self];simp [h]
  refine ⟨by rw [Legal,play_len_self];omega,victory_end
    (fun p => nw (hasFour_play_other (by decide) p)) (.inr (.inr (.inl ⟨0,2,?_⟩)))⟩
  intro k
  fin_cases k
  · exact cell a (by omega)
  · exact cell (keep (s.z.wall 3 (by omega) rfl) 0 0) (by omega)
  · exact cell (keep (s.z.center 4 (by omega) rfl) 0 0) (by omega)
  · exact cell (keep s.mark 0 0) (by omega)

theorem force (hh : H%2=0) (hb : 5≤b) (hi : 2*b+2≤H)
    {R : B5} (s : State H b R) : Victory H R := by
  by_cases nb : HasFour H R .black
  · exact victory_end s.now nb
  have f := s.side
  have last := s.even
  refine victory_reply s.valid s.turn ⟨0,by unfold Legal;omega⟩ ?_
  intro i g
  have len : (R i).length<H := g
  have nw := s.white hb nb g
  by_cases left : i=0
  · subst i
    by_cases hit : (R 0).length=1
    · exact ⟨0,take hi hb s nw hit⟩
    have l : Legal H (play R 0 .white) 3 := by simp [Legal,play_len];omega
    exact ⟨3,l,force hh hb hi (R:=after R 0 3) (s.step g l nw
      (.inr (.inr ⟨by omega,.inl ⟨rfl,rfl⟩⟩)))⟩
  by_cases right : i=3 ∧ (R 0).length=0
  · obtain ⟨rfl,h⟩ := right
    have l : Legal H (play R 3 .white) 0 := by simp [Legal,play_len];omega
    exact ⟨0,l,force hh hb hi (R:=after R 3 0) (s.step g l nw
      (.inr (.inr ⟨h,.inr ⟨rfl,rfl⟩⟩)))⟩
  by_cases cap : (R i).length+1=H
  · have mid : Mid i := by unfold Mid;rcases fin5_cases i with rfl|rfl|rfl|rfl|rfl <;> omega
    obtain ⟨j,l,k⟩ := twin_cap hh s.valid s.mid cap mid
    exact ⟨j,l,force hh hb hi (R:=after R i j) (s.step g l nw (.inr (.inl ⟨k,cap⟩)))⟩
  have l : Legal H (play R i .white) i := by rw [Legal,play_len_self];omega
  exact ⟨i,l,force hh hb hi (R:=after R i i) (s.step g l nw (.inl ⟨rfl,left,by omega⟩))⟩
termination_by remaining H R
decreasing_by all_goals exact less s.valid g l

lemma launch (hh : H%2=0) (hb : 5≤b) (hi : 2*b+2≤H) (s : Base H b 3 R)
    (mid : Twinned R) (h1 : (R 0).length=0) (h4 : (R 3).length=6) (h5 : (R 4).length=5)
    (right : Held R 4 3) (low : Held R 3 4) (mark : Held R 3 5)
    (g : Legal H R i) (sel : (i=3 ∧ j=4) ∨ (i=4 ∧ j=3))
    (nw : ¬HasFour H (play R i .white) .white) :
    Legal H (play R i .white) j ∧ Victory H (after R i j) := by
  have l : Legal H (play R i .white) j := by
    rcases sel with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> simp [Legal,play_len] <;> omega
  have old : ∀ c y, Exceptional R c y ∨ PotExc H R c y → Flag c y := by
    intro c y k
    have z : Spot 3 c y := s.spots c y k
    unfold Spot at z;unfold Flag;omega
  refine ⟨l,force hh hb hi (R:=after R i j) ⟨play_valid (play_valid s.valid g) l,
    toMove_play_black (toMove_play_white s.turn i) j,
    fun h => nw (hasFour_play_other (by decide) h),?_,wing mid sel,?_,
    ⟨fun y h o => keep (s.wall y h o) ..,fun y h o => keep (s.center y h o) ..,keep right ..⟩,
    keep low ..,keep mark ..,?_,?_,update old g ?_⟩⟩
  · left;rcases sel with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> simp [size,h1,h4]
  · rcases sel with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> simp [size,h5]
  · rcases sel with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · right;simp [Held,after,play_ne,play_eq,stone_append,h5]
    · left;simp [Held,after,play_ne,play_eq,stone_append,h4]
  · intro y k;apply aim
    · unfold Aim;omega
    · omega
  · rcases sel with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> simp [Flag,h4,h5]

end Threat
end Phase5.Slope
