import C4W5.Compact.LongWallZero.BridgeRace
namespace Phase5.Slope.Bridge
open Connect4 (Player)
open Connect4.NarrowBoards C4W5
set_option maxHeartbeats 1800000
variable {a b d e u v m H : Nat} {R : B5} {i j : Fin 5}
open Grid (after)
open Relay
variable {q t : Nat}


def Wall (b H : Nat) (R : B5) :=
  b=5 → H=12 ∨ Held R 1 13 ∨ Held R 1 12 ∨
    ((R 1).length=12 ∧ Held R 1 11)

lemma Wall.next (p : Wall b H R)
    (i : Fin 5) : Wall b H (after R i i) := by
  rintro rfl
  rcases p rfl with eq|e|c|⟨w,z⟩
  · exact .inl eq
  · exact .inr (.inl (keep e ..))
  · exact .inr (.inr (.inl (keep c ..)))
  by_cases j : i=1
  · subst i;right;left;unfold Held after;rw [play_eq,stone_append,play_len_self,w];rfl
  · exact .inr (.inr (.inr ⟨by simp [size,Ne.symm j,w],keep z ..⟩))

lemma Hold.force (s : Hold H 5 R) (hi : 14≤H)
    (nw : ¬HasFour H (play R 4 .white) .white) (w : (R 1).length=12) (z : Held R 1 11) :
    Respond H R 4 := by
  have l : Legal H (play R 4 .white) 1 := by simp [Legal,play_len,w];omega
  have a : Held (after R 4 1) 1 12 := by
    simp [Held,after,play_eq,play_ne,stone_append,w]
  refine ⟨1,l,safeFor_of_blackFour (fun h => nw (hasFour_play_other (by decide) h))
    (.inl ⟨1,9,?_⟩)⟩
  intro k
  fin_cases k
  · exact cell (keep (s.wall 9 (by decide) rfl) 4 1) (by omega)
  · exact cell (keep s.top 4 1) (by omega)
  · exact cell (keep z 4 1) (by omega)
  · exact cell a (by omega)

lemma Hold.rail (hb : 5≤b) (s : Hold H b R)
    (g : Legal H R 4) (l : Legal H (play R 4 .white) 2)
    (edge : (R 4).length+2=2*b)
    (nw : ¬HasFour H (play R 4 .white) .white) (ht : t<(R 2).length) :
    Rail H b t (Land R) := by
  have h := s.third
  have y := s.min5
  refine ⟨play_valid (play_valid s.valid g) l,toMove_play_black (toMove_play_white s.turn 4) 2,
    fun p => nw (hasFour_play_other (by decide) p),by simpa [Land,size] using s.first,
    by simpa [Land,size] using s.second,by simp [Land,size];omega,
    s.left.next s.first 4 2,fun a h o => keep (s.wall a h o) ..,keep s.top ..,
    fun a h o => keep (s.center a o (by omega)) ..,
    fun a h => keep (s.right a (by omega) (by omega)) ..,?_⟩
  intro c v k
  have f := s.land hb g edge c v k
  unfold Bottom at f;unfold Flag;omega

lemma Hold.cap (hh : H%2=0) (hb : 5≤b) (hi : 2*b+2≤H) (s : Hold H b R)
    (g : Legal H R 2) (cap : (R 2).length+1=H)
    (nb : ¬HasFour H R .black) : Respond H R 2 := by
  have h := s.third
  have u := s.second
  have t := s.fourth
  have k := s.fifth
  have lo := s.bound
  have p := s.min5
  have l : Legal H (play R 2 .white) 4 := by simp [Legal,play_len];omega
  have m : Cross R := by unfold Cross;omega
  have mid := m.cap hh (.inr rfl) cap
  have z : Seal R := .inr (s.right 3 rfl (by omega))
  have a := s.full (by omega)
  refine ⟨4,l,(ascend hh (by omega) hi (R:=after R 2 4)
    (a.step (by omega) nb g l (s.gate 2) (.inr ⟨by decide,by decide,.inl ⟨rfl,cap⟩⟩))
    (z.next ..) pins0 (mid.1.trans mid.2.symm) ?_ ?_
    (aim (s.marks _ (by omega) (by omega)) 2 4 (by omega)) ?_).1⟩
  all_goals simp [Aim,size];omega

end Phase5.Slope.Bridge
