import C4W5.Compact.LongWallZero.LowerRow
namespace Phase5.Slope.Lower
open Connect4 (Player)
open Connect4.NarrowBoards C4W5
set_option maxHeartbeats 1800000
variable {a b d e u v m H : Nat} {R : B5} {i j : Fin 5}
open Grid (after)
open Relay
variable {q : Nat}

lemma tied (hh : H%2=0) (hb : 5≤b) (hi : 2*b+2≤H) (s : Wait H b R)
    (g : Legal H R 4) (edge : (R 4).length+2=2*b)
    (nw : ¬HasFour H (play R 4 .white) .white)
    (eq : (R 2).length+1=2*b) (small : (R 3).length≤4) : Respond H R 4 := by
  have l : Legal H (play R 4 .white) 2 := by simp [Legal,play_len];omega
  have first := s.first
  have u := s.second
  have t := s.fourth
  have h := s.third
  refine ⟨2,l,(tie_win hh hb hi (R:=Land R)
    ⟨play_valid (play_valid s.valid g) l,toMove_play_black (toMove_play_white s.turn 4) 2,
      fun p => nw (hasFour_play_other (by decide) p),?_,?_,?_,.inl ⟨?_,?_,?_⟩,
      aim (s.left 3 rfl) 4 2 (by omega),fun y h o => keep (s.wall y h o) ..,keep s.top ..,
      fun y h o => keep (s.center y o (by omega)) ..,s.hit eq,
      keep (s.right 3 rfl (by omega)) ..,keep (s.right _ (by omega) (by omega)) ..,?_,?_⟩).1⟩
  all_goals try (simp [Land,size,Aim];omega)
  intro c y k;have a := s.land hb g edge c y k;unfold Spot at a;unfold Flag;omega

lemma Wait.cross (hh : H%2=0) (hb : 5≤b) (hi : 2*b+2≤H) (s : Wait H b R)
    (g : Legal H R 4) (edge : (R 4).length+2=2*b)
    (nw : ¬HasFour H (play R 4 .white) .white) (nb : ¬HasFour H R .black)
    (small : (R 3).length≤4) (room : (R 3).length+2≤(R 2).length+1) :
    Respond H R 4 := by
  have h := s.third
  have u := s.second
  have t := s.fourth
  have a := s.fifth
  by_cases high : 2*b<(R 2).length
  · have v := s.valid 2
    have l : Legal H (play R 4 .white) 2 := by simp [Legal,play_len];omega
    refine ⟨2,l,late hh hb hi (R:=after R 4 2)
      ((s.full high).step (by omega) nb g l (s.gate 4)
        (.inr ⟨by decide,by decide,.inr ⟨rfl,rfl,edge,le_rfl⟩⟩))
      (keep (s.right 3 rfl (by omega)) ..) ?_ ?_ ?_ ?_
      (Marks.next (fun y k => s.marks y (by omega) (by omega)) t 4 2) ?_⟩
    all_goals simp [Twinned,size,Aim];omega
  by_cases eq : (R 2).length+1=2*b
  · exact tied hh hb hi s g edge nw eq small
  exact lower_row hh hb hi s g edge nw rfl room (by omega)

lemma Wait.cap (hh : H%2=0) (hb : 5≤b) (hi : 2*b+2≤H) (s : Wait H b R)
    (g : Legal H R 2) (cap : (R 2).length+1=H)
    (nb : ¬HasFour H R .black) : Respond H R 2 := by
  have h := s.third
  have u := s.second
  have t := s.fourth
  have k := s.fifth
  have v := s.min4
  have f := s.first
  have a := s.full (by omega)
  by_cases z : Seal R
  · obtain ⟨l,w⟩ := cap_rise hh (by omega) hi a nb z (by unfold Cross;omega) t s.bound
      (s.marks _ (by omega) (by omega)) g cap (.inr rfl) k
    exact ⟨4,l,w.1⟩
  have short : (R 4).length≤2 := by
    by_contra big
    exact z (.inr (s.right 3 rfl (by omega)))
  have base := s.base.resolve_right (fun x => z (.inl x))
  by_cases empty : (R 4).length=0
  · exact take_fifth hb hi a nb g (s.gate 2) (by decide) (e:=0) empty (by omega) base
  by_cases big : 4≤(R 3).length
  · exact take_fifth hb hi a nb g (s.gate 2) (by decide) (e:=1) (by omega) le_rfl
      (s.marks 3 le_rfl rfl (by omega))
  have two : (R 3).length=2 := by omega
  have l : Legal H (play R 2 .white) 3 := by simp [Legal,play_len];omega
  refine ⟨3,l,corner hh hb hi (R:=after R 2 3)
    (a.step (by omega) nb g l (s.gate 2) (.inr ⟨by decide,by decide,.inl ⟨rfl,cap⟩⟩))
    ?_ ?_ ?_ ?_ ?_ ?_ (s.left.next f 2 3) (fun y o => aim (s.right y o) 2 3 (by omega))⟩
  · simp [Twinned,size];omega
  · simp [size,two]
  · simp [size,k]
  · simp [size];omega
  · simp [size];omega
  · simp [Held,after,play_ne,play_eq,stone_append,two]

end Phase5.Slope.Lower
