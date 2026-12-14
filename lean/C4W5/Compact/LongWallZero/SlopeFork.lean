import C4W5.Compact.LongWallZero.SlopeThreatWin
namespace Phase5.Slope
open Connect4 (Player)
open Connect4.NarrowBoards C4W5
set_option maxHeartbeats 1800000
variable {a b d e u v m H : Nat} {R : B5} {i j : Fin 5}
open Grid (after)
open Relay

lemma strike (hb : 5≤b) (hi : 2*b+2≤H) (s : Base H b m R)
    (nw : ¬HasFour H (play R i .white) .white)
    (ne : i≠0) (small : (R 0).length≤2) (mark : Held R 3 ((R 0).length+3)) :
    Respond H R i := by
  have even := s.first
  let y := (R 0).length
  have m : y≤2 ∧ y%2=0 := by unfold y;omega
  have l : Legal H (play R i .white) 0 := by rw [Legal,play_len,ite_eq_right (Ne.symm ne)];omega
  have a : Held (after R i 0) 0 y := by
    simp [Held,after,play_eq,play_ne _ _ _ _ (Ne.symm ne),stone_append,y]
  have z2 := keep (s.wall (y+1) (by omega) (by omega)) i 0
  have z3 := keep (s.center (y+2) (by omega) (by omega)) i 0
  have z4 := keep mark i 0
  refine ⟨0,l,safeFor_of_blackFour (fun h => nw (hasFour_play_other (by decide) h))
    (.inr (.inr (.inl ⟨0,(y:Int),?_⟩)))⟩
  intro k
  fin_cases k
  · exact cell a (by omega)
  · simpa using cell z2 (H:=H) (by omega)
  · simpa using cell z3 (H:=H) (by omega)
  · simpa using cell z4 (H:=H) (by omega)

lemma fork (hb : 5≤b) (hi : 2*b+2≤H) (s : Base H b 2 R)
    (h1 : (R 0).length=0) (h4 : (R 3).length=4) (h5 : (R 4).length=3)
    (x : Held R 3 1) (y : Held R 3 2) (z : Held R 3 3) : Safe H R := by
  by_cases nb : HasFour H R .black
  · exact safeFor_of_blackFour s.now nb
  have guarded : Seal R := .inl y
  refine safe_white_reply s.turn ⟨3,by unfold Legal;omega⟩ ?_
  intro i g
  have nw : ¬ HasFour H (play R i .white) .white := by
    by_cases skip : i≠4
    · exact gap_white hb s guarded nb g (by omega) skip
    have eq : i=4 := by omega
    subst i
    refine s.white (by omega) nb g ⟨guarded.white 4,?_,fun _ _ => retained y 4⟩
    simp [Aim,play_len,h4]
  by_cases ne : i≠0
  · exact strike hb hi s nw ne (by omega) (by rw [h1];exact z)
  have eq : i=0 := by omega
  subst i
  have l : Legal H (play R 0 .white) 3 := by simp [Legal,play_len];omega
  refine ⟨3,l,safeFor_of_blackFour (fun h => nw (hasFour_play_other (by decide) h))
    (.inl ⟨3,1,?_⟩)⟩
  have t : Held (after R 0 3) 3 4 := by simp [Held,after,play_ne,play_eq,stone_append,h4]
  intro k
  fin_cases k
  · exact cell (keep x 0 3) (by omega)
  · exact cell (keep y 0 3) (by omega)
  · exact cell (keep z 0 3) (by omega)
  · exact cell t (by omega)

theorem six (hh : H%2=0) (hb : 5≤b) (hi : 2*b+2≤H)
    {R : B5} (s : Base H b 3 R) (mid : Twinned R)
    (h4 : (R 3).length=6) (h5 : (R 4).length=5)
    (right : Held R 4 3) (low : Held R 3 4) (mark : Held R 3 5) : Safe H R := by
  by_cases nb : HasFour H R .black
  · exact safeFor_of_blackFour s.now nb
  have guarded : Seal R := .inr right
  have f := s.first
  refine safe_white_reply s.turn ⟨3,by unfold Legal;omega⟩ ?_
  intro i g
  have len : (R i).length<H := g
  have ok : i≠3 → Guard 3 R i := by
    intro ne
    refine ⟨guarded.white i,?_,fun _ _ => retained low i⟩
    simp [Aim,play_len,Ne.symm ne,h4]
  by_cases p : Mid i
  · obtain ⟨j,l,a,t,_,r4,r5⟩ := settle hh hb s mid nb g (ok (by unfold Mid at p;omega)) p
    exact ⟨j,l,six hh hb hi (R:=after R i j) a t (by omega) (by omega)
      (keep right ..) (keep low ..) (keep mark ..)⟩
  by_cases first : i=0
  · subst i
    have l : Legal H (play R 0 .white) 0 := by rw [Legal,play_len_self];omega
    refine ⟨0,l,six hh hb hi (R:=after R 0 0) (s.step (by omega) nb g l (ok (by decide))
      (.inl ⟨rfl,rfl⟩)) (twin_next mid (.inl rfl)) ?_ ?_ (keep right ..) (keep low ..) (keep mark ..)⟩
    all_goals simp [size];omega
  have nw : ¬ HasFour H (play R i .white) .white := by
    by_cases skip : i≠4
    · exact gap_white hb s guarded nb g (by omega) skip
    exact s.white (by omega) nb g (ok (by omega))
  by_cases small : (R 0).length=2
  · exact strike hb hi s nw first (by omega) (by rw [small];exact mark)
  have rr : i=3 ∨ i=4 := by
    unfold Mid at p
    rcases fin5_cases i with rfl|rfl|rfl|rfl|rfl <;> omega
  by_cases empty : (R 0).length=0
  · rcases rr with rfl|rfl
    · obtain ⟨l,w⟩ := Threat.launch hh hb hi s mid empty h4 h5 right low mark g
        (j:=4) (.inl ⟨rfl,rfl⟩) nw
      exact ⟨4,l,w.1⟩
    · obtain ⟨l,w⟩ := Threat.launch hh hb hi s mid empty h4 h5 right low mark g
        (j:=3) (.inr ⟨rfl,rfl⟩) nw
      exact ⟨3,l,w.1⟩
  rcases rr with rfl|rfl
  · exact last_swap hh hb hi s h4 h5 (by omega) right low g (j:=4) (.inl ⟨rfl,rfl⟩) nw
  · exact last_swap hh hb hi s h4 h5 (by omega) right low g (j:=3) (.inr ⟨rfl,rfl⟩) nw
termination_by remaining H R
decreasing_by all_goals exact less s.valid g l

end Phase5.Slope
