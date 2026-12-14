import C4W5.Compact.LongWallZero.SlopeInit
namespace Phase5.Slope
open Connect4 (Player)
open Connect4.NarrowBoards C4W5
set_option maxHeartbeats 1800000
variable {a b d e u v m H : Nat} {R : B5} {i j : Fin 5}
open Grid (after)
open Relay

lemma mid_cross (p : Mid i) : Cross (after (P a b u v d e) i 3) := by
  rcases p with rfl|rfl <;> simp [Cross,size,P] <;> omega

lemma dlong (hd : e<d) : Seal (after (P a b u v d e) i 3) ∧
    Pins (e+1) (after (P a b u v d e) i 3) := by
  refine ⟨.inl (keep ?_ ..),fun _ => keep ?_ ..,fun _ => keep ?_ ..⟩
  all_goals simp [Held,P,right_b];omega

theorem cap_early (hh : H%2=0) (hb : 5≤b) (hi : 2*b+2≤H) (hd : d<b) (high : b≤v+1)
    (f : Valid H (P a b u v d e)) (g : Legal H (P a b u v d e) i) (p : Mid i)
    (cap : (P a b u v d e i).length+1=H) (le : e<d) :
    Legal H (play (P a b u v d e) i .white) 3 ∧ Victory H (after (P a b u v d e) i 3) := by
  obtain ⟨l,s,x⟩ := setup hi hd high f g (.inl p) (m:=0) (.inl ⟨rfl,cap⟩)
  refine ⟨l,early hh (by omega) hi s (dlong le).1 (dlong le).2 (mid_cross p) ?_ ?_ (by omega) x⟩
  all_goals rcases p with rfl|rfl <;> simp [size,P] <;> omega

theorem cap_short (hh : H%2=0) (hb : 5≤b) (hi : 2*b+2≤H) (hd : d≤1) (high : b≤v+1)
    (f : Valid H (P a b u v d e)) (g : Legal H (P a b u v d e) i) (p : Mid i)
    (cap : (P a b u v d e i).length+1=H) (ge : 2≤e) (le : e<b) :
    Respond H (P a b u v d e) i := by
  obtain ⟨l,s,_⟩ := setup hi (by omega) high f g (.inl p) (m:=0) (.inl ⟨rfl,cap⟩)
  refine ⟨3,l,short hh hb hi s (keep ?_ ..) (mid_cross p) ?_ ?_ ?_ (low_marks (.inl p) hd) ?_⟩
  · simp [Held,P,pair_b];omega
  all_goals rcases p with rfl|rfl <;> simp [size,P] <;> omega

lemma take_fifth (hb : 5≤b) (hi : 2*b+2≤H) (s : Base H b 0 R)
    (nb : ¬HasFour H R .black) (g : Legal H R i) (ok : Guard 0 R i) (ne : i≠4)
    (h5 : (R 4).length=2*e) (low : e≤1) (x : Held R 3 (2*e+1)) :
    Respond H R i := by
  have l : Legal H (play R i .white) 4 := by rw [Legal,play_len,ite_eq_right (Ne.symm ne)];omega
  refine ⟨4,l,safeFor_of_blackFour (fun h => s.white (by omega) nb g ok
    (hasFour_play_other (by decide) h)) (.inr (.inr (.inr ⟨1,2*(e:Int)+3,?_⟩)))⟩
  have a : Held (after R i 4) 4 (2*e) := by
    simp [Held,after,play_eq,play_ne _ _ _ _ (Ne.symm ne),stone_append,h5]
  have z2 := keep (s.wall (2*e+3) (by omega) (by omega)) i 4
  have z3 := keep (s.center (2*e+2) (by omega) (by omega)) i 4
  have z4 := keep x i 4
  intro k
  fin_cases k
  · convert cell z2 (H:=H) (by omega) using 2 <;> norm_num
  · convert cell z3 (H:=H) (by omega) using 2 <;> norm_num;omega
  · convert cell z4 (H:=H) (by omega) using 2 <;> norm_num;omega
  · convert cell a (H:=H) (by omega) using 2 <;> norm_num

lemma one (hh : H%2=0) (hb : 5≤b) (hi : 2*b+2≤H) {R : B5} (s : Base H b 0 R)
    (t : Cross R) (h4 : (R 3).length=4) (h5 : (R 4).length=2) (marks : Marks R) : Safe H R := by
  by_cases nb : HasFour H R .black
  · exact safeFor_of_blackFour s.now nb
  refine safe_white_reply s.turn ⟨4,by unfold Legal;omega⟩ ?_
  intro i g
  have ok : Guard 0 R i := by
    refine ⟨.inr ?_,by unfold Lock;omega⟩
    unfold Aim;rw [play_len];split <;> omega
  by_cases edge : i=4
  · subst i
    have l : Legal H (play R 4 .white) 4 := by simp [Legal,play_len];omega
    refine ⟨4,l,short hh hb hi (R:=after R 4 4) (s.step (by omega) nb g l ok (.inl ⟨rfl,rfl⟩))
      ((aim (by unfold Aim;omega) 4 4 (by omega)) (by simp [size,h5]))
      ?_ ?_ ?_ ?_ (marks.next (by omega) 4 4) ?_⟩
    all_goals simp [Cross,size,h4,h5] <;> first | exact t | omega
  exact take_fifth hb hi s nb g ok edge (e:=1) h5 le_rfl (marks 3 (.inl rfl) (by omega))

end Phase5.Slope
