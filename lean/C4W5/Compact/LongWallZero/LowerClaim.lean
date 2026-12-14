import C4W5.Compact.LongWallZero.LowerWait
namespace Phase5.Slope.Lower
open Connect4 (Player)
open Connect4.NarrowBoards C4W5
set_option maxHeartbeats 1800000
variable {a b d e u v m H : Nat} {R : B5} {i j : Fin 5}
open Grid (after)
open Relay
variable {q : Nat}

lemma Wait.claim (hh : H%2=0) (hb : 3≤b) (hi : 2*b+2≤H)
    (s : Wait H b R) (nb : ¬HasFour H R .black) (left : 4≤(R 0).length)
    (z : Seal R) : Safe H R := by
  have ht := s.ht
  obtain ⟨k,t,u⟩ : ∃ k : Bool, (k=true → Held R 3 2) ∧ (k=false → Held R 4 3) := by
    rcases z with h|h
    · exact ⟨true,fun _ => h,by simp⟩
    · exact ⟨false,by simp,fun _ => h⟩
  have hit : ∀ x y, Cap.Guard k x y → cellAtInt H R x y=some .black := by
    rintro _ _ (⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl|rfl⟩|⟨e,rfl,rfl⟩|⟨e,rfl,rfl⟩)
    · exact cell (s.left 3 rfl (by omega)) (by omega)
    · exact cell (s.wall 1 (by omega) rfl) (by omega)
    · exact cell (s.center 0 rfl (by omega)) (by omega)
    · exact cell (s.center 2 rfl (by omega)) (by omega)
    · exact cell (t e) (by omega)
    · exact cell (u e) (by omega)
  refine claim_safe hh 2 s.turn s.now nb s.valid (by have := s.third;have := s.valid 2;omega) ?_ ?_
  · intro c _
    rintro ⟨h,x,y,v⟩
    have l := s.spots c ((R c).length-1) (.inl ⟨x,.inr (by rwa [show (R c).length-1-1=(R c).length-2 by omega])⟩)
    unfold Spot at l;omega
  intro c y exc d hd j
  rcases s.spots c y exc with ⟨ne,rfl⟩|⟨rfl,rfl⟩|bad
  · obtain ⟨l,hl⟩ := Cap.bottom k c ne d hd j
    refine ⟨l,?_⟩
    simp only [mul_one,Nat.cast_zero,zero_sub]
    dsimp only at hl
    rcases hl with x|x|y|s'
    · right;right;omega
    · right;right;omega
    · right;right;omega
    exact .inl (hit _ _ s')
  · have sl : d=0 ∨ d=1 ∨ d= -1 := by simpa using hd
    have sel : j=2 ∨ j=3 ∨ j.val≤1 := by omega
    rcases sel with rfl|rfl|l
    · rcases sl with rfl|rfl|rfl
      · exact ⟨0,.inl (by simpa using cell (s.wall 1 (by omega) rfl) (H:=H) (by omega))⟩
      · exact ⟨1,.inl (by simpa using cell (s.center 0 rfl (by omega)) (H:=H) (by omega))⟩
      · exact ⟨1,.inl (by simpa using cell (s.center 2 rfl (by omega)) (H:=H) (by omega))⟩
    · rcases sl with rfl|rfl|rfl
      · exact ⟨1,.inl (by simpa using cell (s.wall 1 (by omega) rfl) (H:=H) (by omega))⟩
      · exact ⟨2,.inl (by simpa using cell (s.center 0 rfl (by omega)) (H:=H) (by omega))⟩
      · exact ⟨2,.inl (by simpa using cell (s.center 2 rfl (by omega)) (H:=H) (by omega))⟩
    · exact ⟨3,.inr (.inr (by simp;omega))⟩
  · omega

lemma Wait.strike (hb : 3≤b) (hi : 2*b+2≤H) (s : Wait H b R)
    (nw : ¬HasFour H (play R i .white) .white)
    (ne : i≠0) (small : (R 0).length≤2) (c3 : (R 0).length+3≤(R 2).length)
    (c4 : (R 0).length+4≤(R 3).length) :
    Respond H R i := by
  have even := s.first
  let y := (R 0).length
  have m : y≤2 ∧ y%2=0 := by unfold y;omega
  have l : Legal H (play R i .white) 0 := by rw [Legal,play_len,ite_eq_right (Ne.symm ne)];omega
  have a : Held (after R i 0) 0 y := by
    simp [Held,after,play_eq,play_ne _ _ _ _ (Ne.symm ne),stone_append,y]
  have z2 := keep (s.wall (y+1) (by omega) (by omega)) i 0
  have z3 := keep (s.center (y+2) (by omega) (by omega)) i 0
  have z4 := keep (s.marks (y+3) (by omega) (by omega) (by unfold y;omega)) i 0
  refine ⟨0,l,safeFor_of_blackFour (fun h => nw (hasFour_play_other (by decide) h))
    (.inr (.inr (.inl ⟨0,(y:Int),?_⟩)))⟩
  intro k
  fin_cases k
  · exact cell a (by omega)
  · simpa using cell z2 (H:=H) (by omega)
  · simpa using cell z3 (H:=H) (by omega)
  · simpa using cell z4 (H:=H) (by omega)


lemma fourth_row (hb : 3≤b) (hi : 2*b+2≤H) (s : Wait H b R)
    (nw : ¬HasFour H (play R i .white) .white) (ne : i≠2) (ht : (R 2).length=3)
    (h4 : 4≤(R 3).length) (h5 : 4≤(R 4).length) : Respond H R i := by
  have l : Legal H (play R i .white) 2 := by rw [Legal,play_len,ite_eq_right (Ne.symm ne)];omega
  have a : Held (after R i 2) 2 3 := by simp [Held,after,play_eq,play_ne _ _ _ _ (Ne.symm ne),stone_append,ht]
  refine ⟨2,l,safeFor_of_blackFour (fun h => nw (hasFour_play_other (by decide) h))
    (.inr (.inl ⟨1,3,?_⟩))⟩
  intro k
  fin_cases k
  · exact cell (keep (s.wall 3 (by omega) rfl) i 2) (by omega)
  · exact cell a (by omega)
  · exact cell (keep (s.marks 3 le_rfl rfl (by omega)) i 2) (by omega)
  · exact cell (keep (s.right 3 rfl (by omega)) i 2) (by omega)

end Phase5.Slope.Lower
