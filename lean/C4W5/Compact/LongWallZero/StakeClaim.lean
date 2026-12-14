import C4W5.Compact.LongWallZero.StakeGuard
namespace Phase5.Slope.Stake
open Connect4 (Player)
open Connect4.NarrowBoards C4W5
set_option maxHeartbeats 1800000
variable {a b d e u v m H : Nat} {R : B5} {i j : Fin 5}
open Grid (after)
open Relay


lemma Guard.claim (hh : H%2=0) (hi : 6≤H) (s : Guard H R) (nb : ¬HasFour H R .black)
    (left : 4≤(R 0).length) (odd : (R 2).length%2=1) : Safe H R := by
  have ht := s.ht
  have hit : ∀ x y, Cap.Guard true x y → cellAtInt H R x y=some .black := by
    rintro _ _ (⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl|rfl⟩|⟨e,rfl,rfl⟩|⟨e,rfl,rfl⟩)
    · exact cell (s.left (by omega)) (by omega)
    · exact cell (s.wall 1 (by omega) rfl) (by omega)
    · exact cell (s.center 0 rfl (by omega)) (by omega)
    · exact cell (s.center 2 rfl (by omega)) (by omega)
    · exact cell s.lo (by omega)
    · contradiction
  refine claim_safe hh 2 s.turn s.now nb s.valid (by have := s.valid 2;omega) ?_ ?_
  · intro c _
    rintro ⟨h,x,y,v⟩
    have l := s.spots c ((R c).length-1) (.inl ⟨x,.inr (by rwa [show (R c).length-1-1=(R c).length-2 by omega])⟩)
    have n := s.spots c ((R c).length-2) (.inl ⟨y,.inr (by rwa [show (R c).length-2-1=(R c).length-3 by omega])⟩)
    unfold Spot at l n;omega
  intro c y exc d hd j
  rcases s.spots c y exc with ⟨ne,rfl⟩|⟨rfl,rfl⟩|⟨rfl,eq⟩
  · obtain ⟨l,hl⟩ := Cap.bottom true c ne d hd j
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
  · have yy : y=3 := by omega
    subst y
    by_cases k : j=3
    · subst j
      have sl : d=0 ∨ d=1 ∨ d= -1 := by simpa using hd
      rcases sl with rfl|rfl|rfl
      · exact ⟨0,.inl (by simpa using cell (s.wall 3 (by decide) rfl) (H:=H) (by omega))⟩
      · exact ⟨2,.inl (by simpa using cell s.lo (H:=H) (by omega))⟩
      · exact ⟨2,.inl (by simpa using cell s.mid (H:=H) (by omega))⟩
    exact ⟨3,.inr (.inr (by simp;omega))⟩

lemma Guard.win (hi : 6≤H) (s : Guard H R) (up : 5≤(R 2).length)
    (nw : ¬HasFour H (play R i .white) .white)
    (go : (play R i .white 0).length=2) : Respond H R i := by
  have l : Legal H (play R i .white) 0 := by unfold Legal;omega
  have a : Held (after R i 0) 0 2 := by unfold Held after;rw [play_eq,stone_append,go];rfl
  refine ⟨0,l,safeFor_of_blackFour (fun h => nw (hasFour_play_other (by decide) h))
    (.inr (.inr (.inl ⟨0,2,?_⟩)))⟩
  intro k
  fin_cases k
  · exact cell a (by omega)
  · exact cell (keep (s.wall 3 (by decide) rfl) ..) (by omega)
  · exact cell (keep (s.center 4 rfl up) ..) (by omega)
  · exact cell (keep s.hi ..) (by omega)

end Phase5.Slope.Stake
