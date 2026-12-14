import C4W5.Compact.LongWallZero.BridgeHold
namespace Phase5.Slope.Bridge
open Connect4 (Player)
open Connect4.NarrowBoards C4W5
set_option maxHeartbeats 1800000
variable {a b d e u v m H : Nat} {R : B5} {i j : Fin 5}
open Grid (after)
open Relay
variable {q t : Nat}


lemma third_site {row : Nat} (hi : 6≤H)
    (x : Held R 0 5) (z : Held R 2 2) (u : Held R 4 1) (v : Held R 4 3)
    (j : Fin 5) : LinesDead H R j row 3 2 := by
  intro d hd k
  have sl : d=0 ∨ d=1 ∨ d= -1 := by simpa using hd
  have sel : k=2 ∨ k=3 ∨ k.val≤1 := by omega
  rcases sel with rfl|rfl|l
  · rcases sl with rfl|rfl|rfl
    · exact ⟨1,.inl (by simpa using cell z (H:=H) (by omega))⟩
    · exact ⟨3,.inl (by simpa using cell v (H:=H) (by omega))⟩
    · exact ⟨3,.inl (by simpa using cell u (H:=H) (by omega))⟩
  · rcases sl with rfl|rfl|rfl
    · exact ⟨2,.inl (by simpa using cell z (H:=H) (by omega))⟩
    · exact ⟨0,.inr (.inr (by norm_num))⟩
    · exact ⟨0,.inl (by simpa using cell x (H:=H) (by omega))⟩
  · exact ⟨3,.inr (.inr (by simp;omega))⟩

lemma Hold.claim (hh : H%2=0) (hb : 5≤b) (hi : 2*b+2≤H)
    (s : Hold H b R) (nb : ¬HasFour H R .black) (left : 6≤(R 0).length)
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
    have h4 := s.fourth
    unfold Bottom at l
    by_cases eq : c=3
    · subst c;omega
    · omega
  intro c y exc
  by_cases site : c=3 ∧ y=2
  · obtain ⟨rfl,rfl⟩ := site
    have min := s.min5
    exact third_site (by omega) (s.left 5 rfl (by omega)) (s.center 2 rfl (by omega))
      (s.right 1 rfl (by omega)) (s.right 3 rfl (by omega)) 2
  intro d hd j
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


end Phase5.Slope.Bridge
