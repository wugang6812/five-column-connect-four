import C4W5.Compact.LongWallZero.SlopeCap
namespace Phase5.Slope
open Connect4 (Player)
open Connect4.NarrowBoards C4W5
set_option maxHeartbeats 1800000
variable {a b d e u v m H : Nat} {R : B5} {i j : Fin 5}
open Grid (after)
open Relay

lemma rise_five (hh : H%2=0) (hb : 5≤b) (hi : 2*b+2≤H) (hd : d<b) (high : b≤v+1)
    (f : Valid H (P a b u v d e)) (le : e<d) :
    Legal H (play (P a b u v d e) 4 .white) 3 ∧ Victory H (after (P a b u v d e) 4 3) := by
  have g : Legal H (P a b u v d e) 4 := by simp [Legal,P];omega
  obtain ⟨l,s,x⟩ := setup hi hd high f g (.inr rfl) (m:=e+1) (.inr ⟨rfl,rfl,by omega⟩)
  refine ⟨l,ascend hh (by omega) hi s (dlong le).1 (dlong le).2 ?_ ?_ ?_ x ?_⟩
  all_goals simp [Twinned,Aim,size,P] <;> omega

def Clear (R : B5) := ∀ t, t%2=1 → Aim R 0 t

lemma Clear.next (s : Clear R) (f : (R 0).length%2=0) (i j) :
    Clear (after R i j) := fun t h => aim (s t h) i j (by omega)

lemma flank (hh : H%2=0) (hb : 5≤b) (hi : 2*b+2≤H) (s : Base H b 0 R)
    (z : Seal R) (t : Twinned R) (h4 : (R 3).length=1 ∨ (R 3).length=3)
    (h5 : (R 4).length%2=0) (lo : (R 4).length+2≤2*b) (clean : Clear R)
    (edge : ∀ a, a=(R 3).length+2 ∨ a=(R 3).length → Held R 4 a)
    (nw : ¬HasFour H (play R 3 .white) .white) :
    Legal H (play R 3 .white) 4 ∧ Victory H (after R 3 4) := by
  have g : Legal H R 3 := by unfold Legal;omega
  have l : Legal H (play R 3 .white) 4 := by simp [Legal,play_len];omega
  have ev := s.first
  have q : Base H b 0 (after R 3 4) true := by
    refine ⟨play_valid (play_valid s.valid g) l,toMove_play_black (toMove_play_white s.turn 3) 4,
      fun h => nw (hasFour_play_other (by decide) h),by simpa [size] using ev,
      aim s.left 3 4 (by omega),fun y h o => keep (s.wall y h o) ..,keep s.top ..,
      fun y h o => keep (s.center y h o) ..,?_,by omega⟩
    intro c y h
    change Sites (after R 3 4) 0 c y
    rcases h with k|pot
    · rcases exceptional_play k with k|⟨_,_,bad,_⟩
      · rcases exceptional_play k with k|⟨rfl,r,_,low⟩
        · exact .inl (s.spots c y (.inl k))
        · exact .inl (s.spots _ _ (.inr ⟨r,g,low⟩))
      · contradiction
    by_cases one : c=4
    · subst c;exact False.elim (not_exc_top_black pot)
    by_cases three : c=3
    · subst c
      have hit := pot.1
      simp [size] at hit
      exact .inr ⟨rfl,by omega,fun a k => clean.next ev 3 4 a (by omega),
        fun a k => keep (edge a (by omega)) ..⟩
    · unfold PotExc after at pot
      rw [play_ne _ _ _ _ one,play_ne _ _ _ _ three] at pot
      exact .inl (s.spots c y (.inr pot))
  refine ⟨l,ascend hh (by omega) hi q (z.next ..) pins0 ?_ ?_ ?_ ?_ ?_⟩
  all_goals simp [Twinned,Aim,size];first | exact t | omega

lemma root_base (high : b≤v+1) (f : Valid H (P a b u v d e)) : Base H b 0 (P a b u v d e) := by
  refine ⟨f,turn ..,Phase5.quiet _ _ _ _ _ _ _ .white,by simp [P],?_,?_,?_,?_,?_,by omega⟩
  · simp [Aim,Held,P,pair_b]
  · intro y h o;simp [Held,P,wall_b,h,o]
  · simp [Held,P,wall_b]
  · intro y h o;simp [Held,P,mid_b,o];omega
  · intro c y t
    have := special t
    change Spot 0 c y
    unfold Spot;omega

theorem rise_four (hh : H%2=0) (hb : 5≤b) (hi : 2*b+2≤H) (high : b≤v+1)
    (f : Valid H (P a b u v 0 e)) (low : 2≤e) (le : e<b) :
    Legal H (play (P a b u v 0 e) 3 .white) 4 ∧ Victory H (after (P a b u v 0 e) 3 4) := by
  refine flank hh hb hi (root_base high f) (.inr ?_) ?_ (.inl rfl) ?_ ?_ ?_ ?_ (no_loss 3)
  · simp [Held,P,pair_b];omega
  · simp [Twinned,P]
  · simp [P]
  · simp [P];omega
  · intro t o;simp [Aim,Held,P,pair_b,o]
  · intro t k;simp [Held,P,pair_b];simp [P] at k;omega

end Phase5.Slope
