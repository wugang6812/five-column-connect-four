import C4W5.Compact.LongWallZero.LowerEdge
namespace Phase5.Slope.Lower
open Connect4 (Player)
open Connect4.NarrowBoards C4W5
set_option maxHeartbeats 1800000
variable {a b d e u v m H : Nat} {R : B5} {i j : Fin 5}
open Grid (after)
open Relay
variable {q : Nat}

theorem wait_safe (hh : H%2=0) (hb : 5≤b) (hi : 2*b+2≤H)
    {R : B5} (s : Wait H b R) : Safe H R := by
  by_cases nb : HasFour H R .black
  · exact safeFor_of_blackFour s.now nb
  have h1 := s.first
  have h2 := s.second
  have h3 := s.third
  have h4 := s.fourth
  have h5 := s.fifth
  have ht := s.ht
  have limit := s.bound
  by_cases ready : 4≤(R 0).length ∧ Seal R
  · exact s.claim hh (by omega) hi nb ready.1 ready.2
  refine safe_white_reply s.turn ⟨4,by unfold Legal;omega⟩ ?_
  intro i g
  have len : (R i).length<H := g
  have nw := s.white (by omega) nb g
  by_cases strike : i≠0 ∧ (R 0).length≤2 ∧ (R 0).length+3≤(R 2).length ∧
      (R 0).length+4≤(R 3).length
  · exact s.strike (by omega) hi nw strike.1 strike.2.1 strike.2.2.1 strike.2.2.2
  by_cases row : i≠2 ∧ (R 2).length=3 ∧ 4≤(R 3).length ∧ 4≤(R 4).length
  · exact fourth_row (by omega) hi s nw row.1 row.2.1 row.2.2.1 row.2.2.2
  by_cases cap : (R i).length+1=H
  · have eq : i=2 := by rcases fin5_cases i with rfl|rfl|rfl|rfl|rfl <;> omega
    subst i;exact s.cap hh hb hi g cap nb
  by_cases top : i=4 ∧ (R 4).length+2=2*b
  · obtain ⟨rfl,eq⟩ := top
    have short : (R 0).length<4 := by
      by_contra high;exact ready ⟨by omega,.inr (s.right 3 rfl (by omega))⟩
    exact s.cross hh hb hi g eq nw nb (by omega) (by omega)
  have l : Legal H (play R i .white) i := by rw [Legal,play_len_self];omega
  exact ⟨i,l,wait_safe hh hb hi (R:=after R i i) (s.next g l nw top)⟩
termination_by remaining H R
decreasing_by exact less s.valid g l

theorem second_short (hh : H%2=0) (hb : 5≤b) (hi : 2*b+2≤H)
    (f : Valid H (P a b u v d e)) (cap : 2*b+2+2*u=H) (hd : d≤1) (le : e<b) :
    Legal H (play (P a b u v d e) 1 .white) 3 ∧ Safe H (after (P a b u v d e) 1 3) := by
  have g : Legal H (P a b u v d e) 1 := by simp [Legal,P];omega
  have l : Legal H (play (P a b u v d e) 1 .white) 3 := by simp [Legal,play_len,P];omega
  have initial : ∀ c y, Exceptional (P a b u v d e) c y ∨ PotExc H (P a b u v d e) c y → Spot 0 c y := by
    intro c y k;have := special k;unfold Spot;omega
  refine ⟨l,wait_safe hh hb hi (R:=after (P a b u v d e) 1 3)
    ⟨play_valid (play_valid f g) l,toMove_play_black (toMove_play_white (turn ..) 1) 3,
      fun p => no_loss 1 (hasFour_play_other (by decide) p),?_,?_,?_,?_,?_,?_,?_,?_,
      ?_,?_,?_,?_,?_,?_,?_,advance initial g (by simp [P];omega)⟩⟩
  · simp [size,P]
  · simp [size,P];omega
  · simp [size,P]
  · simp [size,P];omega
  · simp [size,P]
  · simp [size,P]
  · simp [size,P]
  · simp [size,P];omega
  · intro y o;apply aim <;> simp [Aim,Held,P,pair_b,o];omega
  · intro y h o;apply keep;simp [Held,P,wall_b,h,o]
  · apply keep;simp [Held,P,wall_b]
  · intro y o;apply aim <;> simp [Aim,Held,P,mid_b,o];omega
  · by_cases zero : d=0
    · subst d;left;simp [Held,after,play_eq,play_ne,stone_append,P]
    · right;apply keep;simp [Held,P,right_b];omega
  · intro y gt o;apply aimB;apply wAim
    · simp [Aim,P];omega
    · simp
  · intro y o;apply aim <;> simp [Aim,Held,P,pair_b,o];omega

end Phase5.Slope.Lower
