import C4W5.Compact.LongWallZero.ShieldWing
/- Analytic generalization of the CrestThree and CrestFamily shield lemmas. -/
namespace Phase5.Slope.Shield
open Connect4 (Player)
open Connect4.NarrowBoards C4W5
set_option maxHeartbeats 3000000
variable {H p m n b a d u v e : Nat} {R : B5} {i j : Fin 5}
open Grid (after)
open Relay
variable [pinAt : Post]


/-- Three odd files, with a short right file. No restriction on
    the order in which White advances the three columns. -/
theorem three {R : B5} (s : Frame H p 0 R)
    (c : (R 2).length%2=1) (x : (R 3).length%2=1) (y : (R 4).length%2=1)
    (base : 3≤(R 3).length) (deep : 4≤p → 5≤(R 3).length) (bound : (R 4).length≤p+1)
    (a : Band R 2) (b : Band R 3) (r : Wing p R) : Victory H R := by
  by_cases nb : HasFour H R .black
  · exact victory_end s.now nb
  have h := s.hh
  have e := s.even
  have t := s.hi
  have w := s.first
  have u := s.second
  by_cases tall : p+6<(R 2).length
  · exact high s c x y (a _ (by omega) (by omega) (by omega)) (a _ (by omega) (by omega) tall)
      (b _ (by omega) (by omega)) (r _ (by omega) (by omega) (by omega))
  refine victory_reply s.valid s.turn ⟨4,by unfold Legal;omega⟩ ?_
  intro i g
  have len : (R i).length<H := g
  have nw := s.white nb g blank
  by_cases cap : (R i).length+1=H
  · have eq : i=3 := by rcases fin5_cases i with rfl|rfl|rfl|rfl|rfl <;> omega
    subst i
    have l : Legal H (play R 3 .white) 4 := by simp [Legal,play_len];omega
    have z := s.go g l nw (n:=1) (by unfold Extend;omega)
      (.inr ⟨by decide,by decide,.inl cap⟩)
    have held : ∀ k, 2≤k → k%2=0 → k≤p+6 → Held (after R 3 4) 3 k :=
      fun k l o h => keep (b k l o (by omega)) ..
    refine ⟨4,l,run (R:=after R 3 4) z ?_ ?_ ?_ (held _ (by omega) (by omega) (by omega))
      (held _ (by omega) (by omega) (by omega)) (aim (a _ (by omega) (by omega)) 3 4 (by omega))
      (aim (a _ (by omega) (by omega)) 3 4 (by omega))
      (.inl (held _ (by omega) (by omega) le_rfl)) ?_ ?_⟩
    all_goals simp [size,Aim];omega
  by_cases edge : i=4 ∧ (R 4).length=p+1
  · obtain ⟨rfl,k⟩ := edge
    exact ⟨3,fork s c x base deep (by omega) a b r g nw k⟩
  have l : Legal H (play R i .white) i := by rw [Legal,play_len_self];omega
  refine ⟨i,l,three (R:=after R i i) (s.same g l nw) ?_ ?_ ?_
    (base.trans (grown ..)) (fun h => (deep h).trans (grown ..)) ?_ (a.next c i) (b.next x i) (r.next y i)⟩
  all_goals rw [size];split <;> omega
termination_by remaining H R
decreasing_by exact less s.valid g l

end Phase5.Slope.Shield

namespace Phase5.Slope.Shield
open Connect4 (Player)
open Connect4.NarrowBoards C4W5
set_option maxHeartbeats 3000000
variable {H p m n b a d u v e : Nat} {R : B5} {i j : Fin 5}
open Grid (after)
open Relay


/-- Two boundary moves give the same winning position class.
    Neither a comparison with the center nor an upper bound on d
    is required. -/
theorem early_swap (hh : H%2=0) (hb : 5≤b) (_hi : 2*b+2≤H)
    (hd : 2≤d) (he : e+3≤b) (lead : e<d) (f : Valid H (P a b u v d e))
    (g : Legal H (P a b u v d e) i)
    (gate : (i=1 ∧ j=4 ∧ 2*b+2+2*u=H) ∨ (i=4 ∧ j=1)) :
    Legal H (play (P a b u v d e) i .white) j ∧ Victory H (after (P a b u v d e) i j) := by
  have bd := fits.mp f
  have l : Legal H (play (P a b u v d e) i .white) j := by
    rcases gate with ⟨rfl,rfl,_⟩|⟨rfl,rfl⟩ <;> simp [Legal,play_len,P] <;> omega
  letI pinAt : Post := ⟨2*e+1⟩
  have row : pinAt.row=2*e+1 := rfl
  let p := 2*b-6
  have eq : p+6=2*b := by unfold p;omega
  have initial : ∀ c y, Exceptional (P a b u v d e) c y ∨ PotExc H (P a b u v d e) c y →
      Mark p 0 c y := by
    intro c y h;have := special h;left;unfold Low;omega
  have st : Frame H p 0 (after (P a b u v d e) i j) := by
    refine ⟨play_valid (play_valid f g) l,toMove_play_black (toMove_play_white (turn ..) i) j,
      fun k => no_loss i (hasFour_play_other (by decide) k),by omega,by omega,hh,
      ?_,?_,?_,?_,keep ?_ ..,keep ?_ ..,keep ?_ ..,keep ?_ ..,fun big => keep ?_ ..,?_,advance initial g ?_⟩
    · simp [size,P,show 0≠i by omega,show 0≠j by omega]
    · rcases gate with ⟨rfl,rfl,_⟩|⟨rfl,rfl⟩ <;> simp [size,P] <;> omega
    · apply aim <;> simp [Aim,Held,P,pair_b];omega
    · intro y h o;apply keep;simp [Held,P,wall_b,o];omega
    · simp [Held,P,wall_b,eq]
    · simp [Held,P,mid_b]
    · simp [Held,P,mid_b];omega
    · simp [Held,P,right_b];omega
    · simp [Held,P,right_b];omega
    · intro hp
      unfold Extra at hp
      refine ⟨keep ?_ ..,keep ?_ ..,keep ?_ ..⟩
      · simp [Held,P,wall_b];omega
      · simp [Held,P,right_b];omega
      · simp [Held,P,right_b];omega
    · intro ne h
      rcases gate with ⟨rfl,rfl,k⟩|⟨rfl,rfl⟩
      · simp [P] at h;omega
      · left;simp [Low,P,Extra];omega
  refine ⟨l,three st ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_⟩
  · simp [size,P,show 2≠i by omega,show 2≠j by omega]
  · simp [size,P,show 3≠i by omega,show 3≠j by omega]
  · rcases gate with ⟨rfl,rfl,_⟩|⟨rfl,rfl⟩ <;> simp [size,P]
  · simp [size,P,show 3≠i by omega,show 3≠j by omega];omega
  · simp [size,P,show 3≠i by omega,show 3≠j by omega];omega
  · rcases gate with ⟨rfl,rfl,_⟩|⟨rfl,rfl⟩ <;> simp [size,P] <;> omega
  · intro y h o;apply aim <;> simp [Aim,Held,P,mid_b,o];omega
  · intro y h o;apply aim <;> simp [Aim,Held,P,right_b,o] <;> omega
  · intro y h k o;simp [Aim,size,P] at k ⊢;split_ifs at * <;> omega

end Phase5.Slope.Shield
