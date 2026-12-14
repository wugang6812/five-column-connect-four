import C4W5.Compact.LongWallZero.BridgeFive
namespace Phase5.Slope.Bridge
open Connect4 (Player)
open Connect4.NarrowBoards C4W5
set_option maxHeartbeats 1800000
variable {a b d e u v m H : Nat} {R : B5} {i j : Fin 5}
open Grid (after)
open Relay
variable {q t : Nat}


lemma Hold.cross (hh : H%2=0) (hb : 5≤b) (hi : 2*b+2≤H)
    (s : Hold H b R) (w : Wall b H R) (g : Legal H R 4)
    (edge : (R 4).length+2=2*b) (left : (R 0).length<6)
    (nw : ¬HasFour H (play R 4 .white) .white) : Respond H R 4 := by
  have h := s.third
  have x := s.fourth
  have min := s.min4
  have f := s.first
  by_cases lo : (R 2).length+3≤2*b
  · by_cases big : (R 2).length+1≤(R 3).length
    · exact row_done hb hi s nw edge rfl big lo
    exact lower_row hh hb hi s g edge nw rfl (by omega) lo
  by_cases reach : (R 0).length+4≤(R 3).length
  · exact strike hb hi s.wall (fun y l o => s.center y o (by omega))
      (fun y p _ o => s.marks y p o) f nw (by decide) (by omega) reach
  have small : (R 3).length≤6 := by omega
  have v := s.valid 2
  have l : Legal H (play R 4 .white) 2 := by simp [Legal,play_len];omega
  by_cases eq : (R 2).length+1=2*b
  · have t := s.rail hb g l edge nw (t:=2*b-2) (by omega)
    have line : Line b (2*b-2) (Land R) :=
      .inl ⟨by omega,s.hit eq,keep (s.right _ (by omega) (by omega)) ..⟩
    refine ⟨2,l,(win hh hb hi t line (.inl ⟨?_,?_,?_,?_,?_⟩) ?_ ?_).1⟩
    all_goals simp [Aim,Land,size];omega
  have a := s.rail hb g l edge nw (t:=2*b) (by omega)
  have p : Thin b H (Land R) := s.land hb g edge
  have m : Studs (Land R) := fun z h _ o => aim (s.marks z h o) 4 2 (by omega)
  have ev : (Land R 3).length%2=0 := by simpa [Land,size] using x
  have r : 2≤(Land R 3).length ∧ (Land R 3).length≤8 := by simp [Land,size];omega
  have y : (Land R 4).length+1=2*b := by simp [Land,size];omega
  by_cases large : 6≤b
  · exact ⟨2,l,race hh large hi a p m ev r y⟩
  have five : b=5 := by omega
  subst b
  by_cases force : H≠12 ∧ (R 1).length=12 ∧ Held R 1 11
  · exact s.force (by omega) nw force.2.1 force.2.2
  refine ⟨2,l,race_five hh hi (R:=Land R) a p m ev r (by omega) ?_⟩
  rcases w rfl with k|k|z|⟨e,t⟩
  · exact .inl (.inl k)
  · exact .inl (.inr (.inl (keep k ..)))
  · by_cases ht : 13≤(R 2).length
    · exact .inl (.inr (.inr (keep (s.center 12 rfl (by omega)) ..)))
    have q : (R 2).length+1=12 := by omega
    exact .inr ⟨by simpa [Land,size] using small,keep z ..,s.hit q⟩
  · exact .inl (.inl (by by_contra ne;exact force ⟨ne,e,t⟩))

theorem hold_safe (hh : H%2=0) (hb : 5≤b) (hi : 2*b+2≤H)
    {R : B5} (s : Hold H b R) (w : Wall b H R) : Safe H R := by
  by_cases nb : HasFour H R .black
  · exact safeFor_of_blackFour s.now nb
  have a := s.first
  have u := s.second
  have c := s.third
  have x := s.fourth
  have y := s.fifth
  have lim := s.bound
  have lo := s.min5
  by_cases left : 6≤(R 0).length
  · exact s.claim hh hb hi nb left (.inr (s.right 3 rfl (by omega)))
  refine safe_white_reply s.turn ⟨4,by unfold Legal;omega⟩ ?_
  intro i g
  have nw := s.white hb nb g
  have len : (R i).length<H := g
  by_cases cap : (R i).length+1=H
  · have k : i=2 := by rcases fin5_cases i with rfl|rfl|rfl|rfl|rfl <;> omega
    subst i;exact s.cap hh hb hi g cap nb
  by_cases edge : i=4 ∧ (R 4).length+2=2*b
  · obtain ⟨rfl,e⟩ := edge
    exact s.cross hh hb hi w g e (by omega) nw
  have l : Legal H (play R i .white) i := by rw [Legal,play_len_self];omega
  exact ⟨i,l,hold_safe hh hb hi (R:=after R i i) (s.next g l nw edge) (w.next i)⟩
termination_by remaining H R
decreasing_by exact less s.valid g l

end Phase5.Slope.Bridge
