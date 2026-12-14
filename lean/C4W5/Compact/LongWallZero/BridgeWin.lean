import C4W5.Compact.LongWallZero.BridgeRail
namespace Phase5.Slope.Bridge
open Connect4 (Player)
open Connect4.NarrowBoards C4W5
set_option maxHeartbeats 1800000
variable {a b d e u v m H : Nat} {R : B5} {i j : Fin 5}
open Grid (after)
open Relay
variable {q t : Nat}


def Side (b t : Nat) (R : B5) :=
  ((R 3).length%2=0 ∧ 2≤(R 3).length ∧ (R 3).length≤8 ∧
   (R 3).length+4≤2*b ∧ (R 4).length=t+1) ∨
  ((R 3).length%2=1 ∧ (R 4).length%2=0)

theorem win (hh : H%2=0) (hb : 5≤b) (hi : 2*b+2≤H)
    {R : B5} (s : Rail H b t R) (line : Line b t R) (side : Side b t R)
    (target : Aim R 3 t) (low : Aim R 3 (2*b-2)) : Victory H R := by
  by_cases nb : HasFour H R .black
  · exact victory_end s.now nb
  have ht : Target b t := line.imp (fun h => h.1) (fun h => h.1)
  have bound : t+2=2*b ∨ t=2*b := ht
  unfold Side at side
  have room : (R 3).length<t := by
    by_contra bad
    exact nb (s.done hb hi line (target (by omega)))
  have f := s.first
  have h2 := s.second
  have h3 := s.third
  refine victory_reply s.valid s.turn ⟨3,by unfold Legal;omega⟩ ?_
  intro i g
  have len : (R i).length<H := g
  have nw := s.white hb ht nb g ⟨room,by omega,low⟩
  obtain ⟨j,l,sel⟩ : ∃ j, Legal H (play R i .white) j ∧
      ((i=j ∧ ((R 3).length%2=1 ∨ (i≠4 ∧ (i≠3 ∨ (R 3).length=2)))) ∨
       ((R 3).length%2=0 ∧ ((i=3 ∧ j=4 ∧ 4≤(R 3).length) ∨ (i=4 ∧ j=3)))) := by
    by_cases sw : (R 3).length%2=0 ∧ (i=4 ∨ (i=3 ∧ 4≤(R 3).length))
    · rcases sw with ⟨_,rfl|⟨rfl,_⟩⟩
      · exact ⟨3,by simp [Legal,play_len];omega,by omega⟩
      · exact ⟨4,by simp [Legal,play_len];omega,by omega⟩
    refine ⟨i,?_,by omega⟩
    rw [Legal,play_len_self]
    rcases fin5_cases i with rfl|rfl|rfl|rfl|rfl <;> omega
  have next : Rail H b t (after R i j) := by
    apply s.step g l nw (by omega)
    intro ne ht
    rcases sel with ⟨eq,_⟩|⟨_,⟨rfl,rfl,_⟩|⟨rfl,rfl⟩⟩ <;> unfold Flag <;> omega
  refine ⟨j,l,win hh hb hi (R:=after R i j) next (line.next i j) ?_
    (aim target i j (by omega)) (aim low i j (by omega))⟩
  unfold Side;simp only [size];split_ifs <;> omega
termination_by remaining H R
decreasing_by all_goals exact less s.valid g l

end Phase5.Slope.Bridge
