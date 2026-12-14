import C4W5.Compact.LongWallZero.BridgeTop
namespace Phase5.Slope.Bridge
open Connect4 (Player)
open Connect4.NarrowBoards C4W5
set_option maxHeartbeats 1800000
variable {a b d e u v m H : Nat} {R : B5} {i j : Fin 5}
open Grid (after)
open Relay
variable {q t : Nat}


def Studs (R : B5) := ∀ y, 3≤y → y≤7 → y%2=1 → Aim R 3 y

theorem race (hh : H%2=0) (hb : 6≤b) (hi : 2*b+2≤H)
    {R : B5} (s : Rail H b (2*b) R) (thin : Thin b H R) (m : Studs R)
    (ev : (R 3).length%2=0) (range : 2≤(R 3).length ∧ (R 3).length≤8)
    (edge : (R 4).length+1=2*b) : Safe H R := by
  by_cases nb : HasFour H R .black
  · exact safeFor_of_blackFour s.now nb
  have f := s.first
  have u := s.second
  have c := s.third
  refine safe_white_reply s.turn ⟨4,by unfold Legal;omega⟩ ?_
  intro i g
  have len : (R i).length<H := g
  have nw := s.white (by omega) (.inr rfl) nb g ⟨by omega,by omega,by unfold Aim;omega⟩
  have l : Legal H (play R i .white) i := by
    rw [Legal,play_len_self];rcases fin5_cases i with rfl|rfl|rfl|rfl|rfl <;> omega
  have a := s.step g l nw (.inl rfl) (by omega)
  by_cases five : i=4
  · subst i
    have z : Held (after R 4 4) 4 (2*b) := by
      unfold Held after;rw [play_eq,stone_append,play_len_self];split_ifs <;> first | rfl | omega
    refine ⟨4,l,(win hh (by omega) hi (R:=after R 4 4) a (.inr ⟨rfl,.inl z⟩)
      (.inl ⟨?_,?_,?_,?_,?_⟩) ?_ ?_).1⟩
    all_goals simp [Aim,size];omega
  by_cases top : i=3 ∧ (R 3).length=8
  · obtain ⟨rfl,h⟩ := top
    by_cases left : 6≤(R 0).length
    · exact to_four hh (by omega) hi s thin h edge left g nw
    exact strike (by omega) hi s.wall (fun y r o => s.center y (by omega) o)
      m f nw (by decide) (by omega) (by omega)
  refine ⟨i,l,race hh hb hi (R:=after R i i) a (thin.next g)
      (fun y p q o => aim (m y p q o) i i (by omega)) ?_ ?_ ?_⟩
  all_goals rw [size];split <;> omega
termination_by remaining H R
decreasing_by all_goals exact less s.valid g l

end Phase5.Slope.Bridge
