import C4W5.Compact.LongWallZero.SlopeTiny
namespace Phase5.Slope
open Connect4 (Player)
open Connect4.NarrowBoards C4W5
set_option maxHeartbeats 1800000
variable {a b d e u v m H : Nat} {R : B5} {i j : Fin 5}
open Grid (after)
open Relay

theorem cap_range (hh : H%2=0) (hb : 5≤b) (hi : 2*b+2≤H)
    (dom : e<b ∧ (d≤1 ∨ e<d)) (hd : d<b) (high : b≤v+1)
    (f : Valid H (P a b u v d e)) (g : Legal H (P a b u v d e) i)
    (p : Mid i) (cap : (P a b u v d e i).length+1=H) :
    Respond H (P a b u v d e) i := by
  by_cases early : e<d
  · obtain ⟨l,w⟩ := cap_early hh hb hi hd high f g p cap early
    exact ⟨3,l,w.1⟩
  by_cases big : 2≤e
  · exact cap_short hh hb hi (by omega) high f g p cap big (by omega)
  obtain ⟨l,s,_⟩ := setup hi hd high f g (.inl p) (m:=0) (.inl ⟨rfl,cap⟩)
  by_cases pos : d=1
  · refine ⟨3,l,one hh hb hi s (mid_cross p) ?_ ?_ (low_marks (.inl p) (by omega))⟩
    all_goals rcases p with rfl|rfl <;> simp [P,size] <;> omega
  have zero : d=0 := by omega
  subst d
  refine ⟨3,l,tiny hh hb hi s (mid_cross p) ?_ ?_ ?_ ?_ ?_ ?_⟩
  · rcases p with rfl|rfl <;> simp [P] at cap <;> simp [P,size] <;> omega
  · rcases p with rfl|rfl <;> simp [P,size]
  · rcases p with rfl|rfl <;> simp [P,size] <;> omega
  · rcases p with rfl|rfl <;> simp [Held,after,play_eq,play_ne,stone_append,P]
  · intro t o;apply aim <;> simp [Aim,Held,P,pair_b,o];omega
  · intro t o;apply aim <;> simp [Aim,Held,P,pair_b,o];omega

theorem cap_middle (hh : H%2=0) (hb : 5≤b) (hi : 2*b+2≤H)
    (dom : Box b a d e) (hd : d<b) (high : b≤v+1)
    (f : Valid H (P a b u v d e)) (g : Legal H (P a b u v d e) i)
    (p : Mid i) (cap : (P a b u v d e i).length+1=H) :
    Respond H (P a b u v d e) i := by
  exact cap_range hh hb hi (by unfold Box at dom;omega) hd high f g p cap

theorem third_resolved (hh : H%2=0) (hb : 5≤b) (hi : 2*b+2≤H)
    (dom : Box b a d e) (hd : d<b)
    (f : Valid H (P a b u v d e)) (cap : 4+2*v=H) :
    Respond H (P a b u v d e) 2 := by
  exact cap_middle hh hb hi dom hd (by omega) f (by simp [Legal,P];omega) (.inr rfl)
    (by simp [P];omega)

end Phase5.Slope
