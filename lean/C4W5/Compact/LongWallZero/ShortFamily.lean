import C4W5.Compact.LongWallZero.ShortHold
namespace Phase5.Slope.Bridge
open Connect4 (Player)
open Connect4.NarrowBoards C4W5
set_option maxHeartbeats 1800000
variable {a b d e u v m H : Nat} {R : B5} {i j : Fin 5}
open Grid (after)
open Relay
variable {q t : Nat}

namespace Short

theorem fourth (hh : H%2=0) (hb : 5≤b) (hi : 2*b+2≤H)
    (f : Valid H (P a b u v 0 e)) (lo : 1≤e) (le : e<b) :
    Legal H (play (P a b u v 0 e) 3 .white) 1 ∧ Safe H (after (P a b u v 0 e) 3 1) := by
  have fits := Phase5.fits.mp f
  have g : Legal H (P a b u v 0 e) 3 := by simp [Legal,P];omega
  have l : Legal H (play (P a b u v 0 e) 3 .white) 1 := by simp [Legal,play_len,P];omega
  have initial : ∀ c y, Exceptional (P a b u v 0 e) c y ∨ PotExc H (P a b u v 0 e) c y →
      Bottom c y := by
    intro c y k;have := special k;unfold Bottom;omega
  refine ⟨l,hold hh hb hi (R:=after (P a b u v 0 e) 3 1)
    ⟨play_valid (play_valid f g) l,toMove_play_black (toMove_play_white (turn ..) 3) 1,
      fun p => no_loss 3 (hasFour_play_other (by decide) p),?_,?_,?_,?_,?_,?_,?_,?_,
      ?_,?_,?_,?_,?_,?_,advance initial g (by simp [Bottom,P])⟩ ?_ (by simp [size,P];omega)⟩
  · simp [size,P]
  · simp [size,P];omega
  · simp [size,P]
  · simp [size,P]
  · simp [size,P]
  · simp [size,P]
  · simp [size,P]
  · simp [size,P];omega
  · intro y o;apply aim <;> simp [Aim,Held,P,pair_b,o];omega
  · intro y h o;apply keep;simp [Held,P,wall_b,h,o]
  · apply keep;simp [Held,P,wall_b]
  · intro y o;apply aim <;> simp [Aim,Held,P,mid_b,o];omega
  · intro y h o;simp [Aim,size,P];omega
  · intro y o;apply aim <;> simp [Aim,Held,P,pair_b,o];omega
  rintro rfl
  by_cases a : u=0
  · subst u;right;right;right
    simp [Held,after,play_eq,play_ne,stone_append,P]
  by_cases t : u=1
  · subst u;right;left;simp [Held,after,play_eq,play_ne,stone_append,P]
  right;right;left
  apply keep;simp [Held,P,wall_b];omega

end Short
end Phase5.Slope.Bridge
