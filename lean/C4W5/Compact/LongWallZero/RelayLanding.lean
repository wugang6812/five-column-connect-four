import C4W5.Compact.LongWallZero.RelayFront

/-! Application to White in file five, Black in file three.
    There is no restriction on the size of the upper part of the board. -/
namespace Phase5.Relay
open Connect4 (Player)
open Connect4.NarrowBoards C4W5
set_option maxHeartbeats 1000000
variable {b H k : Nat} {R : B5}

open Grid (after)
variable {a u v d : Nat}

def Landing (a b u v d : Nat) := after (P a b u v d (b-1)) 4 2

lemma setup_at {q : Nat} (lo : 2≤q) (c3 : q≤4+2*v) (c5 : q+2≤2*b)
    (hb : 3≤b) (hi : 2*b+2≤H) (hv : v+2≤b)
    (f : Valid H (P a b u v d (b-1))) : Front H b (Landing a b u v d) ∧ Mark b q (Landing a b u v d) := by
  let R := P a b u v d (b-1)
  let T := Landing a b u v d
  have bd := fits.mp f
  have g : Legal H R 4 := by simp [Legal,R,P]; omega
  have l : Legal H (play R 4 .white) 2 := by
    simp [Legal,R,P,play_ofCols_4]; omega
  have tm : toMove T = .white := toMove_play_black (toMove_play_white (turn ..) 4) 2
  have ft : Valid H T := play_valid (play_valid f g) l
  have m : Mark b q R := by
    intro i y h
    rcases fin5_cases i with rfl|rfl|rfl|rfl|rfl <;>
      simp [R,P,Low,pair_w,wall_w,mid_w,right_w] at h ⊢ <;> omega
  have z : Top H R := by
    rintro i y _ _ eq ⟨p,q⟩
    rcases fin5_cases i with rfl|rfl|rfl|rfl|rfl <;>
      simp [R,P,pair_w,wall_w,mid_w,right_w] at p q eq <;> omega
  have c : Clean R := fun i y _ => no_triple i y .white
  have cw := cleanW c z g
  have clean : Clean T := by
    rintro i y pos ⟨p,q,r⟩
    exact cw i y pos ⟨old p,old q,old r⟩
  have mw := raiseW m 4 (by simp [Low,P,R])
  have mark : Mark b q T := fun i y h => mw _ _ (old h)
  have sh : Short b T := by
    left; simp [T,Landing,size,P]; omega
  have top : Top H T := by
    rintro i y _ _ eq ⟨p,q⟩
    have p' := old (R:=play R 4 .white) (i:=2) p
    have q' := old (R:=play R 4 .white) (i:=2) q
    rcases fin5_cases i with rfl|rfl|rfl|rfl|rfl <;>
      simp [R,T,Landing,size,P,play_ofCols_4,pair_w,wall_w,mid_w,right_w,stone_append] at p' q' eq <;>
      first | omega | (split_ifs at p' q' <;> simp_all [pair_w]; omega)
  have wall : Held T 1 (2*b) := by
    apply keep
    simp [Held,P,wall_b]
  have shape : Core H b T :=
    ⟨ft,tm,quiet mark clean sh,clean,top,
      ⟨q,by simp [T,Landing,size,P]; omega,by simp [T,Landing,size,P]; omega,mark⟩,
      by simp [T,Landing,size,P],wall⟩
  refine ⟨?_,mark⟩
  refine ⟨shape,⟨?_,?_,?_,?_,?_⟩,?_,?_,?_,?_,?_⟩
  · unfold Landing after Aim Held
    rw [P,play_ofCols_4,play_ofCols_2]
    simp [stone_append]
    split_ifs <;> first | omega | (intro; rfl)
  · apply aim
    · simp [Aim,Held,P,right_b]; omega
    · simp [P]; omega
  · apply keep
    simp [Held,P,pair_b]; omega
  · apply aim
    · simp [Aim,Held,P,right_b]; omega
    · simp [P]; omega
  · intro _
    apply aim
    · simp [Aim,P]
    · simp [P]; omega
  all_goals simp [Landing,size,P] <;> omega

lemma setup (hb : 3≤b) (hi : 2*b+2≤H) (hv : v+2≤b)
    (f : Valid H (P a b u v d (b-1))) : Front H b (Landing a b u v d) :=
  (setup_at (q:=2) (by omega) (by omega) (by omega) hb hi hv f).1

theorem landing (hh : H%2=0) (hb : 3≤b) (hi : 2*b+2≤H) (hv : v+2≤b)
    (f : Valid H (P a b u v d (b-1))) (ob : Pending H b (Landing a b u v d)) :
    Safe H (Landing a b u v d) := reduce hh hb hi (setup hb hi hv f) ob

theorem immediate (hh : H%2=0) (hb : 3≤b) (hi : 2*b+2≤H) (eq : v+2=b)
    (f : Valid H (P a b u v d (b-1))) :
    Legal H (play (P a b u v d (b-1)) 4 .white) 2 ∧ Safe H (Landing a b u v d) := by
  refine ⟨by simp [Legal,P,play_ofCols_4]; omega, ready_safe hh hb hi (setup hb hi (by omega) f) ?_⟩
  left; simp [Landing,size,P]; omega

end Phase5.Relay
