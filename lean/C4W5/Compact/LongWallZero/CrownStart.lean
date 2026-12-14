import C4W5.Compact.LongWallZero.CrownGate

/-! Initialization of the tall-center invariant after 5 → 4. -/
namespace Phase5.Relay
open Connect4 (Player)
open Connect4.NarrowBoards C4W5
set_option maxHeartbeats 1250000
variable {b H : Nat} {R : B5} {i j : Fin 5}
open Grid (after)

variable {a u v : Nat}

def tip (b : Nat) := wb (b-1) ++ [Player.white]

@[simp] lemma tip_size (b : Nat) : (tip b).length = 2*(b-1)+1 := by simp [tip]

lemma tip_w (b y : Nat) : stone (tip b) y = some .white ↔
    y ≤ 2*(b-1) ∧ y%2=0 := by
  rw [tip,stone_append,wb_length]
  split_ifs <;> simp [pair_w] <;> omega

def High (a b u v : Nat) : B5 := ofCols (wb a) (wall b u) (mid v) (wb 1) (tip b)

lemma five_four_eq (a b u v) : after (P a b u v 0 (b-1)) 4 3 = High a b u v := by
  rw [after,P,play_ofCols_4,play_ofCols_3]; rfl

lemma begin_high (hb : 5≤b) (hi : 2*b+2≤H) (hv : b≤v+1)
    (f : Valid H (P a b u v 0 (b-1))) : Crown H b (High a b u v) := by
  have g : Legal H (P a b u v 0 (b-1)) 4 := by simp [Legal,P];omega
  have l : Legal H (play (P a b u v 0 (b-1)) 4 .white) 3 := by simp [Legal,P,play_ofCols_4];omega
  have tm : toMove (High a b u v) = .white := by
    rw [←five_four_eq]; exact toMove_play_black (toMove_play_white (turn ..) 4) 3
  have ft : Valid H (High a b u v) := by rw [←five_four_eq];exact play_valid (play_valid f g) l
  have m : Mark b (2*b-2) (High a b u v) := by
    intro i y h
    rcases fin5_cases i with rfl|rfl|rfl|rfl|rfl <;>
      simp [High,Low,pair_w,wall_w,mid_w,tip_w] at h ⊢ <;> omega
  have top : Top H (High a b u v) := by
    rintro i y _ _ _ ⟨p,q⟩
    rcases fin5_cases i with rfl|rfl|rfl|rfl|rfl <;>
      simp [High,pair_w,wall_w,mid_w,tip_w] at p q <;> omega
  have clean : Clean (High a b u v) := by
    rintro i y _ ⟨p,q,_⟩
    rcases fin5_cases i with rfl|rfl|rfl|rfl|rfl <;>
      simp [High,pair_w,wall_w,mid_w,tip_w] at p q <;> omega
  have sp : Sparse b H (High a b u v) := by
    intro i y z
    rcases fin5_cases i with rfl|rfl|rfl|rfl|rfl <;>
      simp [High,Exceptional,PotExc,Fixed,pair_w,wall_w,mid_w,tip_w] at z ⊢ <;> omega
  have right : Held (High a b u v) 4 3 := by
    change stone (tip b) 3 = some .black
    rw [tip,stone_append,wb_length,ite_eq_left (by omega),pair_b];omega
  have c : Core H b (High a b u v) := by
    refine ⟨ft,tm,quiet m clean (.inr (by simp [High];omega)),clean,top,⟨_,?_,?_,m⟩,?_,?_⟩
    all_goals simp [High,Held,wall_b] <;> omega
  refine ⟨c,⟨?_,?_,right⟩,m,sp,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  all_goals simp [High,Twinned,Aim,Held,pair_b,wall_b,mid_b] <;> intros <;> omega

end Phase5.Relay
