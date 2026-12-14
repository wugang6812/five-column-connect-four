import C4W5.Compact.LongWallZero.SlopeShort
import C4W5.Compact.LongWallZero.RoofFamily
namespace Phase5.Slope
open Connect4 (Player)
open Connect4.NarrowBoards C4W5
set_option maxHeartbeats 1800000
variable {a b d e u v m H : Nat} {R : B5} {i j : Fin 5}
open Grid (after)
open Relay

lemma no_loss (i : Fin 5) : ¬HasFour H (play (P a b u v d e) i .white) .white := by
  intro bad
  have h := hasFour_play_mono bad i .black
  have step (n : Nat) : wb n ++ [Player.white] ++ [Player.black] = wb (n+1) := by
    rw [wb_succ,List.append_assoc]; rfl
  rcases fin5_cases i with rfl|rfl|rfl|rfl|rfl
  · rw [P,play_ofCols_0,play_ofCols_0,step] at h
    exact Phase5.quiet H (a+1) b u v d e .white h
  · have up : wall b u ++ [Player.white] ++ [Player.black] = wall b (u+1) := by
      simp [wall,wb_succ]
    rw [P,play_ofCols_1,play_ofCols_1,up] at h
    exact Phase5.quiet H a b (u+1) v d e .white h
  · have up : mid v ++ [Player.white] ++ [Player.black] = mid (v+1) := by
      unfold mid; rw [wb_succ (v+1)]; simp
    rw [P,play_ofCols_2,play_ofCols_2,up] at h
    exact Phase5.quiet H a b u (v+1) d e .white h
  · have up : right d ++ [Player.white] ++ [Player.black] = right (d+1) := by
      simp [right,wb_succ]
    rw [P,play_ofCols_3,play_ofCols_3,up] at h
    exact Phase5.quiet H a b u v (d+1) e .white h
  · rw [P,play_ofCols_4,play_ofCols_4,step] at h
    exact Phase5.quiet H a b u v d (e+1) .white h

lemma setup (hi : 2*b+2≤H) (hd : d<b) (high : b≤v+1) (f : Valid H (P a b u v d e))
    (g : Legal H (P a b u v d e) i) (sel : Mid i ∨ i=4)
    (how : (m=0 ∧ (P a b u v d e i).length+1=H) ∨
      (i=4 ∧ m=e+1 ∧ m≤b)) :
    Legal H (play (P a b u v d e) i .white) 3 ∧ Base H b m (after (P a b u v d e) i 3) ∧
    Aim (after (P a b u v d e) i 3) 3 (2*b-1) := by
  have l : Legal H (play (P a b u v d e) i .white) 3 := by
    rcases sel with (rfl|rfl)|rfl <;> simp [Legal,play_len,P] <;> omega
  refine ⟨l,⟨play_valid (play_valid f g) l,toMove_play_black (toMove_play_white (turn ..) i) 3,
    fun h => no_loss i (hasFour_play_other (by decide) h),?_,?_,?_,?_,?_,?_,by omega⟩,?_⟩
  · rcases sel with (rfl|rfl)|rfl <;> simp [size,P]
  · apply aim <;> simp [Aim,Held,P,pair_b]; omega
  · intro y h o;apply keep;simp [Held,P,wall_b,h,o]
  · apply keep;simp [Held,P,wall_b]
  · intro y h o;apply keep;simp [Held,P,mid_b,o];omega
  · have z : ∀ c y, Exceptional (P a b u v d e) c y ∨ PotExc H (P a b u v d e) c y → Spot m c y := by
      intro c y t
      have := special t
      unfold Spot;omega
    intro c y h
    change Spot m c y
    rcases h with k|pot
    · rcases exceptional_play k with k|⟨_,_,bad,_⟩
      · rcases exceptional_play k with k|⟨rfl,r,_,low⟩
        · exact z c y (.inl k)
        · exact z _ _ (.inr ⟨r,g,low⟩)
      · contradiction
    by_cases one : c=3
    · subst c;exact False.elim (not_exc_top_black pot)
    by_cases three : c=i
    · subst c
      have := pot.2.1
      have hit := pot.1
      rw [size,ite_eq_left rfl,ite_eq_right one] at this hit
      rcases how with kk|⟨rfl,eq,_⟩
      · omega
      · simp [P] at hit;unfold Spot;omega
    · unfold PotExc after at pot
      rw [play_ne _ _ _ _ one,play_ne _ _ _ _ three] at pot
      exact z c y (.inr pot)
  · apply aimB;apply wAim
    · simp [Aim,P];omega
    · unfold Mid at sel;omega

lemma low_marks (sel : Mid i ∨ i=4) (low : d≤1) :
    Marks (after (P a b u v d e) i 3) := by
  intro y k
  apply aimB;apply wAim
  · simp [Aim,P];omega
  · unfold Mid at sel;omega

end Phase5.Slope
