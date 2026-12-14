import C4W5.Compact.LongWallZero.RoofPivot

/-! Initialize the common invariant after a cap in the middle three files
    or the crossing of the fifth file. -/
namespace Phase5.Roof
open Connect4 (Player)
open Connect4.NarrowBoards C4W5
set_option maxHeartbeats 1250000
variable {b H : Nat} {R : B5} {i j : Fin 5}
open Grid (after)
open Relay

variable {a u v d e : Nat}

def Swap (i j : Fin 5) := (i=3 ∧ j=1) ∨ (i=1 ∧ j=3) ∨ (i=2 ∧ j=1) ∨ (i=4 ∧ j=2)

lemma setup (hb : 3≤b) (hi : 2*b+2≤H) (hd : b≤d)
    (f : Valid H (P a b u v d e)) (move : Swap i j)
    (cap : (P a b u v d e i).length+1=H ∨ (i=4 ∧ (P a b u v d e i).length+2=2*b)) (l : Legal H (play (P a b u v d e) i .white) j) :
    Base H b (after (P a b u v d e) i j) := by
  let T := P a b u v d e
  let S := play T i .white
  have g : Legal H T i := by unfold Legal T;omega
  have before : Mask b T := by
    intro c y p
    rcases fin5_cases c with rfl|rfl|rfl|rfl|rfl <;>
      simp [Light,T,P,pair_w,wall_w,mid_w,right_w] at p ⊢ <;> omega
  have m : Mask b S := by
    intro c y p
    by_cases eq : c=i
    · subst c
      unfold S at p;rw [play_eq,stone_append] at p
      split at p
      · exact before _ _ p
      · split at p
        · subst y
          rcases move with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;>
            simp [Light,T,P] <;> omega
        · contradiction
    · unfold S at p
      rw [play_ne _ _ _ _ eq] at p
      exact before _ _ p
  have z : ∀ c y, Exceptional T c y ∨ PotExc H T c y → Spot b c y := by
    intro c y t
    have := special t
    left;omega
  have q : ∀ c y, Exceptional S c y → Spot b c y := by
    intro c y t
    rcases exceptional_play t with k|⟨rfl,r,_,low⟩
    · exact z c y (.inl k)
    · exact z _ y (.inr ⟨r,g,low⟩)
  have nw : ¬ HasFour H S .white := stop hb m q (fun h =>
    Phase5.quiet _ _ _ _ _ _ _ .black (hasFour_play_other (by decide) h))
  refine ⟨play_valid (play_valid f g) l,toMove_play_black (toMove_play_white (turn ..) i) j,
    fun h => nw (hasFour_play_other (by decide) h),fun _ _ h => m _ _ (old h),?_,?_,?_,?_,?_,?_⟩
  · intro c y h
    rcases h with k|pot
    · rcases exceptional_play k with k|⟨_,_,bad,_⟩
      · exact q c y k
      · contradiction
    by_cases one : c=j
    · subst c;exact False.elim (not_exc_top_black pot)
    by_cases three : c=i
    · subst c
      have := pot.2.1
      have hit := pot.1
      rw [size,ite_eq_left rfl,ite_eq_right one] at this hit
      unfold Spot;omega
    · unfold PotExc after at pot
      rw [play_ne _ _ _ _ one,play_ne _ _ _ _ three] at pot
      exact z c y (.inr pot)
  · rcases move with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> simp [size,P]
  · rw [size];simp [P];omega
  · apply keep;simp [Held,P,wall_b]
  · apply keep;simp [Held,P,right_b];omega
  · apply keep;simp [Held,P,right_b];omega

theorem cap_four (hb : 3≤b) (hi : 2*b+2≤H) (cap : 2+2*d=H) (bound : e<b)
    (f : Valid H (P a b u v d e)) :
    Legal H (play (P a b u v d e) 3 .white) 1 ∧ Victory H (after (P a b u v d e) 3 1) := by
  have bd := fits.mp f
  have l : Legal H (play (P a b u v d e) 3 .white) 1 := by simp [Legal,P,play_ofCols_3];omega
  refine ⟨l,await_fifth (by omega) hb hi (setup hb hi (by omega) f (.inl ⟨rfl,rfl⟩)
    (.inl (by simp [P];omega)) l) ?_ ?_ ?_ ?_ ?_ ?_ ?_⟩
  · simp [size,P];omega
  · simp [size,P];omega
  · simp [size,P]
  · simp [size,P]
  · simp [size,P];omega
  · apply aim
    · simp [Aim,Held,P,mid_b]
    · simp [P];omega
  · apply aim
    · simp [Aim,Held,P,pair_b];omega
    · simp [P];omega


theorem cap_two (hb : 3≤b) (hi : 2*b+2≤H) (cap : 2*b+2+2*u=H)
    (hd : b≤d) (bound : e<b) (f : Valid H (P a b u v d e)) :
    Legal H (play (P a b u v d e) 1 .white) 3 ∧ Victory H (after (P a b u v d e) 1 3) := by
  have bd := fits.mp f
  have l : Legal H (play (P a b u v d e) 1 .white) 3 := by simp [Legal,P,play_ofCols_1];omega
  refine ⟨l,await_fifth (by omega) hb hi (setup hb hi hd f (.inr (.inl ⟨rfl,rfl⟩))
    (.inl (by simp [P];omega)) l) ?_ ?_ ?_ ?_ ?_ ?_ ?_⟩
  · simp [size,P];omega
  · simp [size,P];omega
  · simp [size,P]
  · simp [size,P]
  · simp [size,P];omega
  · apply aim
    · simp [Aim,Held,P,mid_b]
    · simp [P];omega
  · apply aim
    · simp [Aim,Held,P,pair_b];omega
    · simp [P];omega

end Phase5.Roof
