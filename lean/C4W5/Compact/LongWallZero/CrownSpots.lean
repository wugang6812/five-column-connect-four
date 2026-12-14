import C4W5.Compact.LongWallZero.CrownClaim

/-! Track only places where White has no black support. Covering and
    two-file cap exchanges never enlarge that set. -/
namespace Phase5.Relay
open Connect4 (Player)
open Connect4.NarrowBoards C4W5
set_option maxHeartbeats 1250000
variable {b H : Nat} {R : B5} {i j : Fin 5}
open Grid (after)

def Fixed (b : Nat) (i : Fin 5) (y : Nat) : Prop :=
  (i≠2 ∧ y=0) ∨ (i=4 ∧ y+1=2*b)

def Sparse (b H : Nat) (R : B5) : Prop :=
  ∀ i y, Exceptional R i y ∨ PotExc H R i y → Fixed b i y

lemma Sparse.move (s : Sparse b H R) (g : Legal H R i)
    {c : Fin 5} {y : Nat} (z : Exceptional (after R i j) c y ∨ PotExc H (after R i j) c y) :
    Fixed b c y ∨ (c=i ∧ i≠j ∧ (R i).length+1<H ∧ y=(after R i j c).length) := by
  rcases z with ⟨p,q⟩|pot
  · left
    have u := old p
    have v : y=0 ∨ stone (play R i .white c) (y-1) = some .white := q.imp_right old
    by_cases eq : c=i
    · subst c
      have ht := stone_bound _ _ _ u
      rw [play_len_self] at ht
      rw [play_eq] at u v
      by_cases endAt : y=(R i).length
      · apply s _ _; right
        refine ⟨endAt,g,?_⟩
        rcases v with e|e
        · left; omega
        · by_cases zero : y=0
          · left; omega
          right
          rw [stone_append,ite_eq_left (by omega),endAt] at e; exact e
      · rw [stone_append,ite_eq_left (by omega)] at u v
        exact s _ _ (.inl ⟨u,v⟩)
    · rw [play_ne _ _ _ _ eq] at u v
      exact s _ _ (.inl ⟨u,v⟩)
  · by_cases cj : c=j
    · subst c; exact False.elim (not_exc_top_black pot)
    by_cases ci : c=i
    · subst c
      have ht := pot.2.1
      rw [size,ite_eq_left rfl,ite_eq_right cj] at ht
      exact .inr ⟨rfl,cj,ht,pot.1⟩
    · unfold PotExc after at pot
      rw [play_ne _ _ _ _ cj,play_ne _ _ _ _ ci] at pot
      exact .inl (s _ _ (.inr pot))

lemma Sparse.next (s : Sparse b H R) (g : Legal H R i) (m : i=j ∨ (R i).length+1=H) :
    Sparse b H (after R i j) := by
  intro c y z
  rcases s.move g z with k|⟨_,ne,l,_⟩
  · exact k
  · omega

lemma free_top (s : ∀ i y, Exceptional R i y ∨ PotExc H R i y → Spots b R i y)
    (c : Fin 5) : ¬ TopThree R c := by
  rintro ⟨h,x,y,z⟩
  have l := s c ((R c).length-1) (.inl ⟨x,.inr (by rwa [show (R c).length-1-1=(R c).length-2 by omega])⟩)
  have m := s c ((R c).length-2) (.inl ⟨y,.inr (by rwa [show (R c).length-2-1=(R c).length-3 by omega])⟩)
  unfold Spots at l m
  by_cases eq : c=3
  · subst c; omega
  · omega

theorem switch_claim (hh : H%2=0) (hb : 5≤b) (hi : 2*b+2≤H)
    (s : Core H b R) (a : Anchors b R) (e : Sparse b H R)
    (m : Mark b (2*b-2) R) (right : 2*b-1≤(R 4).length)
    (first : Held R 0 3) (small : (R 3).length≤6) (even : (R 3).length%2=0)
    (g : Legal H R 3) (l : Legal H (play R 3 .white) 4) : Safe H (after R 3 4) := by
  have x := a.center (2*b) (by omega) (by omega)
  have high := stone_bound _ _ _ x
  have ok := (safe_round s x (by omega) g l m (by omega) (by omega) (fun _ => .inl (by omega))).1
  by_cases w : HasFour H (after R 3 4) .black
  · exact safeFor_of_blackFour ok w
  have spots : ∀ c y, Exceptional (after R 3 4) c y ∨ PotExc H (after R 3 4) c y →
      Spots b (after R 3 4) c y := by
    intro c y z
    rcases e.move g z with (k|k)|⟨eq,_,_,hit⟩
    · exact .inl k
    · exact .inr (.inl k)
    · subst c; exact .inr (.inr ⟨rfl,hit⟩)
  refine claim_safe hh 3 (toMove_play_black (toMove_play_white s.turn 3) 4) ok w
    (play_valid (play_valid s.valid g) l) (by simp [size]; omega)
    (fun c _ => free_top spots c) ?_
  intro c y z
  exact claim_lines hb hi (a.next 3 4) (keep first 3 4)
    (by simp [size];omega) (by simp [size];omega) (spots c y z)

end Phase5.Relay
