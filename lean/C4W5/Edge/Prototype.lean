import experiments.NarrowBoards
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.FinCases
import Mathlib.Algebra.BigOperators.Fin

/- A ceiling-independent counterstrategy on real five-column boards.
   In this file coordinates and row parities refer to the bottom row zero. -/
namespace Grand
open Connect4 (Player opponent)
open Connect4.NarrowBoards

set_option maxHeartbeats 3000000

def dark (x y : Int) : Prop :=
  if x = 2 ∨ ((x = 0 ∨ x = 4) ∧ 2 ≤ y) ∨ ((x = 1 ∨ x = 3) ∧ 4 ≤ y)
  then y % 2 = 0 else y % 2 = 1

instance (x y : Int) : Decidable (dark x y) := by unfold dark; infer_instance
def ink (x y : Nat) : Player := if dark x y then .black else .white
def word (x n : Nat) : List Player := List.ofFn (fun j : Fin n => ink x j.val)
def board (h : Fin 5 → Nat) : Board 5 := fun c => word c.val (h c)

@[simp] theorem word_length (x n : Nat) : (word x n).length = n := by simp [word]
theorem word_next (x n : Nat) : word x (n+1) = word x n ++ [ink x n] := by
  exact List.ofFn_succ_last

theorem stone_word (x n r : Nat) (hr : r < n) :
    stone (word x n) r = some (ink x r) := by
  induction n generalizing r with
  | zero => omega
  | succ n ih =>
    rw [word_next, stone_append]
    by_cases h : r < n
    · simpa [word_length, h] using ih r h
    · have he : r = n := by omega
      subst r
      simp

def bump (h : Fin 5 → Nat) (c : Fin 5) := Function.update h c (h c+1)

theorem play_board (h : Fin 5 → Nat) (c : Fin 5) :
    play (board h) c (ink c (h c)) = board (bump h c) := by
  funext d
  by_cases hd : d = c
  · subst d; simp [board, bump, play, word_next]
  · simp [board, bump, play, hd]

theorem cell_dark {H : Nat} {h : Fin 5 → Nat} {x y : Int}
    (he : ∀ c : Fin 5, c.val = 0 ∨ c.val = 4 → h c ≤ 3)
    (hs : cellAtInt H (board h) x y = some .black) :
    0 ≤ x ∧ x < 5 ∧ 0 ≤ y ∧ ((x = 0 ∨ x = 4) → y < 3) ∧ dark x y := by
  obtain ⟨c, rfl, hy, _, ht⟩ := cellAtInt_some hs
  have hb := stone_bound _ _ _ ht
  change y.toNat < (word c.val (h c)).length at hb
  simp only [word_length] at hb
  change stone (word c.val (h c)) y.toNat = _ at ht
  rw [stone_word _ _ _ hb] at ht
  have hd : dark (c.val : Int) (y.toNat : Int) := by
    by_contra hn
    unfold ink at ht
    rw [if_neg hn] at ht
    cases ht
  have hcy := c.isLt
  refine ⟨by omega, by omega, hy, ?_, by simpa [Int.toNat_of_nonneg hy] using hd⟩
  intro hx
  have := he c (by omega)
  omega

private theorem noLine {H : Nat} {h : Fin 5 → Nat}
    (he : ∀ c : Fin 5, c.val = 0 ∨ c.val = 4 → h c ≤ 3)
    (x y dx dy : Int)
    (dir : (dx=0 ∧ dy=1) ∨ (dx=1 ∧ dy=0) ∨ (dx=1 ∧ dy=1) ∨ (dx=1 ∧ dy=(-1))) :
    ¬ HasFourDir H (board h) .black x y dx dy := by
  intro hf
  have a := cell_dark he (hf 0)
  have b := cell_dark he (hf 1)
  have c := cell_dark he (hf 2)
  have d := cell_dark he (hf 3)
  rcases dir with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;>
    norm_num [dark] at a b c d <;>
    have hx : 0 ≤ x := by omega
  all_goals
    have ux : x ≤ 4 := by omega
    interval_cases x <;> (try norm_num at a b c d) <;> (try split_ifs at *) <;> omega

theorem no_black {H : Nat} {h : Fin 5 → Nat}
    (he : ∀ c : Fin 5, c.val = 0 ∨ c.val = 4 → h c ≤ 3) :
    ¬ HasFour H (board h) .black := by
  rintro (⟨x,y,hf⟩ | ⟨x,y,hf⟩ | ⟨x,y,hf⟩ | ⟨x,y,hf⟩)
  all_goals apply noLine he _ _ _ _ (by decide) hf

def levels (m u v : Nat) (i : Fin 5) : Nat :=
  if i = 2 then 2*m else if i = 1 then 4+2*u else if i = 3 then 4+2*v else 2

private theorem allCols : ∀ i : Fin 5, i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 := by decide

theorem toMove_levels (m u v : Nat) : toMove (board (levels m u v)) = .black := by
  simp [toMove,totalStones,Fin.sum_univ_five,board,levels,Nat.add_mod]

theorem two_drops (m u v : Nat) (c : Fin 5) (hc : c ≠ 2) :
    play (play (board (levels m u v)) c .black) c .white =
    board (bump (bump (levels m u v) c) c) := by
  let h := levels m u v
  have hb : ink c (h c) = .black := by
    fin_cases c <;> simp_all [h, levels, ink, dark] <;> omega
  have hw : ink c (bump h c c) = .white := by
    rcases allCols c with rfl|rfl|rfl|rfl|rfl <;>
      simp [h, levels, bump, ink, dark] at * <;> split_ifs <;> (first | rfl | omega)
  change play (play (board h) c .black) c .white = _
  rw [← hb, play_board, ← hw, play_board]

private theorem first_drop (m u v : Nat) (c : Fin 5) (hc : c ≠ 2) :
    play (board (levels m u v)) c .black = board (bump (levels m u v) c) := by
  rw [← play_board]
  congr 1
  fin_cases c <;> simp_all [levels, ink, dark]

private theorem edge_white {H : Nat} {h : Fin 5 → Nat} (x y : Nat)
    (hx : x < 5) (hy : y < H) (hy' : y < h ⟨x,hx⟩) (hc : ink x y = .white) :
    cellAtInt H (board h) (x : Int) (y : Int) = some .white := by
  unfold cellAtInt
  split
  · split
    · simpa [board, hc] using stone_word x (h ⟨x,hx⟩) y hy'
    · omega
  · omega

private theorem edge_win (m u v : Nat) (hm : 2 ≤ m) (c : Fin 5)
    (hc : c=0 ∨ c=4) :
    HasFour (2*m) (board (bump (bump (levels m u v) c) c)) .white := by
  rcases hc with rfl | rfl
  · refine Or.inr (Or.inr (Or.inr ⟨0,3,?_⟩))
    intro j
    fin_cases j
    · exact edge_white 0 3 (by decide) (by omega) (by simp [bump,levels]) (by decide)
    · exact edge_white 1 2 (by decide) (by omega) (by simp [bump,levels]; omega) (by decide)
    · exact edge_white 2 1 (by decide) (by omega) (by simp [bump,levels]; omega) (by decide)
    · exact edge_white 3 0 (by decide) (by omega) (by simp [bump,levels]) (by decide)
  · refine Or.inr (Or.inr (Or.inl ⟨1,0,?_⟩))
    intro j
    fin_cases j
    · exact edge_white 1 0 (by decide) (by omega) (by simp [bump,levels]) (by decide)
    · exact edge_white 2 1 (by decide) (by omega) (by simp [bump,levels]; omega) (by decide)
    · exact edge_white 3 2 (by decide) (by omega) (by simp [bump,levels]; omega) (by decide)
    · exact edge_white 4 3 (by decide) (by omega) (by simp [bump,levels]) (by decide)

private theorem round_loss {H k : Nat} {b : Board 5} (tm : toMove b = .black)
    (nb : ¬ HasFour H b .black) (nf : ¬ BoardFull H b)
    (step : ∀ c, Legal H b c →
      ¬ HasFour H (play b c .black) .black ∧ Legal H (play b c .black) c ∧
      ¬ SafeFor H .black k (play (play b c .black) c .white)) :
    ¬ SafeFor H .black (k+2) b := by
  intro hs
  have pr := hs.2
  simp only [tm, nb, nf, false_or] at pr
  obtain ⟨c,hc,hnext⟩ := pr
  obtain ⟨nb',hc',bad⟩ := step c hc
  have white : toMove (play b c .black) = .white := by rw [toMove_play, tm]; rfl
  have nfull : ¬ BoardFull H (play b c .black) := fun hh => by
    have := hh c
    unfold Legal at hc'
    omega
  have pr' := hnext.2
  simp only [white, reduceCtorEq, ite_false, nb', nfull, false_or] at pr'
  exact bad (pr' c hc')

theorem poisoned (r m u v : Nat) (hm : 2 ≤ m) (hu : u+2 ≤ m) (hv : v+2 ≤ m)
    (hr : r=(m-2-u)+(m-2-v)) :
    ¬ SafeFor (2*m) .black (2*r+2) (board (levels m u v)) := by
  induction r using Nat.strong_induction_on generalizing u v with
  | h r ih =>
      apply round_loss (toMove_levels ..)
      · apply no_black
        intro c hc
        have ce : c=0 ∨ c=4 := hc.imp (fun e => Fin.ext e) (fun e => Fin.ext e)
        rcases ce with rfl|rfl <;> simp [levels]
      · intro hh
        have h := hh 0
        simp [board,levels] at h
        omega
      · intro c hc
        have lc : levels m u v c < 2*m := by simpa [board,Legal] using hc
        have nc : c ≠ 2 := by rintro rfl; simp [levels] at lc
        refine ⟨?_, ?_, ?_⟩
        · rw [first_drop _ _ _ _ nc]; apply no_black
          intro i hi
          have ei : i=0 ∨ i=4 := hi.imp (fun e => Fin.ext e) (fun e => Fin.ext e)
          have two : levels m u v i = 2 := by rcases ei with rfl|rfl <;> simp [levels]
          by_cases eq : i=c
          · subst i; simp [bump,two]
          · simp [bump,Function.update_of_ne eq,two]
        · rw [first_drop _ _ _ _ nc]
          simp only [Legal, board, word_length, bump, Function.update_self]
          rcases allCols c with rfl|rfl|rfl|rfl|rfl <;> simp [levels] at lc ⊢ <;> omega
        · rw [two_drops _ _ _ _ nc]
          by_cases edge : c=0 ∨ c=4
          · exact previous_win_rejected (p := .black) (edge_win m u v hm c edge) _
          · have inner : c=1 ∨ c=3 := by rcases allCols c with rfl|rfl|rfl|rfl|rfl <;> tauto
            rcases inner with rfl | rfl
            · simp [levels] at lc
              have eq : bump (bump (levels m u v) 1) 1 = levels m (u+1) v := by
                funext i; fin_cases i <;> simp [bump,levels] <;> omega
              have hr' : 2*r = 2*(r-1)+2 := by omega
              rw [eq, hr']; exact ih (r-1) (by omega) (u+1) v (by omega) hv (by omega)
            · simp [levels] at lc
              have eq : bump (bump (levels m u v) 3) 3 = levels m u (v+1) := by
                funext i; fin_cases i <;> simp [bump,levels] <;> omega
              have hr' : 2*r = 2*(r-1)+2 := by omega
              rw [eq, hr']; exact ih (r-1) (by omega) u (v+1) hu (by omega) (by omega)

theorem capped_counterexample (m : Nat) (hm : 2 ≤ m) :
    ¬ CanAvoidLoss (2*m) .black (board (levels m 0 0)) :=
  fun h => poisoned _ m 0 0 hm (by omega) (by omega) rfl (h _)

#print axioms capped_counterexample
end Grand
