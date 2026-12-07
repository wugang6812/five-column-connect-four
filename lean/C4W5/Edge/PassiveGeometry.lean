import C4W5.Edge.CapArithmetic
import experiments.NarrowBoards
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.FinCases
import Mathlib.Algebra.BigOperators.Fin

namespace Grand.Passive
open Connect4 (Player)
open Connect4.NarrowBoards
open Grand.CapArithmetic
set_option maxHeartbeats 3000000
set_option linter.deprecated false

structure Seed where
  a : Nat
  b : Nat
  c : Nat
  d : Nat

def side (s : Seed) (x : Int) : Nat :=
  if x=0 then s.a else if x=1 then s.b else if x=3 then s.c else s.d

def band (n : Nat) (y : Int) : Prop :=
  (y % 2 = 1 ∧ y < 2*(n : Int)) ∨ (y % 2 = 0 ∧ 2*(n : Int) ≤ y)

def colorB (s : Seed) (x y : Int) : Prop := if x=2 then y%2=0 else band (side s x) y
instance (s : Seed) (x y : Int) : Decidable (colorB s x y) := by
  unfold colorB band
  infer_instance
def ink (s : Seed) (x y : Nat) : Player := if colorB s x y then .black else .white
def word (s : Seed) (x n : Nat) : List Player := List.ofFn (fun i : Fin n => ink s x i.val)
def board (s : Seed) (h : Fin 5 → Nat) : Board 5 := fun c => word s c.val (h c)
def base (s : Seed) (m : Nat) (i : Fin 5) := if i=2 then 2*m else 2*side s i
def trapped (s : Seed) (i : Fin 5) : Prop :=
  (i=0 ∧ trap s.a s.b s.c) ∨ (i=4 ∧ trap s.d s.c s.b)

@[simp] theorem word_length (s : Seed) (x n : Nat) : (word s x n).length = n := by simp [word]
theorem word_next (s : Seed) (x n : Nat) : word s x (n+1) = word s x n ++ [ink s x n] :=
  List.ofFn_succ_last
theorem stone_word (s : Seed) (x n r : Nat) (hr : r<n) :
    stone (word s x n) r = some (ink s x r) := by
  induction n generalizing r with
  | zero => omega
  | succ n ih =>
    rw [word_next,stone_append]
    by_cases h : r<n
    · simpa [word_length,h] using ih r h
    · have : r=n := by omega
      subst r; simp

private theorem edgeLine (m e n f : Nat) (r k : Int) (dir : k=0 ∨ k=1 ∨ k=(-1))
    (re : 0≤r ∧ r<2*(m:Int)) (rn : 0≤r+k ∧ r+k<2*(m:Int))
    (rf : 0≤r+3*k ∧ r+3*k<2*(m:Int)) (eb : band e r) (nb : band n (r+k))
    (fb : band f (r+3*k)) (center : (r+2*k)%2=0) (small : trap e n f → r<3) :
    canWin m e n f := by
  rcases dir with rfl|rfl|rfl <;> unfold canWin trap band at * <;> omega

def admissible (m : Nat) (s : Seed) (x y : Int) : Prop :=
  0≤x ∧ x<5 ∧ 0≤y ∧ y<2*(m:Int) ∧ colorB s x y ∧
    (x=0 → trap s.a s.b s.c → y<3) ∧ (x=4 → trap s.d s.c s.b → y<3)

theorem black_admissible {m : Nat} {s : Seed} {h : Fin 5 → Nat}
    (small : ∀ i, trapped s i → h i ≤ 3)
    {x y : Int} (hs : cellAtInt (2*m) (board s h) x y = some .black) : admissible m s x y := by
  obtain ⟨f,rfl,hy,hH,ht⟩ := cellAtInt_some hs
  have hh := stone_bound _ _ _ ht
  change y.toNat < (word s f.val (h f)).length at hh
  simp only [word_length] at hh
  change stone (word s f.val (h f)) y.toNat = _ at ht
  rw [stone_word _ _ _ _ hh] at ht
  have ok : colorB s f.val y.toNat := by
    by_contra hbad
    unfold ink at ht
    rw [if_neg hbad] at ht
    cases ht
  have bound := f.isLt
  refine ⟨by omega,by omega,hy,by omega,by simpa [Int.toNat_of_nonneg hy] using ok,?_,?_⟩
  · intro hx t
    have fi : f=0 := Fin.ext (by omega)
    have := small f (Or.inl ⟨fi,t⟩)
    omega
  · intro hx t
    have fi : f=4 := Fin.ext (by omega)
    have := small f (Or.inr ⟨fi,t⟩)
    omega

private theorem noDir {m : Nat} {s : Seed} {h : Fin 5 → Nat}
    (small : ∀ i, trapped s i → h i ≤ 3)
    (noL : ¬ canWin m s.a s.b s.c) (noR : ¬ canWin m s.d s.c s.b)
    (x y dx dy : Int)
    (dir : (dx=0 ∧ dy=1) ∨ (dx=1 ∧ (dy=0 ∨ dy=1 ∨ dy=(-1)))) :
    ¬ HasFourDir (2*m) (board s h) .black x y dx dy := by
  intro line
  have A := black_admissible small (line 0)
  have B := black_admissible small (line 1)
  have C := black_admissible small (line 2)
  have D := black_admissible small (line 3)
  rcases dir with ⟨rfl,rfl⟩ | ⟨rfl,dirs⟩
  · by_cases hx : x=2 <;> norm_num [admissible,colorB,hx,band] at A B C D <;> omega
  · norm_num [admissible] at A B C D
    have hx : x=0 ∨ x=1 := by omega
    rcases hx with rfl|rfl
    · apply noL
      apply edgeLine m s.a s.b s.c y dy dirs <;>
        rcases dirs with rfl|rfl|rfl <;> norm_num [colorB,side,band,trap] at * <;> omega
    · apply noR
      apply edgeLine m s.d s.c s.b (y+3*dy) (-dy) <;>
        rcases dirs with rfl|rfl|rfl <;> norm_num [colorB,side,band,trap] at * <;> omega

theorem no_black {m : Nat} {s : Seed} {h : Fin 5 → Nat}
    (small : ∀ i, trapped s i → h i ≤ 3)
    (noL : ¬ canWin m s.a s.b s.c) (noR : ¬ canWin m s.d s.c s.b) :
    ¬ HasFour (2*m) (board s h) .black := by
  rintro (⟨x,y,hf⟩ | ⟨x,y,hf⟩ | ⟨x,y,hf⟩ | ⟨x,y,hf⟩)
  all_goals exact noDir small noL noR _ _ _ _ (by decide) hf

#print axioms no_black
end Grand.Passive
