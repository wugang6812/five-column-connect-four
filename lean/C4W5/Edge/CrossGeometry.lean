import C4W5.Edge.PassiveGeometry

namespace Grand.Cross
open Connect4 (Player)
open Connect4.NarrowBoards
set_option maxHeartbeats 3000000
set_option linter.deprecated false

structure Shape where
  a : Nat
  c : Nat
  i : Nat

def family (m : Nat) (s : Shape) : Prop :=
  s.i<m ∧ ((s.a≤1 ∧ s.c=1 ∧ 2≤s.i) ∨ (s.a=1 ∧ s.c=2 ∧ 3≤s.i))

structure Marker where
  first : Nat
  pivot : Nat
  cut : Nat

def initial : Marker := ⟨0,0,0⟩
def openPair (q : Fin 5) : Marker := ⟨q,0,0⟩
def closedPair (q p : Fin 5) (cut : Nat) : Marker := ⟨q,p,cut⟩
def tall (i : Fin 5) : Prop := i=1 ∨ i=4
def peer (i : Fin 5) : Fin 5 := if i=1 then 4 else 1
def cutOK (s : Shape) (g : Marker) : Prop := g.pivot=0 ∨ (2*s.i<g.cut ∧ g.cut%2=1)

def highB (s : Shape) (g : Marker) (x y : Int) : Prop :=
  if y<2*(s.i:Int) then y%2=1 else
  if y=2*(s.i:Int) then x=g.first else
  if x=g.pivot ∧ (g.cut:Int)≤y then y%2=0 else y%2=1
def colorB (s : Shape) (g : Marker) (x y : Int) : Prop :=
  if x=0 then Grand.Passive.band s.a y else if x=3 then Grand.Passive.band s.c y
  else if x=2 then y%2=0 else highB s g x y
instance (s : Shape) (g : Marker) (x y : Int) : Decidable (colorB s g x y) := by
  unfold colorB Grand.Passive.band highB
  infer_instance
def ink (s : Shape) (g : Marker) (x y : Nat) : Player :=
  if colorB s g x y then .black else .white
def word (s : Shape) (g : Marker) (x n : Nat) : List Player :=
  List.ofFn (fun j : Fin n => ink s g x j.val)
def board (s : Shape) (g : Marker) (h : Fin 5 → Nat) : Board 5 :=
  fun c => word s g c.val (h c)

@[simp] theorem word_length (s : Shape) (g : Marker) (x n : Nat) :
    (word s g x n).length = n := by simp [word]
theorem word_next (s : Shape) (g : Marker) (x n : Nat) :
    word s g x (n+1) = word s g x n ++ [ink s g x n] := List.ofFn_succ_last
theorem stone_word (s : Shape) (g : Marker) (x n r : Nat) (hr : r<n) :
    stone (word s g x n) r = some (ink s g x r) := by
  induction n generalizing r with
  | zero => omega
  | succ n ih =>
    rw [word_next,stone_append]
    by_cases h : r<n
    · simpa [word_length,h] using ih r h
    · have : r=n := by omega
      subst r; simp

theorem word_congr (s : Shape) (g g' : Marker) (x n : Nat)
    (eq : ∀ y<n, colorB s g x y ↔ colorB s g' x y) :
    word s g x n = word s g' x n := by
  unfold word
  congr 1
  funext j
  simp only [ink,eq j.val j.isLt]

theorem begin_cross (s : Shape) (h : Fin 5 → Nat) (q : Fin 5)
    (h₁ : h 1=2*s.i) (h₄ : h 4=2*s.i) :
    board s initial h = board s (openPair q) h := by
  funext x
  apply word_congr; intro y hy
  have casesX : x=0 ∨ x=1 ∨ x=2 ∨ x=3 ∨ x=4 := by fin_cases x <;> decide
  rcases casesX with rfl|rfl|rfl|rfl|rfl <;>
    norm_num [colorB,highB,initial,openPair] <;> split_ifs <;> omega

theorem finish_cross (s : Shape) (h : Fin 5 → Nat) (q p : Fin 5) (hp : tall p) :
    board s (openPair q) h = board s (closedPair q p (h p)) h := by
  funext x
  apply word_congr; intro y hy
  have casesX : x=0 ∨ x=1 ∨ x=2 ∨ x=3 ∨ x=4 := by fin_cases x <;> decide
  rcases hp with rfl|rfl <;> rcases casesX with rfl|rfl|rfl|rfl|rfl <;>
    norm_num [colorB,highB,openPair,closedPair] <;> split_ifs <;> omega

def admissible (m : Nat) (s : Shape) (g : Marker) (x y : Int) : Prop :=
  0≤x ∧ x<5 ∧ 0≤y ∧ y<2*(m:Int) ∧ colorB s g x y ∧ (x=0 → y<3)
private theorem black_admissible {m : Nat} {s : Shape} {g : Marker} {h : Fin 5 → Nat}
    (small : h 0≤3) {x y : Int} (hs : cellAtInt (2*m) (board s g h) x y = some .black) :
    admissible m s g x y := by
  obtain ⟨f,rfl,hy,hH,ht⟩ := cellAtInt_some hs
  have hh := stone_bound _ _ _ ht
  change y.toNat < (word s g f.val (h f)).length at hh
  simp only [word_length] at hh
  change stone (word s g f.val (h f)) y.toNat = _ at ht
  rw [stone_word _ _ _ _ _ hh] at ht
  have ok : colorB s g f.val y.toNat := by
    by_contra bad; unfold ink at ht; rw [if_neg bad] at ht; cases ht
  have bound:=f.isLt
  refine ⟨by omega, by omega, hy, by omega, by simpa [Int.toNat_of_nonneg hy] using ok,?_⟩
  intro z
  have e : f=0 := Fin.ext (by omega)
  subst f; omega

private theorem highEven {s : Shape} {g : Marker} {x y : Int}
    (d : highB s g x y) (ev : y%2=0) :
    (y=2*(s.i:Int) ∧ x=g.first) ∨ (2*(s.i:Int)<y ∧ x=g.pivot) := by
  unfold highB at d; split_ifs at d <;> omega

private theorem noVertical (s : Shape) (g : Marker) (cut : cutOK s g) (x y : Int)
    (h0 : colorB s g x y) (h1 : colorB s g x (y+1))
    (h2 : colorB s g x (y+2)) (h3 : colorB s g x (y+3)) : False := by
  by_cases a : x=0
  · simp [colorB,a,Grand.Passive.band] at *; omega
  by_cases b : x=3
  · simp [colorB,a,b,Grand.Passive.band] at *; omega
  by_cases c : x=2
  · simp [colorB,a,b,c] at *; omega
  simp only [colorB,a,b,c,ite_false] at h0 h1 h2 h3
  unfold highB at h0 h1 h2 h3
  unfold cutOK at cut
  by_cases same : x=g.pivot <;> simp [same] at h0 h1 h2 h3 <;>
    split_ifs at h0 h1 h2 h3 <;> omega

private theorem noDir {m : Nat} {s : Shape} {g : Marker} {h : Fin 5 → Nat}
    (fam : family m s) (cut : cutOK s g) (small : h 0≤3) (x y dx dy : Int)
    (dir : (dx=0 ∧ dy=1) ∨ (dx=1 ∧ (dy=0 ∨ dy=1 ∨ dy=(-1)))) :
    ¬ HasFourDir (2*m) (board s g h) .black x y dx dy := by
  intro line
  have A:=black_admissible small (line 0)
  have B:=black_admissible small (line 1)
  have C:=black_admissible small (line 2)
  have D:=black_admissible small (line 3)
  rcases dir with ⟨rfl,rfl⟩|⟨rfl,ds⟩
  · norm_num [admissible] at A B C D
    exact noVertical s g cut x y A.2.2.2.2.1 B.2.2.2.2.1 C.2.2.2.2.1 D.2.2.2.2.1
  · norm_num [admissible] at A B C D
    have xx : x=0 ∨ x=1 := by omega
    unfold family at fam
    rcases xx with rfl|rfl
    · rcases ds with rfl|rfl|rfl <;> norm_num [colorB] at A B C D
      · have hb:=highEven B.2.2 (by omega)
        unfold Grand.Passive.band at *; omega
      · unfold Grand.Passive.band at *; omega
      · omega
    · rcases ds with rfl|rfl|rfl <;> norm_num [colorB] at A B C D
      all_goals
        have d:=highEven D.2.2 (by omega)
      · have a:=highEven A.2.2 (by omega)
        omega
      · unfold Grand.Passive.band at *; omega
      · unfold Grand.Passive.band at *; omega

theorem no_black {m : Nat} {s : Shape} {g : Marker} {h : Fin 5 → Nat}
    (fam : family m s) (cut : cutOK s g) (small : h 0≤3) :
    ¬ HasFour (2*m) (board s g h) .black := by
  rintro (⟨x,y,hf⟩|⟨x,y,hf⟩|⟨x,y,hf⟩|⟨x,y,hf⟩)
  all_goals exact noDir fam cut small _ _ _ _ (by decide) hf

#print axioms no_black
end Grand.Cross
