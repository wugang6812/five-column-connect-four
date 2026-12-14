import C4W5.Theory.ClaimSide
import C4W5.Tree.Chain

/-! Ordinary extensions of G(b). Lean indices start at zero. -/
namespace Phase5
open Connect4 (Player)
open Connect4.NarrowBoards C4W5
set_option maxHeartbeats 750000
variable {a b u v d e H : Nat}

def wall (b u : Nat) := wb b ++ (Player.black :: wb u)
def mid (v : Nat) := Player.black :: wb (v+1)
def right (d : Nat) := Player.white :: wb d
def P (a b u v d e : Nat) : B5 :=
  ofCols (wb a) (wall b u) (mid v) (right d) (wb e)

lemma root (b : Nat) : P 0 b 0 0 0 0 = G b := rfl

@[simp] lemma wall_len (b u : Nat) : (wall b u).length = 2*b+1+2*u := by
  simp [wall]; omega
@[simp] lemma mid_len (v : Nat) : (mid v).length = 3+2*v := by simp [mid]; omega
@[simp] lemma right_len (d : Nat) : (right d).length = 1+2*d := by simp [right]; omega

lemma turn (a b u v d e : Nat) : toMove (P a b u v d e) = .white := by
  apply toMove_of_odd
  simp only [P,totalStones_ofCols,wall_len,mid_len,right_len,wb_length]; omega

lemma fits : Valid H (P a b u v d e) ↔
    2*a ≤ H ∧ 2*b+1+2*u ≤ H ∧ 3+2*v ≤ H ∧ 1+2*d ≤ H ∧ 2*e ≤ H := by
  constructor
  · intro g
    exact ⟨by simpa [P] using g 0,by simpa [P] using g 1,by simpa [P] using g 2,
      by simpa [P] using g 3,by simpa [P] using g 4⟩
  · intro g i
    rcases fin5_cases i with rfl|rfl|rfl|rfl|rfl <;> simp [P] <;> omega

lemma cat (l s : List Player) (r : Nat) :
    stone (l++s) r = if r<l.length then stone l r else stone s (r-l.length) := by
  induction l generalizing r with
  | nil => simp
  | cons f l ih => cases r <;> simp [stone,ih]

lemma pair_w (n r : Nat) : stone (wb n) r = some .white ↔ r < 2*n ∧ r%2=0 := by
  rw [stone_wb]; split_ifs <;> simp_all
lemma pair_b (n r : Nat) : stone (wb n) r = some .black ↔ r < 2*n ∧ r%2=1 := by
  rw [stone_wb]; split_ifs <;> simp_all

lemma wall_w (b u r : Nat) : stone (wall b u) r = some .white ↔
    (r<2*b ∧ r%2=0) ∨ (2*b<r ∧ r≤2*b+2*u ∧ r%2=1) := by
  rw [wall,cat,wb_length]
  split
  · rw [pair_w]; omega
  · cases eq : r-2*b with
    | zero => simp [stone]; omega
    | succ n => rw [stone,pair_w]; omega

lemma wall_b (b u r : Nat) : stone (wall b u) r = some .black ↔
    (r<2*b ∧ r%2=1) ∨ (2*b≤r ∧ r≤2*b+2*u ∧ r%2=0) := by
  rw [wall,cat,wb_length]
  split
  · rw [pair_b]; omega
  · cases eq : r-2*b with
    | zero => simp [stone]; omega
    | succ n => rw [stone,pair_b]; omega

lemma mid_w (v r : Nat) : stone (mid v) r = some .white ↔ r < 3+2*v ∧ r%2=1 := by
  cases r <;> simp [mid,stone,pair_w]; omega
lemma mid_b (v r : Nat) : stone (mid v) r = some .black ↔ r < 3+2*v ∧ r%2=0 := by
  cases r <;> simp [mid,stone,pair_b]; omega
lemma right_w (d r : Nat) : stone (right d) r = some .white ↔
    r=0 ∨ (r ≤ 2*d ∧ r%2=1) := by
  cases r <;> simp [right,stone,pair_w]; omega
lemma right_b (d r : Nat) : stone (right d) r = some .black ↔
    0 < r ∧ r ≤ 2*d ∧ r%2=0 := by
  cases r <;> simp [right,stone,pair_b]; omega

lemma no_triple (i : Fin 5) (r : Nat) (p : Player) :
    ¬ (stone (P a b u v d e i) r = some p ∧
       stone (P a b u v d e i) (r+1) = some p ∧
       stone (P a b u v d e i) (r+2) = some p) := by
  rcases fin5_cases i with rfl|rfl|rfl|rfl|rfl <;> cases p <;>
    simp only [P,ofCols_0,ofCols_1,ofCols_2,ofCols_3,ofCols_4,pair_w,pair_b,
      wall_w,wall_b,mid_w,mid_b,right_w,right_b] <;> omega

lemma no_top (i : Fin 5) : ¬ TopThree (P a b u v d e) i := by
  rintro ⟨g,s,t,z⟩
  apply no_triple (a:=a) (b:=b) (u:=u) (v:=v) (d:=d) (e:=e) i
    ((P a b u v d e i).length-3) .white
  refine ⟨z,?_,?_⟩
  · rwa [show (P a b u v d e i).length-3+1 = (P a b u v d e i).length-2 by omega]
  · rwa [show (P a b u v d e i).length-3+2 = (P a b u v d e i).length-1 by omega]

lemma special {i : Fin 5} {r : Nat}
    (g : Exceptional (P a b u v d e) i r ∨ PotExc H (P a b u v d e) i r) :
    (i=0 ∧ r=0) ∨ (i=1 ∧ r=0) ∨ (i=3 ∧ r≤1) ∨ (i=4 ∧ r=0) := by
  rcases fin5_cases i with rfl|rfl|rfl|rfl|rfl <;>
    simp [Exceptional,PotExc,P,pair_w,wall_w,mid_w,right_w] at g ⊢ <;> omega

end Phase5
