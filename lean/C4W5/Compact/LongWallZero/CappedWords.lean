import C4W5.Compact.LongWallZero.CoverBarrier

/-! A capped second file, with any number of cover pairs above the wall.
    The flag records the special reply in file four after file three fills. -/
namespace Phase5
open Connect4 (Player)
open Connect4.NarrowBoards C4W5
set_option maxHeartbeats 750000
variable {a b u v d e H : Nat}

namespace Cap
variable {k : Bool}

def second (b u : Nat) := wall b u ++ [Player.white]
def third (v : Nat) (k : Bool) := (Player.black :: wb v) ++ if k then [Player.white] else []
def fourth (d : Nat) (k : Bool) := wb d ++ if k then [Player.black] else []
def Q (a b u v d e : Nat) (k : Bool) : B5 :=
  ofCols (wb a) (second b u) (third v k) (fourth d k) (wb e)

@[simp] lemma len2 : (second b u).length = 2*b+2+2*u := by simp [second]; omega
@[simp] lemma len3 : (third v k).length = 1+2*v+k.toNat := by cases k <;> simp [third] <;> omega
@[simp] lemma len4 : (fourth d k).length = 2*d+k.toNat := by cases k <;> simp [fourth]

lemma t2w (r : Nat) : stone (second b u) r = some .white ↔
    (r<2*b ∧ r%2=0) ∨ (2*b<r ∧ r≤2*b+2*u+1 ∧ r%2=1) := by
  rw [second,stone_append,wall_len]; split_ifs <;> simp [wall_w] <;> omega

lemma t2b (r : Nat) : stone (second b u) r = some .black ↔
    (r<2*b ∧ r%2=1) ∨ (2*b≤r ∧ r≤2*b+2*u ∧ r%2=0) := by
  rw [second,stone_append,wall_len]; split_ifs <;> simp [wall_b] <;> omega

lemma t3w (r : Nat) : stone (third v k) r = some .white ↔
    r < 1+2*v+k.toNat ∧ r%2=1 := by
  cases k <;> cases r <;> simp [third,stone,pair_w,stone_append] <;>
    first | omega | split_ifs <;> simp_all [pair_w] <;> omega

lemma t3b (r : Nat) : stone (third v k) r = some .black ↔
    r ≤ 2*v ∧ r%2=0 := by
  cases k <;> cases r <;> simp [third,stone,pair_b,stone_append] <;>
    first | omega | split_ifs <;> simp_all [pair_b] <;> omega

lemma t4w (r : Nat) : stone (fourth d k) r = some .white ↔ r < 2*d ∧ r%2=0 := by
  cases k <;> simp [fourth,stone_append,pair_w]
  split_ifs <;> simp_all [pair_w]

lemma t4b (r : Nat) : stone (fourth d k) r = some .black ↔
    (r < 2*d ∧ r%2=1) ∨ (k=true ∧ r=2*d) := by
  cases k <;> simp [fourth,stone_append,pair_b]
  split_ifs <;> simp_all [pair_b]
  omega

lemma turnQ (a b u v d e : Nat) (k : Bool) : toMove (Q a b u v d e k) = .white := by
  apply toMove_of_odd
  simp only [Q,totalStones_ofCols,len2,len3,len4,wb_length]; omega

lemma fitsQ : Valid H (Q a b u v d e k) ↔ 2*a ≤ H ∧ 2*b+2+2*u ≤ H ∧
    1+2*v+k.toNat ≤ H ∧ 2*d+k.toNat ≤ H ∧ 2*e ≤ H := by
  constructor
  · intro f
    exact ⟨by simpa [Q] using f 0,by simpa [Q] using f 1,by simpa [Q] using f 2,
      by simpa [Q] using f 3,by simpa [Q] using f 4⟩
  · intro g i
    rcases fin5_cases i with rfl|rfl|rfl|rfl|rfl <;> simp [Q] <;> omega

lemma triple (i : Fin 5) (r : Nat) (p : Player) :
    ¬ (stone (Q a b u v d e k i) r = some p ∧
       stone (Q a b u v d e k i) (r+1) = some p ∧
       stone (Q a b u v d e k i) (r+2) = some p) := by
  rcases fin5_cases i with rfl|rfl|rfl|rfl|rfl <;> cases p <;>
    simp only [Q,ofCols_0,ofCols_1,ofCols_2,ofCols_3,ofCols_4,pair_w,pair_b,
      t2w,t2b,t3w,t3b,t4w,t4b] <;> omega

theorem quietQ (H a b u v d e : Nat) (k : Bool) (p : Player) :
    ¬ HasFour H (Q a b u v d e k) p := by
  have pat (i : Fin 5) (r : Nat) (s : stone (Q a b u v d e k i) r = some p) :
      Stripe (if p = .white then 0 else 1) i.val r := by
    rcases fin5_cases i with rfl|rfl|rfl|rfl|rfl <;> cases p <;>
      simp [Q,Stripe,pair_b,pair_w,t3w,t3b] at s ⊢ <;> omega
  rintro (⟨x,y,h⟩|⟨x,y,h⟩|⟨x,y,h⟩|⟨x,y,h⟩)
  · exact vertical (fun i r => triple i r p) h
  all_goals exact blocks pat h

end Cap
end Phase5
