import Lean.Elab.Tactic.Omega

namespace Grand.CapArithmetic
set_option maxHeartbeats 0

def trap (e n f : Nat) : Prop :=
  2 ≤ n ∧ ((e = 0 ∧ f = 1) ∨ (e = 1 ∧ 1 ≤ f ∧ f ≤ 2))

def canWin (m e n f : Nat) : Prop :=
  e < m ∧ ¬ trap e n f ∧
    ((n < m ∧ f < m) ∨ (e < n ∧ e+1 < f) ∨
      (2 < m ∧ e < m ∧ 2 ≤ n ∧ e ≤ n ∧ 2 ≤ f+1 ∧ e ≤ f+1))

def leftForms (m a b c d : Nat) : Prop :=
  (a=0 ∧ c=1 ∧ ((d=m ∧ 2≤b) ∨ (b=m ∧ 1≤d))) ∨
  (a=1 ∧ c=1 ∧ 2≤b ∧ 2≤d ∧ (b=m ∨ d=m)) ∨
  (a=1 ∧ c=2 ∧ ((b=2 ∧ d=1) ∨ (d=m ∧ 2≤b) ∨ (b=m ∧ 3≤d))) ∨
  (a=1 ∧ b=m ∧ c=1 ∧ d=1)

theorem left_iff (m a b c d : Nat) (hm : 3 ≤ m)
    (_ha : a ≤ m) (hb : b ≤ m) (hc : c ≤ m) (hd : d ≤ m) :
    (trap a b c ∧ ¬ canWin m d c b) ↔ leftForms m a b c d := by
  unfold leftForms canWin trap
  by_cases az : a=0 <;> by_cases co : c=1 <;> omega

theorem passive_iff (m a b c d : Nat) (hm : 3 ≤ m)
    (ha : a ≤ m) (hb : b ≤ m) (hc : c ≤ m) (hd : d ≤ m) :
    ((trap a b c ∨ trap d c b) ∧ ¬ canWin m a b c ∧ ¬ canWin m d c b) ↔
      leftForms m a b c d ∨ leftForms m d c b a := by
  rw [← left_iff m a b c d hm ha hb hc hd, ← left_iff m d c b a hm hd hc hb ha]
  have h₁ (tr : trap a b c) : ¬ canWin m a b c := fun w => w.2.1 tr
  have h₂ (tr : trap d c b) : ¬ canWin m d c b := fun w => w.2.1 tr
  constructor
  · rintro ⟨tr,h,h'⟩
    exact tr.elim (fun t => Or.inl ⟨t,h'⟩) (fun t => Or.inr ⟨t,h⟩)
  · rintro (⟨t,h'⟩ | ⟨t,h⟩)
    · exact ⟨Or.inl t,h₁ t,h'⟩
    · exact ⟨Or.inr t,h,h₂ t⟩

#print axioms passive_iff
end Grand.CapArithmetic
