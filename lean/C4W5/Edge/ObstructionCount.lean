import C4W5.Edge.PassiveReceipt
import C4W5.Edge.CrossReceipt

namespace Grand.Obstructions
open Connect4.NarrowBoards
open Grand.CapArithmetic
open Grand.Passive (Seed)
set_option maxHeartbeats 2000000
set_option linter.deprecated false

def rev (s : Seed) : Seed := ⟨s.d,s.c,s.b,s.a⟩
@[simp] theorem rev_rev (s : Seed) : rev (rev s)=s := rfl
def capped (m : Nat) (s : Seed) := Grand.Passive.board s (Grand.Passive.base s m)
theorem mirror_root (m : Nat) (s : Seed) : C4W5.mirror (capped m s)=capped m (rev s) := by
  funext x; rcases Grand.Cross.five x with rfl|rfl|rfl|rfl|rfl <;> rfl

def bounded (m : Nat) (s : Seed) : Prop := s.a≤m ∧ s.b≤m ∧ s.c≤m ∧ s.d≤m
def known (m : Nat) (s : Seed) : Prop :=
  leftForms m s.a s.b s.c s.d ∨
  (s.b=s.d ∧ Grand.Cross.family m ⟨s.a,s.c,s.b⟩)

theorem known_loses {m : Nat} (hm : 3≤m) (s : Seed) (bounds : bounded m s) (info : known m s) :
    ¬ CanAvoidLoss (2*m) .black (capped m s) := by
  rcases bounds with ⟨a,b,c,d⟩
  rcases info with passive|⟨equal,fam⟩
  · exact Grand.Passive.capped_passive_families m s hm a b c d (Or.inl passive)
  · cases s with
    | mk a' b' c' d' =>
      dsimp at equal; subst d'
      exact Grand.Cross.capped_cross_family m ⟨a',c',b'⟩ fam

def half (m : Nat) := 9*m-15
def representative (m i : Nat) : Seed :=
  if i<m-1 then ⟨0,i+2,1,m⟩ else
  if i<2*m-2 then ⟨0,m,1,i+2-m⟩ else
  if i<3*m-3 then ⟨1,i+4-2*m,1,m⟩ else
  if i<4*m-5 then ⟨1,m,1,i+5-3*m⟩ else
  if i<5*m-6 then ⟨1,i+7-4*m,2,m⟩ else
  if i<6*m-9 then ⟨1,m,2,i+9-5*m⟩ else
  if i<6*m-8 then ⟨1,m,1,1⟩ else
  if i<7*m-10 then ⟨0,i+10-6*m,1,i+10-6*m⟩ else
  if i<8*m-12 then ⟨1,i+12-7*m,1,i+12-7*m⟩ else
                  ⟨1,i+15-8*m,2,i+15-8*m⟩

def oriented (s : Seed) : Prop := s.a<s.d ∨ (s.a=s.d ∧ s.c<s.b)
instance (s : Seed) : Decidable (oriented s) := by unfold oriented; infer_instance
theorem opposite {s : Seed} (h : oriented s) : ¬oriented (rev s) := by
  simp [oriented,rev] at *; omega

theorem rep_bounds (m i : Nat) (hm : 3≤m) (hi : i<half m) :
    bounded m (representative m i) := by
  unfold half at hi
  unfold representative; split_ifs <;> simp [bounded] <;> omega
theorem rep_known (m i : Nat) (hm : 3≤m) (hi : i<half m) :
    known m (representative m i) := by
  unfold half at hi
  unfold representative; split_ifs <;> simp [known,leftForms,Grand.Cross.family] <;> omega
theorem rep_oriented (m i : Nat) (hm : 3≤m) (hi : i<half m) :
    oriented (representative m i) := by
  unfold half at hi
  unfold representative; split_ifs <;> simp [oriented] <;> omega

def repIndex (m : Nat) (s : Seed) : Nat :=
  if s.a=0 then
    if s.d=m then s.b-2 else if s.b=m then m+s.d-2 else 6*m+s.b-10
  else if s.d=1 then 6*m-9
  else if s.c=1 then
    if s.d=m then 2*m+s.b-4 else if s.b=m then 3*m+s.d-5 else 7*m+s.b-12
  else if s.d=m then 4*m+s.b-7 else if s.b=m then 5*m+s.d-9 else 8*m+s.b-15

theorem rep_index (m i : Nat) (hm : 3≤m) (hi : i<half m) :
    repIndex m (representative m i)=i := by
  unfold half at hi
  unfold representative; split_ifs <;> simp [repIndex]
  all_goals first | omega | (split_ifs <;> omega)

def centre : Seed := ⟨1,2,2,1⟩
def roots (m j : Nat) : Seed :=
  if j<half m then representative m j else
  if j<2*half m then rev (representative m (j-half m)) else centre
def number (m : Nat) (s : Seed) : Nat :=
  if oriented s then repIndex m s else
  if oriented (rev s) then half m+repIndex m (rev s) else 2*half m

private theorem recover (m j : Nat) (hm : 3≤m) (hj : j<18*m-29) : number m (roots m j)=j := by
  have count : 18*m-29=2*half m+1 := by unfold half; omega
  by_cases a : j<half m
  · simp [roots,a,number,rep_oriented m j hm a,rep_index m j hm a]
  by_cases b : j<2*half m
  · have v : j-half m<half m := by omega
    have o:=rep_oriented m (j-half m) hm v
    simp [roots,a,b,number,opposite o,o,rep_index m (j-half m) hm v]; omega
  have z : j=2*half m := by omega
  rw [roots,if_neg a,if_neg b]
  exact z.symm

private theorem root_bad (m j : Nat) (hm : 3≤m) (hj : j<18*m-29) :
    bounded m (roots m j) ∧ ¬CanAvoidLoss (2*m) .black (capped m (roots m j)) := by
  by_cases a : j<half m
  · rw [roots,if_pos a]
    have bounds:=rep_bounds m j hm a
    exact ⟨bounds,known_loses hm _ bounds (rep_known m j hm a)⟩
  by_cases b : j<2*half m
  · have v : j-half m<half m := by omega
    have bounds:=rep_bounds m (j-half m) hm v
    have bad:=known_loses hm _ bounds (rep_known m (j-half m) hm v)
    rw [roots,if_neg a,if_pos b]
    refine ⟨?_,?_⟩
    · rcases bounds with ⟨ha,hb,hc,hd⟩; exact ⟨hd,hc,hb,ha⟩
    · rw [←mirror_root]; exact fun h => bad (C4W5.safe_of_mirror h)
  rw [roots,if_neg a,if_neg b]
  have bounds : bounded m centre := by simp [bounded,centre]; omega
  exact ⟨bounds,known_loses hm _ bounds (by simp [known,leftForms,centre])⟩

theorem distinct_white_winning_roots (m : Nat) (hm : 3≤m) :
    ∃ f : Fin (18*m-29) → Seed, Function.Injective f ∧
      ∀ j, bounded m (f j) ∧ ¬CanAvoidLoss (2*m) .black (capped m (f j)) := by
  refine ⟨fun j => roots m j.val,?_,fun j => root_bad m j.val hm j.isLt⟩
  intro i j e
  have h:=congrArg (number m) e
  change number m (roots m i.val)=number m (roots m j.val) at h
  rw [recover m _ hm i.isLt,recover m _ hm j.isLt] at h
  exact Fin.ext h

#print axioms distinct_white_winning_roots
end Grand.Obstructions
