import C4W5.Edge.UnifiedKernel

namespace Grand.Mealy
set_option maxHeartbeats 4000000
set_option maxRecDepth 100000
set_option linter.deprecated false

/-- Each of the five 21-bit fields stores an output and a successor. -/
def token (p : Nat) (w : Fin 5) : Nat := p / 2097152^w.val % 2097152
def dest (p : Nat) (w : Fin 5) : Nat := token p w / 16
def label (p : Nat) (w : Fin 5) : Nat := token p w % 16
def largest (p : Nat) : Nat :=
  max (dest p 0) (max (dest p 1) (max (dest p 2) (max (dest p 3) (dest p 4))))
def orderKey (p : Nat) : Nat := largest p * 2^105 + p

private theorem dest_le (p : Nat) (w : Fin 5) : dest p w ≤ largest p := by
  fin_cases w <;> simp [largest]

private theorem fields_ext {p q : Nat} (hp : p<2^105) (hq : q<2^105)
    (h : ∀ w, token p w=token q w) : p=q := by
  have a:=h 0; have b:=h 1; have c:=h 2; have d:=h 3; have e:=h 4
  norm_num [token] at a b c d e hp hq
  omega

/-- State zero has handed control back to the board or terminated. -/
def trace (row : Nat → Nat) : List (Fin 5) → Nat → List Nat
  | [],_ => []
  | w::ws,s => if s=0 then [] else label (row s) w :: trace row ws (dest (row s) w)

theorem simulation {a b f : Nat → Nat} (stop : ∀ s, f s=0 ↔ s=0)
    (step : ∀ s, s≠0 → ∀ w, label (a s) w=label (b (f s)) w ∧
      f (dest (a s) w)=dest (b (f s)) w) (ws : List (Fin 5)) (s : Nat) :
    trace a ws s=trace b ws (f s) := by
  induction ws generalizing s with
  | nil => rfl
  | cons w ws ih =>
    by_cases z : s=0
    · simp [trace,z,(stop 0).2 rfl]
    · have nz : f s≠0 := fun h => z ((stop s).1 h)
      obtain ⟨out,next⟩ := step s z w
      simp only [trace,if_neg z,if_neg nz,out,←next,ih]

def witnessColumn (p : Nat) : Fin 5 := ⟨p%5,Nat.mod_lt _ (by decide)⟩

def Condition (row parent : Nat → Nat) (roots : List Nat) (N s : Nat) : Prop :=
  row s<2^105 ∧ largest (row s)<s ∧
    (s=1 ∨ orderKey (row (s-1))<orderKey (row s)) ∧
    (s∈roots ∨ (s<parent s/5 ∧ parent s/5≤N ∧ dest (row (parent s/5)) (witnessColumn (parent s))=s))

instance (row parent : Nat → Nat) (roots : List Nat) (N s : Nat) :
    Decidable (Condition row parent roots N s) := by unfold Condition; infer_instance

def verify (row parent : Nat → Nat) (roots : List Nat) (N s : Nat) : Bool :=
  decide (Condition row parent roots N s)

def check (f : Nat → Bool) (start : Nat) : Nat → Bool
  | 0 => true
  | n+1 => f start && check f (start+1) n

theorem append (f : Nat → Bool) (s m n : Nat) :
    check f s (m+n)=(check f s m && check f (s+m) n) := by
  induction m generalizing s with
  | zero => simp [check]
  | succ m ih =>
    simp only [Nat.succ_add,check,ih,Bool.and_assoc]
    rfl

theorem join {f : Nat → Bool} {s m n : Nat} (a : check f s m=true)
    (b : check f (s+m) n=true) : check f s (m+n)=true := by rw [append,a,b]; rfl

private theorem entry {f : Nat → Bool} {s n i : Nat} (ok : check f s n=true)
    (lo : s≤i) (hi : i<s+n) : f i=true := by
  induction n generalizing s with
  | zero => omega
  | succ n ih =>
    rw [check,Bool.and_eq_true] at ok
    by_cases eq : s=i
    · simpa [eq] using ok.1
    · exact ih ok.2 (by omega) (by omega)

def Good (row parent : Nat → Nat) (roots : List Nat) (N : Nat) : Prop :=
  ∀ s, 1≤s → s≤N → Condition row parent roots N s

theorem good_of_checked {row parent : Nat → Nat} {roots : List Nat} {N : Nat}
    (ok : check (verify row parent roots N) 1 N=true) : Good row parent roots N := by
  intro s lo hi
  have one:=entry ok lo (by omega : s<1+N)
  exact of_decide_eq_true one

private theorem ordered {row parent roots N} (g : Good row parent roots N)
    {i j : Nat} (pos : 1≤i) (lt : i<j) (bound : j≤N) :
    orderKey (row i)<orderKey (row j) := by
  induction j with
  | zero => omega
  | succ j ih =>
    have last := (g (j+1) (by omega) bound).2.2.1.resolve_left (by omega)
    simp only [Nat.add_one_sub_one] at last
    by_cases eq : i=j
    · simpa [eq] using last
    · exact lt_trans (ih (by omega) (by omega)) last

theorem identified_by_traces {row parent roots N} (g : Good row parent roots N)
    {s t : Nat} (hs : s≤N) (ht : t≤N) (eq : ∀ ws, trace row ws s=trace row ws t) : s=t := by
  suffices aux : ∀ n s t, s+t=n → s≤N → t≤N → (∀ ws, trace row ws s=trace row ws t) → s=t by
    exact aux _ _ _ rfl hs ht eq
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro s t total hs ht eq
    by_cases zs : s=0
    · by_contra ne
      have zt : t≠0 := by omega
      have obs:=eq [0]; simp [trace,zs,zt] at obs
    by_cases zt : t=0
    · have obs:=eq [0]; simp [trace,zs,zt] at obs
    have gs:=g s (by omega) hs
    have gt:=g t (by omega) ht
    have same : row s=row t := by
      apply fields_ext gs.1 gt.1
      intro w
      have split (ws) := eq (w::ws)
      simp only [trace,if_neg zs,if_neg zt,List.cons.injEq] at split
      have ls:=lt_of_le_of_lt (dest_le (row s) w) gs.2.1
      have lt:=lt_of_le_of_lt (dest_le (row t) w) gt.2.1
      have child:=ih (dest (row s) w+dest (row t) w) (by omega) _ _ rfl
        (by omega) (by omega) (fun ws => (split ws).2)
      have out:=(split []).1
      unfold dest at child
      unfold label at out
      omega
    rcases lt_trichotomy s t with lt|equal|lt
    · have bad:=ordered g (by omega) lt ht; rw [same] at bad; omega
    · exact equal
    · have bad:=ordered g (by omega) lt hs; rw [same] at bad; omega

inductive Reach (row : Nat → Nat) (roots : List Nat) : Nat → Prop
  | root {s} : s∈roots → Reach row roots s
  | edge {s} (w : Fin 5) : Reach row roots s → Reach row roots (dest (row s) w)

theorem all_reachable {row parent roots N} (g : Good row parent roots N)
    {s : Nat} (hs : 1≤s) (bound : s≤N) : Reach row roots s := by
  suffices aux : ∀ d s, N-s=d → 1≤s → s≤N → Reach row roots s by
    exact aux _ _ rfl hs bound
  intro d
  induction d using Nat.strong_induction_on with
  | h d ih =>
    intro s eq hs bound
    rcases (g s hs bound).2.2.2 with root|⟨gt,le,next⟩
    · exact .root root
    · rw [←next]
      exact .edge _ (ih (N-parent s/5) (by omega) _ rfl (by omega) le)

inductive Dense where
  | leaf (packed : Nat)
  | fork (cut : Nat) (left right : Dense)

/-- The index is zero based. Each leaf packs 64 fixed-width words. -/
def Dense.get (width : Nat) (i : Nat) : Dense → Nat
  | .leaf x => (x >>> ((i%64)*width)) % (2^width)
  | .fork cut left right => if i<cut then left.get width i else right.get width i

#print axioms simulation
#print axioms identified_by_traces
#print axioms all_reachable
end Grand.Mealy
