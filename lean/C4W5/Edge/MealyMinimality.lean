import C4W5.Edge.MealyReceipt
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Choose

/-!
# Formal Myhill–Nerode Minimality of the Quotient Mealy Machines (`MealyMinimality`)

Upgrades the pairwise distinguishability (`identified_by_traces`) and reachability
(`all_reachable`) proofs in `C4W5.Edge.MealyKernel` / `MealyReceipt` to an explicit
Myhill–Nerode state-count minimality theorem: any finite deterministic Mealy machine
producing the same observable root traces as a `Good` machine of size `N` must have
at least `N` non-terminal states.

Instantiated directly for both published machines:
- `compact_minimal`: `≥ 49,869` non-terminal states (`compactRow`, `compactRoots`)
- `five_minimal`: `≥ 77,223` non-terminal states (`fiveRow`, `fiveRoots`)
-/
namespace Grand.Mealy
set_option maxHeartbeats 2000000
set_option linter.deprecated false

/-- Deterministic state execution of an encoded Mealy machine (`0` is absorbing stop). -/
def run (row : Nat → Nat) : List (Fin 5) → Nat → Nat
  | [], s => s
  | w :: ws, s => if s = 0 then 0 else run row ws (dest (row s) w)

/-- Observable trace of an arbitrary deterministic Mealy machine with stop predicate `isStop`. -/
def machineTrace {α : Type*} (isStop : α → Bool) (out : α → Fin 5 → Nat)
    (next : α → Fin 5 → α) : List (Fin 5) → α → List Nat
  | [], _ => []
  | w :: ws, q => if isStop q then [] else out q w :: machineTrace isStop out next ws (next q w)

/-- State execution of an arbitrary deterministic Mealy machine (stops if `isStop q = true`). -/
def machineRun {α : Type*} (isStop : α → Bool) (next : α → Fin 5 → α) : List (Fin 5) → α → α
  | [], q => q
  | w :: ws, q => if isStop q then q else machineRun isStop next ws (next q w)

private theorem run_append (row : Nat → Nat) (u v : List (Fin 5)) (s : Nat) :
    run row (u ++ v) s = run row v (run row u s) := by
  induction u generalizing s with
  | nil => rfl
  | cons w u ih =>
      by_cases h : s = 0
      · simp [run, h]
        clear ih
        induction v with
        | nil => rfl
        | cons _ _ _ => simp [run]
      · simp [run, h, ih]

private theorem trace_drop_of_run_ne_zero (row : Nat → Nat) (u ws : List (Fin 5)) (s : Nat)
    (hne : run row u s ≠ 0) :
    (trace row (u ++ ws) s).drop u.length = trace row ws (run row u s) := by
  induction u generalizing s with
  | nil => simp [run]
  | cons w u ih =>
      have hs : s ≠ 0 := by
        intro hz; rw [run, if_pos hz] at hne; exact hne rfl
      have hne' : run row u (dest (row s) w) ≠ 0 := by
        simpa [run, hs] using hne
      simp only [List.cons_append, List.length_cons, trace, if_neg hs, List.drop_succ_cons]
      simpa [run, hs] using ih (dest (row s) w) hne'

private theorem trace_len_gt_of_run_ne_zero (row : Nat → Nat) (u : List (Fin 5)) (s : Nat)
    (hne : run row u s ≠ 0) :
    u.length < (trace row (u ++ [0]) s).length := by
  induction u generalizing s with
  | nil =>
      simp only [run] at hne
      simp [trace, hne]
  | cons w u ih =>
      have hs : s ≠ 0 := by
        intro hz; rw [run, if_pos hz] at hne; exact hne rfl
      have hne' : run row u (dest (row s) w) ≠ 0 := by
        simpa [run, hs] using hne
      have hsub := ih (dest (row s) w) hne'
      simp only [List.cons_append, List.length_cons, trace, if_neg hs]
      omega

private theorem machineTrace_drop_of_len_gt {α : Type*} (isStop : α → Bool)
    (out : α → Fin 5 → Nat) (next : α → Fin 5 → α) (u : List (Fin 5)) (q : α)
    (hgt : u.length < (machineTrace isStop out next (u ++ [0]) q).length) :
    isStop (machineRun isStop next u q) = false ∧
    ∀ ws, (machineTrace isStop out next (u ++ ws) q).drop u.length =
          machineTrace isStop out next ws (machineRun isStop next u q) := by
  induction u generalizing q with
  | nil =>
      simp only [List.nil_append, List.length_nil, machineRun] at hgt ⊢
      cases hq : isStop q
      · exact ⟨rfl, fun _ => rfl⟩
      · simp [machineTrace, hq] at hgt
  | cons w u ih =>
      cases hq : isStop q
      · simp only [List.cons_append, List.length_cons, machineTrace, hq, Bool.false_eq_true,
          ite_false] at hgt
        obtain ⟨hstop, hdrop⟩ := ih (next q w) (by omega)
        refine ⟨by simpa [machineRun, hq] using hstop, ?_⟩
        intro ws
        simp only [List.cons_append, List.length_cons, machineTrace, machineRun, hq,
          Bool.false_eq_true, ite_false, List.drop_succ_cons]
        exact hdrop ws
      · simp [machineTrace, hq] at hgt

/-- Every nonzero state `1 ≤ s ≤ N` of a `Good` machine is reached from some root in `roots`
    by an explicit input word `u : List (Fin 5)`. -/
theorem exists_word_of_good {row parent : Nat → Nat} {roots : List Nat} {N : Nat}
    (g : Good row parent roots N) {s : Nat} (hs : 1 ≤ s) (bound : s ≤ N) :
    ∃ r ∈ roots, ∃ u : List (Fin 5), run row u r = s := by
  suffices aux : ∀ d s, N - s = d → 1 ≤ s → s ≤ N →
      ∃ r ∈ roots, ∃ u : List (Fin 5), run row u r = s by
    exact aux _ _ rfl hs bound
  intro d
  induction d using Nat.strong_induction_on with
  | h d ih =>
      intro s eq hs bound
      rcases (g s hs bound).2.2.2 with root | ⟨gt, le, next⟩
      · exact ⟨s, root, [], rfl⟩
      · obtain ⟨r, hr, u, hu⟩ := ih (N - parent s / 5) (by omega) (parent s / 5) rfl (by omega) le
        refine ⟨r, hr, u ++ [witnessColumn (parent s)], ?_⟩
        rw [run_append, hu]
        have hp : parent s / 5 ≠ 0 := by omega
        simp [run, hp, next]

/-- **Myhill–Nerode Minimality Theorem (Injective Embedding)**:
    If an arbitrary deterministic Mealy machine `(α, isStop, out, next)` matches all root traces
    of a `Good` machine `(row, parent, roots, N)`, then there is an injective map from `Fin N`
    into the non-terminal states `{q : α // isStop q = false}`. -/
theorem minimal_injection_of_good {row parent : Nat → Nat} {roots : List Nat} {N : Nat}
    (g : Good row parent roots N)
    {α : Type*} (isStop : α → Bool) (out : α → Fin 5 → Nat) (next : α → Fin 5 → α)
    (init : Nat → α)
    (hmatch : ∀ r ∈ roots, ∀ ws, machineTrace isStop out next ws (init r) = trace row ws r) :
    ∃ f : Fin N → {q : α // isStop q = false}, Function.Injective f := by
  have hex : ∀ i : Fin N, ∃ q : {q : α // isStop q = false},
      ∀ ws, machineTrace isStop out next ws q.1 = trace row ws (i.val + 1) := by
    intro i
    obtain ⟨r, hr, u, hu⟩ := exists_word_of_good g (s := i.val + 1) (by omega) (by omega)
    have hne : run row u r ≠ 0 := by omega
    have hlen : u.length < (machineTrace isStop out next (u ++ [0]) (init r)).length := by
      rw [hmatch r hr (u ++ [0])]
      exact trace_len_gt_of_run_ne_zero row u r hne
    obtain ⟨hstop, hdrop⟩ := machineTrace_drop_of_len_gt isStop out next u (init r) hlen
    refine ⟨⟨machineRun isStop next u (init r), hstop⟩, ?_⟩
    intro ws
    rw [← hdrop ws, hmatch r hr (u ++ ws), trace_drop_of_run_ne_zero row u ws r hne, hu]
  choose f hf using hex
  refine ⟨f, ?_⟩
  intro i j hij
  have htr : ∀ ws, trace row ws (i.val + 1) = trace row ws (j.val + 1) := by
    intro ws
    rw [← hf i ws, ← hf j ws, hij]
  have heq := identified_by_traces g (s := i.val + 1) (t := j.val + 1) (by omega) (by omega) htr
  exact Fin.ext (by omega)

/-- **Myhill–Nerode Minimality Theorem (Cardinality Lower Bound)**:
    Any finite deterministic Mealy machine matching all root traces of a `Good` machine
    of size `N` has at least `N` non-terminal states (and therefore at least `N` states total). -/
theorem minimal_card_of_good {row parent : Nat → Nat} {roots : List Nat} {N : Nat}
    (g : Good row parent roots N)
    {α : Type*} [Fintype α] (isStop : α → Bool) (out : α → Fin 5 → Nat) (next : α → Fin 5 → α)
    (init : Nat → α)
    (hmatch : ∀ r ∈ roots, ∀ ws, machineTrace isStop out next ws (init r) = trace row ws r) :
    N ≤ Fintype.card {q : α // isStop q = false} := by
  obtain ⟨f, hinj⟩ := minimal_injection_of_good g isStop out next init hmatch
  simpa using Fintype.card_le_of_injective f hinj

/-- **Compact Zero-Stretch Strategy Machine Minimality (`≥ 49,869` non-terminal states)**. -/
theorem compact_minimal {α : Type*} [Fintype α]
    (isStop : α → Bool) (out : α → Fin 5 → Nat) (next : α → Fin 5 → α) (init : Nat → α)
    (hmatch : ∀ r ∈ Data.compactRoots, ∀ ws,
      machineTrace isStop out next ws (init r) = trace Data.compactRow ws r) :
    49869 ≤ Fintype.card {q : α // isStop q = false} :=
  minimal_card_of_good Data.compactGood isStop out next init hmatch

/-- **Uniform Five-Switch Strategy Machine Minimality (`≥ 77,223` non-terminal states)**. -/
theorem five_minimal {α : Type*} [Fintype α]
    (isStop : α → Bool) (out : α → Fin 5 → Nat) (next : α → Fin 5 → α) (init : Nat → α)
    (hmatch : ∀ r ∈ Data.fiveRoots, ∀ ws,
      machineTrace isStop out next ws (init r) = trace Data.fiveRow ws r) :
    77223 ≤ Fintype.card {q : α // isStop q = false} :=
  minimal_card_of_good Data.fiveGood isStop out next init hmatch

#print axioms minimal_injection_of_good
#print axioms minimal_card_of_good
#print axioms compact_minimal
#print axioms five_minimal
end Grand.Mealy
