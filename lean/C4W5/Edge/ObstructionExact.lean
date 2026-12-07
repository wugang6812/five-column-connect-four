import C4W5.Edge.ObstructionCount
import C4W5.Edge.ObstructionEasy
import C4W5.Edge.ObstructionBLtD
import C4W5.Edge.ObstructionBGtD
import Mathlib.Data.Fintype.Card

/-!
# Exact `= 18m - 29` Characterization of White-Winning Capped Obstruction Roots (`ObstructionExact`)

Combines the lower bound (`ObstructionCount`, `18m - 29` distinct White-winning roots) with the
three complementary all-`m` analytic safety modules (`ObstructionEasy`, `ObstructionBLtD`,
`ObstructionBGtD`) to prove for every `m ≥ 3` (`H = 2 * m`):

1. `Grand.Obstructions.non_known_safe`: Every bounded seed `s` outside `known m s ∨ known m (rev s)`
   is safe for Black (`CanAvoidLoss (2 * m) .black (capped m s)`).
2. `Grand.Obstructions.white_winning_iff_roots`: A bounded seed `s` is White-winning iff it appears
   in the explicit `18m - 29`-element enumeration `roots m`.
3. `Grand.Obstructions.exact_white_winning_roots_card`: The exact cardinality of White-winning
   bounded seeds `(a, b, c, d) ∈ {0, …, m}^4` is `18 * m - 29`.
-/

namespace Grand.Obstructions
open Connect4.NarrowBoards
open Grand.CapArithmetic
open Grand.Passive (Seed)
set_option maxHeartbeats 2000000
set_option linter.deprecated false

private theorem bounded_rev {m : Nat} {s : Seed} (hb : bounded m s) : bounded m (rev s) :=
  ⟨hb.2.2.2, hb.2.2.1, hb.2.1, hb.1⟩

/-- Every bounded seed outside the `known` family and its mirror is safe for Black. -/
theorem non_known_safe (m : Nat) (hm : 3 ≤ m) (s : Seed) (hb : bounded m s)
    (hnk : ¬ known m s) (hnkr : ¬ known m (rev s)) :
    CanAvoidLoss (2 * m) .black (capped m s) := by
  rcases partition_non_known m hm s hb hnk hnkr with
    he | hs3 | hsb | hsbr | hbl | hblr | hbg | hbgr
  · exact easy_case_safe hm hb he
  · exact small3_safe hm hs3
  · exact small_b2_safe hm hsb
  · apply C4W5.safe_of_mirror
    rw [mirror_root m s]
    exact small_b2_safe hm hsbr
  · have hm4 : 4 ≤ m := by unfold GroupBLt at hbl; omega
    exact bltd_safe hm4 hb hbl
  · have hm4 : 4 ≤ m := by unfold GroupBLt at hblr; omega
    apply C4W5.safe_of_mirror
    rw [mirror_root m s]
    exact bltd_safe hm4 (bounded_rev hb) hblr
  · have hm4 : 4 ≤ m := by unfold GroupBGt at hbg; omega
    exact bgtd_safe hm4 hb hbg
  · have hm4 : 4 ≤ m := by unfold GroupBGt at hbgr; omega
    apply C4W5.safe_of_mirror
    rw [mirror_root m s]
    exact bgtd_safe hm4 (bounded_rev hb) hbgr

private theorem roots_recover (m j : Nat) (hm : 3 ≤ m) (hj : j < 18 * m - 29) :
    number m (roots m j) = j := by
  have count : 18 * m - 29 = 2 * half m + 1 := by unfold half; omega
  by_cases a : j < half m
  · simp [roots, a, number, rep_oriented m j hm a, rep_index m j hm a]
  by_cases b : j < 2 * half m
  · have v : j - half m < half m := by omega
    have o := rep_oriented m (j - half m) hm v
    simp [roots, a, b, number, opposite o, o, rep_index m (j - half m) hm v]; omega
  have z : j = 2 * half m := by omega
  rw [roots, if_neg a, if_neg b]
  exact z.symm

private theorem roots_injective (m : Nat) (hm : 3 ≤ m) :
    Function.Injective (fun j : Fin (18 * m - 29) => roots m j.val) := by
  intro i j e
  have h := congrArg (number m) e
  dsimp only at h
  rw [roots_recover m i.val hm i.isLt, roots_recover m j.val hm j.isLt] at h
  exact Fin.ext h

private theorem roots_bad (m j : Nat) (hm : 3 ≤ m) (_hj : j < 18 * m - 29) :
    bounded m (roots m j) ∧ ¬ CanAvoidLoss (2 * m) .black (capped m (roots m j)) := by
  by_cases a : j < half m
  · rw [roots, if_pos a]
    have bounds := rep_bounds m j hm a
    exact ⟨bounds, known_loses hm _ bounds (rep_known m j hm a)⟩
  by_cases b : j < 2 * half m
  · have v : j - half m < half m := by omega
    have bounds := rep_bounds m (j - half m) hm v
    have bad := known_loses hm _ bounds (rep_known m (j - half m) hm v)
    rw [roots, if_neg a, if_pos b]
    refine ⟨bounded_rev bounds, ?_⟩
    rw [← mirror_root]
    exact fun h => bad (C4W5.safe_of_mirror h)
  rw [roots, if_neg a, if_neg b]
  have bounds : bounded m centre := by simp [bounded, centre]; omega
  exact ⟨bounds, known_loses hm _ bounds (by simp [known, leftForms, centre])⟩

private theorem known_eq_rep_or_centre {m : Nat} (hm : 3 ≤ m) {s : Seed}
    (hb : bounded m s) (hk : known m s) :
    s = centre ∨ ∃ i < half m, representative m i = s := by
  rcases s with ⟨a, b, c, d⟩
  rcases hb with ⟨ha, hb', hc, hd⟩
  dsimp only at ha hb' hc hd
  rcases hk with hleft | ⟨hbd, hfam⟩
  · unfold leftForms at hleft
    dsimp only at hleft
    rcases hleft with
      ⟨rfl, rfl, ⟨hdm, hb2⟩ | ⟨hbm, hd1⟩⟩ |
      ⟨rfl, rfl, hb2, hd2, hbm | hdm⟩ |
      ⟨rfl, rfl, ⟨rfl, rfl⟩ | ⟨hdm, hb2⟩ | ⟨hbm, hd3⟩⟩ |
      ⟨rfl, hbm, rfl, rfl⟩
    · subst d
      right
      refine ⟨b - 2, by unfold half; omega, ?_⟩
      unfold representative; rw [if_pos (by omega)]
      congr 1; omega
    · subst b
      right
      by_cases hdm : d = m
      · subst d
        refine ⟨m - 2, by unfold half; omega, ?_⟩
        unfold representative; rw [if_pos (by omega)]
        congr 1; omega
      · refine ⟨m + d - 2, by unfold half; omega, ?_⟩
        unfold representative; rw [if_neg (by omega), if_pos (by omega)]
        congr 1; omega
    · subst b
      right
      by_cases hdm : d = m
      · subst d
        refine ⟨2 * m + m - 4, by unfold half; omega, ?_⟩
        unfold representative
        rw [if_neg (by omega), if_neg (by omega), if_pos (by omega)]
        congr 1; omega
      · refine ⟨3 * m + d - 5, by unfold half; omega, ?_⟩
        unfold representative
        rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos (by omega)]
        congr 1; omega
    · subst d
      right
      refine ⟨2 * m + b - 4, by unfold half; omega, ?_⟩
      unfold representative
      rw [if_neg (by omega), if_neg (by omega), if_pos (by omega)]
      congr 1; omega
    · left; rfl
    · subst d
      right
      refine ⟨4 * m + b - 7, by unfold half; omega, ?_⟩
      unfold representative
      rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
          if_pos (by omega)]
      congr 1; omega
    · subst b
      right
      by_cases hdm : d = m
      · subst d
        refine ⟨4 * m + m - 7, by unfold half; omega, ?_⟩
        unfold representative
        rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
            if_pos (by omega)]
        congr 1; omega
      · refine ⟨5 * m + d - 9, by unfold half; omega, ?_⟩
        unfold representative
        rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
            if_neg (by omega), if_pos (by omega)]
        congr 1; omega
    · subst b
      right
      refine ⟨6 * m - 9, by unfold half; omega, ?_⟩
      unfold representative
      rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
          if_neg (by omega), if_neg (by omega), if_pos (by omega)]
  · dsimp only at hbd
    subst d
    unfold Grand.Cross.family at hfam
    dsimp only at hfam
    rcases hfam with ⟨hbm, ⟨ha1, rfl, hb2⟩ | ⟨rfl, rfl, hb3⟩⟩
    · right
      have ha01 : a = 0 ∨ a = 1 := by omega
      rcases ha01 with rfl | rfl
      · refine ⟨6 * m + b - 10, by unfold half; omega, ?_⟩
        unfold representative
        rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
            if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos (by omega)]
        congr 1 <;> omega
      · refine ⟨7 * m + b - 12, by unfold half; omega, ?_⟩
        unfold representative
        rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
            if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
            if_pos (by omega)]
        congr 1 <;> omega
    · right
      refine ⟨8 * m + b - 15, by unfold half; omega, ?_⟩
      unfold representative
      rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
          if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
          if_neg (by omega)]
      congr 1 <;> omega

private theorem known_mem_roots {m : Nat} (hm : 3 ≤ m) {s : Seed}
    (hb : bounded m s) (hk : known m s) :
    ∃ j : Fin (18 * m - 29), roots m j.val = s := by
  rcases known_eq_rep_or_centre hm hb hk with rfl | ⟨i, hlt, heq⟩
  · refine ⟨⟨2 * half m, by unfold half; omega⟩, ?_⟩
    dsimp only
    unfold roots
    rw [if_neg (by unfold half; omega), if_neg (by omega)]
  · refine ⟨⟨i, by unfold half at hlt; omega⟩, ?_⟩
    dsimp only
    unfold roots
    rw [if_pos hlt]
    exact heq

private theorem known_rev_mem_roots {m : Nat} (hm : 3 ≤ m) {s : Seed}
    (hb : bounded m s) (hkr : known m (rev s)) :
    ∃ j : Fin (18 * m - 29), roots m j.val = s := by
  rcases known_eq_rep_or_centre hm (bounded_rev hb) hkr with hce | ⟨i, hlt, heq⟩
  · have hsc : s = centre := by
      have h := congrArg rev hce
      rw [rev_rev] at h
      exact h
    subst hsc
    refine ⟨⟨2 * half m, by unfold half; omega⟩, ?_⟩
    dsimp only
    unfold roots
    rw [if_neg (by unfold half; omega), if_neg (by omega)]
  · refine ⟨⟨half m + i, by unfold half at hlt ⊢; omega⟩, ?_⟩
    dsimp only
    unfold roots
    rw [if_neg (by omega), if_pos (by omega)]
    have hsub : half m + i - half m = i := by omega
    rw [hsub, heq, rev_rev]

/-- Exact biconditional: a bounded seed is White-winning iff it is in `roots m`. -/
theorem white_winning_iff_roots (m : Nat) (hm : 3 ≤ m) (s : Seed) (hb : bounded m s) :
    ¬ CanAvoidLoss (2 * m) .black (capped m s) ↔ ∃ j : Fin (18 * m - 29), roots m j.val = s := by
  constructor
  · intro hbad
    by_cases hnk : known m s
    · exact known_mem_roots hm hb hnk
    · by_cases hnkr : known m (rev s)
      · exact known_rev_mem_roots hm hb hnkr
      · exact (hbad (non_known_safe m hm s hb hnk hnkr)).elim
  · rintro ⟨j, rfl⟩
    exact (roots_bad m j.val hm j.isLt).2

open Classical in
/-- Exact count: among all `(m + 1)^4` bounded seeds, precisely `18m - 29` are White-winning. -/
theorem exact_white_winning_roots_card (m : Nat) (hm : 3 ≤ m) :
    Fintype.card { s : Fin (m + 1) × Fin (m + 1) × Fin (m + 1) × Fin (m + 1) //
      ¬ CanAvoidLoss (2 * m) .black (capped m ⟨s.1, s.2.1, s.2.2.1, s.2.2.2⟩) } = 18 * m - 29 := by
  let f : Fin (18 * m - 29) →
      { s : Fin (m + 1) × Fin (m + 1) × Fin (m + 1) × Fin (m + 1) //
        ¬ CanAvoidLoss (2 * m) .black (capped m ⟨s.1, s.2.1, s.2.2.1, s.2.2.2⟩) } :=
    fun j =>
      let hrb := roots_bad m j.val hm j.isLt
      ⟨(⟨(roots m j.val).a, Nat.lt_succ_of_le hrb.1.1⟩,
        ⟨(roots m j.val).b, Nat.lt_succ_of_le hrb.1.2.1⟩,
        ⟨(roots m j.val).c, Nat.lt_succ_of_le hrb.1.2.2.1⟩,
        ⟨(roots m j.val).d, Nat.lt_succ_of_le hrb.1.2.2.2⟩),
       by simpa using hrb.2⟩
  have hbij : Function.Bijective f := by
    refine ⟨?_, ?_⟩
    · intro i j hij
      have hval := congrArg Subtype.val hij
      dsimp only [f] at hval
      have ha : (roots m i.val).a = (roots m j.val).a := congrArg (fun t => t.1.val) hval
      have hb : (roots m i.val).b = (roots m j.val).b := congrArg (fun t => t.2.1.val) hval
      have hc : (roots m i.val).c = (roots m j.val).c := congrArg (fun t => t.2.2.1.val) hval
      have hd : (roots m i.val).d = (roots m j.val).d := congrArg (fun t => t.2.2.2.val) hval
      apply roots_injective m hm
      cases hi : roots m i.val
      cases hj : roots m j.val
      simp only [hi, hj] at ha hb hc hd
      subst ha; subst hb; subst hc; subst hd
      exact hi.trans hj.symm
    · rintro ⟨⟨a, b, c, d⟩, hbad⟩
      have hb : bounded m ⟨a.val, b.val, c.val, d.val⟩ :=
        ⟨Nat.le_of_lt_succ a.isLt, Nat.le_of_lt_succ b.isLt,
         Nat.le_of_lt_succ c.isLt, Nat.le_of_lt_succ d.isLt⟩
      obtain ⟨j, hj⟩ := (white_winning_iff_roots m hm ⟨a.val, b.val, c.val, d.val⟩ hb).mp hbad
      refine ⟨j, ?_⟩
      apply Subtype.ext
      dsimp only [f]
      refine Prod.ext (Fin.ext ?_) (Prod.ext (Fin.ext ?_) (Prod.ext (Fin.ext ?_) (Fin.ext ?_)))
      · exact congrArg Seed.a hj
      · exact congrArg Seed.b hj
      · exact congrArg Seed.c hj
      · exact congrArg Seed.d hj
  rw [← Fintype.card_congr (Equiv.ofBijective f hbij), Fintype.card_fin]

#print axioms non_known_safe
#print axioms white_winning_iff_roots
#print axioms exact_white_winning_roots_card

end Grand.Obstructions
