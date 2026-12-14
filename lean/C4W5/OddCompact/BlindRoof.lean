import C4W5.OddCompact.Helpers

/-!
# BlindRoof: Self-Contained Color-Polymorphic `D = 4, L = 5` Odd-Height Blind Roof Soundness

Proves unconditionally that any finite closed blind certificate `BlindBook4 tgt root`
on the compressed 5-column height-5 virtual board (`D = 4`, cutoff `4`) lifts to
`CanAvoidLoss H tgt root` for EVERY odd height `H ≥ 5` (`5 ≤ H`, `H % 2 = 1`),
uniformly for BOTH defenders `tgt = .black` and `tgt = .white`.

Zero 7-column imports, zero `Finset` fresh/burned/shadow overhead, standard axioms only.
-/

namespace C4W5.OddCompact
open Connect4 (Player opponent opponent_involutive)
open Connect4.NarrowBoards C4W5

set_option maxHeartbeats 4000000

/-! ### 1. Public Blind Certificate Contract (`D = 4`, `5` columns) -/

def Dir (dx dy : Int) : Prop :=
  dx = 1 ∧ (dy = 0 ∨ dy = 1 ∨ dy = -1)

def Full5 (V : Board 5) : Prop :=
  ∀ c : Fin 5, 5 ≤ (V c).length

def Gap4 (tgt : Player) (V : Board 5) (c : Fin 5) (y : Nat) : Prop :=
  1 ≤ y ∧ y < 4 ∧ stone (V c) y = some (opponent tgt) ∧ stone (V c) (y - 1) ≠ some tgt

def Locked4 (tgt : Player) (V : Board 5) (c : Fin 5) : Prop :=
  (V c).length = 4 ∨ stone (V c) 4 = some (opponent tgt)

def PossHigh4 (tgt : Player) (V : Board 5) (c : Fin 5) (y : Nat) : Prop :=
  4 ≤ (V c).length ∧
  (y = 4 → stone (V c) 3 = some tgt) ∧
  (4 < y →
    (Locked4 tgt V c → y % 2 = 0) ∧
    ((V c).length = 5 → stone (V c) 3 = some (opponent tgt) → y % 2 = 1))

def CrossCand4 (tgt : Player) (V : Board 5) (x y dx dy : Int) : Prop :=
  Dir dx dy ∧
  (∃ k : Fin 4, 4 ≤ y + (k : Int) * dy) ∧
  (∀ k : Fin 4, ∃ c : Fin 5, x + (k : Int) * dx = c.val ∧ 0 ≤ y + (k : Int) * dy ∧
    (y + (k : Int) * dy < 4 → stone (V c) (y + (k : Int) * dy).toNat = some (opponent tgt)) ∧
    (4 ≤ y + (k : Int) * dy → PossHigh4 tgt V c (y + (k : Int) * dy).toNat))

def Clear4 (tgt : Player) (V : Board 5) : Prop :=
  ∀ x y dx dy, CrossCand4 tgt V x y dx dy →
    ∀ k : Fin 4, ∀ c : Fin 5, x + (k : Int) * dx = c.val →
      y + (k : Int) * dy < 4 → ¬Gap4 tgt V c (y + (k : Int) * dy).toNat

def FreezeCand4 (tgt : Player) (W : Board 5) (x y dx dy : Int) : Prop :=
  Dir dx dy ∧
  (∃ k : Fin 4, 5 ≤ y + (k : Int) * dy) ∧
  (∀ k : Fin 4, ∃ c : Fin 5, x + (k : Int) * dx = c.val ∧ 0 ≤ y + (k : Int) * dy ∧
    (y + (k : Int) * dy < 4 → stone (W c) (y + (k : Int) * dy).toNat = some (opponent tgt)) ∧
    (y + (k : Int) * dy = 4 → stone (W c) 3 = some tgt))

def ClearFreeze4 (tgt : Player) (W : Board 5) : Prop :=
  ∀ x y dx dy, FreezeCand4 tgt W x y dx dy →
    ∀ k : Fin 4, ∀ c : Fin 5, x + (k : Int) * dx = c.val →
      y + (k : Int) * dy < 4 → ¬Gap4 tgt W c (y + (k : Int) * dy).toNat

structure BlindClosed4 (tgt : Player) (I : Board 5 → Prop) : Prop where
  safe : ∀ V, I V → ¬HasFour 4 V (opponent tgt)
  step : ∀ V, I V → ¬HasFour 4 V tgt →
    (Full5 V ∧ ClearFreeze4 tgt V) ∨
    (¬Full5 V ∧
     Clear4 tgt V ∧
     ∀ i : Fin 5, Legal 5 V i →
       let W := play V i (opponent tgt)
       ¬HasFour 4 W (opponent tgt) ∧
       Clear4 tgt W ∧
       ((Full5 W ∧ ClearFreeze4 tgt W) ∨
        ∃ j : Fin 5, Legal 5 W j ∧
          (HasFour 4 (play W j tgt) tgt ∨
           (((V i).length = 3 → j = i) ∧ I (play W j tgt)))))

def BlindBook4 (tgt : Player) (R : Board 5) : Prop :=
  ∃ I, BlindClosed4 tgt I ∧ I R

/-! ### 2. Internal Compression Map and Watch-Lock Invariants -/

private def count4 (n : Nat) : Nat :=
  if n < 4 then n else 4 + n % 2

private structure View4 (R V : Board 5) : Prop where
  size : ∀ c, (V c).length = count4 (R c).length
  low : ∀ c y, y < 4 → stone (V c) y = stone (R c) y

private structure WatchLock4 (H : Nat) (tgt : Player) (R V : Board 5) : Prop where
  view : View4 R V
  cap_def : ∀ c, (V c).length = 4 → stone (V c) 3 = some tgt
  watch : ∀ c y, 4 ≤ y → y < H →
    stone (R c ++ [opponent tgt]) y = some (opponent tgt) →
    stone (R c) (y - 1) = some tgt
  top : ∀ c, stone (V c) 4 = some (opponent tgt) → (R c).length = H
  even_lock : ∀ c, Locked4 tgt V c → ∀ y, 4 ≤ y → stone (R c) y = some (opponent tgt) → y % 2 = 0
  odd_lock : ∀ c, (V c).length = 5 → stone (V c) 3 = some (opponent tgt) →
    ∀ y, 4 ≤ y → stone (R c) y = some (opponent tgt) → y % 2 = 1

private def Covered4 (R : Board 5) : Prop :=
  ∀ c : Fin 5, 5 ≤ (R c).length

private structure FreezeWatch4 (H : Nat) (tgt : Player) (R : Board 5) : Prop where
  covered : Covered4 R
  watch : ∀ c y, 4 ≤ y → y < H →
    stone (R c ++ [opponent tgt]) y = some (opponent tgt) →
    stone (R c) (y - 1) = some tgt

/-! ### 3. Elementary `View4` and `FreezeWatch4` Lemmas -/

private lemma stone_held {l : List Player} {y : Nat} {q : Player}
    (hs : stone l y = some q) (p : Player) : stone (l ++ [p]) y = some q := by
  rwa [stone_append, ite_eq_left (stone_bound _ _ _ hs)]

private lemma View4.legal {H : Nat} {R V : Board 5} {i : Fin 5}
    (v : View4 R V) (odd : H % 2 = 1) (h5 : 5 ≤ H) (vR : Valid H R) (lv : Legal 5 V i) :
    Legal H R i := by
  have h1 := v.size i
  have h2 := vR i
  unfold Legal at lv ⊢
  unfold count4 at h1
  split at h1 <;> omega

private lemma View4.visible {H : Nat} {R V : Board 5} {i : Fin 5}
    (v : View4 R V) (odd : H % 2 = 1) (li : Legal H R i)
    (ns : ¬(4 ≤ (R i).length ∧ (R i).length + 1 < H)) :
    Legal 5 V i ∧ count4 ((R i).length + 1) = (V i).length + 1 := by
  have h1 := v.size i
  unfold Legal at li ⊢
  unfold count4 at h1 ⊢
  split at h1 <;> split <;> omega

private lemma View4.put {H : Nat} {R V : Board 5} {i : Fin 5}
    (v : View4 R V) (odd : H % 2 = 1) (li : Legal H R i)
    (ns : ¬(4 ≤ (R i).length ∧ (R i).length + 1 < H)) (q : Player) :
    View4 (play R i q) (play V i q) := by
  obtain ⟨_, hcnt⟩ := v.visible odd li ns
  constructor
  · intro c
    by_cases e : c = i
    · subst c
      simp only [play_eq, List.length_append, List.length_singleton]
      exact hcnt.symm
    · rw [play_ne _ _ _ _ e, play_ne _ _ _ _ e]
      exact v.size c
  · intro c y hy
    by_cases e : c = i
    · subst c
      have hsz := v.size i
      unfold count4 at hsz
      by_cases hlt : (R i).length < 4
      · have heq : (V i).length = (R i).length := by rw [ite_eq_left hlt] at hsz; exact hsz
        rw [play_eq, play_eq, stone_append, stone_append, heq]
        split
        · exact v.low i y hy
        · split <;> rfl
      · have hVge : 4 ≤ (V i).length := by rw [ite_eq_right hlt] at hsz; omega
        rw [play_eq, play_eq, stone_append, stone_append, ite_eq_left (by omega), ite_eq_left (by omega)]
        exact v.low i y hy
    · rw [play_ne _ _ _ _ e, play_ne _ _ _ _ e]
      exact v.low c y hy

private lemma View4.put_reply {R V : Board 5} {j : Fin 5}
    (v : View4 R V) (ljV : Legal 5 V j) (q : Player) :
    View4 (play R j q) (play V j q) := by
  have hsz := v.size j
  unfold Legal at ljV
  constructor
  · intro c
    by_cases e : c = j
    · subst c
      simp only [play_eq, List.length_append, List.length_singleton]
      unfold count4 at hsz ⊢
      split at hsz <;> split <;> omega
    · rw [play_ne _ _ _ _ e, play_ne _ _ _ _ e]
      exact v.size c
  · intro c y hy
    by_cases e : c = j
    · subst c
      unfold count4 at hsz
      by_cases hlt : (R j).length < 4
      · have heq : (V j).length = (R j).length := by rw [ite_eq_left hlt] at hsz; exact hsz
        rw [play_eq, play_eq, stone_append, stone_append, heq]
        split
        · exact v.low j y hy
        · split <;> rfl
      · have hVge : 4 ≤ (V j).length := by rw [ite_eq_right hlt] at hsz; omega
        rw [play_eq, play_eq, stone_append, stone_append, ite_eq_left (by omega), ite_eq_left (by omega)]
        exact v.low j y hy
    · rw [play_ne _ _ _ _ e, play_ne _ _ _ _ e]
      exact v.low c y hy

private lemma View4.step_silent {R V : Board 5} {i : Fin 5} {p q : Player}
    (v : View4 R V) (ge : 4 ≤ (R i).length) :
    View4 (play (play R i p) i q) V := by
  constructor
  · intro c
    by_cases e : c = i
    · subst c
      simp only [play_eq, List.length_append, List.length_singleton]
      have hsz := v.size i
      unfold count4 at hsz ⊢
      split at hsz <;> split <;> omega
    · rw [play_ne _ _ _ _ e, play_ne _ _ _ _ e]
      exact v.size c
  · intro c y hy
    by_cases e : c = i
    · subst c
      rw [play_eq, stone_append, ite_eq_left (by simp [play_eq]; omega)]
      rw [play_eq, stone_append, ite_eq_left (by omega)]
      exact v.low i y hy
    · rw [play_ne _ _ _ _ e, play_ne _ _ _ _ e]
      exact v.low c y hy

private lemma covered4_of_full5 {R V : Board 5} (v : View4 R V) (hf : Full5 V) : Covered4 R := by
  intro c
  have h1 := v.size c
  have h2 := hf c
  unfold count4 at h1
  split at h1 <;> omega

private lemma Covered4.put {R : Board 5} (cov : Covered4 R) (c : Fin 5) (q : Player) :
    Covered4 (play R c q) := by
  intro u
  by_cases e : u = c
  · subst u
    simp only [play_eq, List.length_append, List.length_singleton]
    have := cov c
    omega
  · rw [play_ne _ _ _ _ e]
    exact cov u

private lemma FreezeWatch4.step_def {H : Nat} {tgt : Player} {R : Board 5}
    (fw : FreezeWatch4 H tgt R) (j : Fin 5) :
    FreezeWatch4 H tgt (play R j tgt) := by
  refine ⟨fw.covered.put j tgt, ?_⟩
  intro c y lo hi hs
  by_cases e : c = j
  · subst c
    rw [play_eq, stone_append] at hs
    split at hs
    · rename_i hlt
      rw [stone_append] at hs
      split at hs
      · rename_i hlt0
        have happ : stone (R j ++ [opponent tgt]) y = some (opponent tgt) := by
          rw [stone_append, ite_eq_left hlt0]; exact hs
        have hcov := fw.watch j y lo hi happ
        rw [play_eq, stone_append, ite_eq_left (by have := stone_bound _ _ _ hcov; omega)]
        exact hcov
      · split at hs
        · exact (player_ne_opponent tgt (Option.some.inj hs)).elim
        · cases hs
    · split at hs
      · rename_i heq
        simp only [List.length_append, List.length_singleton] at heq
        rw [play_eq, stone_append, ite_eq_right (by omega), ite_eq_left (by omega)]
      · cases hs
  · rw [play_ne _ _ _ _ e] at hs ⊢
    exact fw.watch c y lo hi hs

private lemma FreezeWatch4.step_pair {H : Nat} {tgt : Player} {R : Board 5}
    (fw : FreezeWatch4 H tgt R) (i : Fin 5) :
    FreezeWatch4 H tgt (play (play R i (opponent tgt)) i tgt) := by
  refine ⟨(fw.covered.put i (opponent tgt)).put i tgt, ?_⟩
  intro c y lo hi hs
  by_cases e : c = i
  · subst c
    rw [play_eq, stone_append] at hs
    split at hs
    · rw [play_eq] at hs
      have h1 := stone_append_other (player_ne_opponent tgt) hs
      have hcov := fw.watch i y lo hi h1
      have hb := stone_bound _ _ _ hcov
      rw [play_eq, stone_append, ite_eq_left (by simp [play_eq]; omega)]
      rw [play_eq, stone_append, ite_eq_left (by omega)]
      exact hcov
    · split at hs
      · rename_i heq
        simp only [play_eq, List.length_append, List.length_singleton] at heq
        rw [play_eq, stone_append, ite_eq_right (by simp [play_eq]; omega),
            ite_eq_left (by simp [play_eq]; omega)]
      · cases hs
  · rw [play_ne _ _ _ _ e, play_ne _ _ _ _ e] at hs ⊢
    exact fw.watch c y lo hi hs

private lemma FreezeWatch4.step_cap_handoff {H : Nat} {tgt : Player} {R : Board 5} {i : Fin 5}
    (fw : FreezeWatch4 H tgt R) (cap : (R i).length + 1 = H) (j : Fin 5) :
    FreezeWatch4 H tgt (play (play R i (opponent tgt)) j tgt) := by
  have fw1 : FreezeWatch4 H tgt (play R i (opponent tgt)) := by
    refine ⟨fw.covered.put i (opponent tgt), ?_⟩
    intro c y lo hi hs
    by_cases e : c = i
    · subst c
      have hlen : (play R i (opponent tgt) i).length = H := by simp [play_eq, cap]
      rw [stone_append, ite_eq_left (by omega), play_eq] at hs
      have hcov := fw.watch i y lo hi hs
      have hb := stone_bound _ _ _ hcov
      rw [play_eq, stone_append, ite_eq_left (by omega)]
      exact hcov
    · rw [play_ne _ _ _ _ e] at hs ⊢
      exact fw.watch c y lo hi hs
  exact fw1.step_def j

/-! ### 4. Attack Safety Under Freeze Mode and Normal Mode -/

private lemma new_hit {H : Nat} {tgt : Player} {R : Board 5} {i : Fin 5} {x y dx dy : Int}
    (safe : ¬HasFour H R (opponent tgt))
    (df : HasFourDir H (play R i (opponent tgt)) (opponent tgt) x y dx dy)
    (putOpp : HasFourDir H R (opponent tgt) x y dx dy → HasFour H R (opponent tgt)) :
    ∃ k : Fin 4, x + (k : Int) * dx = i.val ∧ y + (k : Int) * dy = (R i).length := by
  by_contra hall
  apply safe
  apply putOpp
  intro k
  obtain ⟨c, hx, hy0, hyH, hs⟩ := cellAtInt_some (df k)
  rw [hx, cellAtInt_fin _ c _ hy0 hyH]
  by_cases e : c = i
  · subst c
    rw [play_eq, stone_append] at hs
    split at hs
    · exact hs
    · split at hs
      · rename_i heq
        exfalso
        apply hall
        exact ⟨k, hx, by omega⟩
      · cases hs
  · rwa [play_ne _ _ _ _ e] at hs

private lemma vertical_below4 {H : Nat} {tgt : Player} {R : Board 5} {i : Fin 5} {x y : Int}
    (watch : ∀ c r, 4 ≤ r → r < H →
      stone (R c ++ [opponent tgt]) r = some (opponent tgt) → stone (R c) (r - 1) = some tgt)
    (df : HasFourDir H (play R i (opponent tgt)) (opponent tgt) x y 0 1) :
    HasFourDir 4 (play R i (opponent tgt)) (opponent tgt) x y 0 1 := by
  have hwatch_play : ∀ c r, 4 ≤ r → r < H →
      stone (play R i (opponent tgt) c) r = some (opponent tgt) →
      stone (R c) (r - 1) = some tgt := by
    intro c r lo hi hs
    by_cases e : c = i
    · subst c; rw [play_eq] at hs; exact watch i r lo hi hs
    · rw [play_ne _ _ _ _ e] at hs
      exact watch c r lo hi (stone_held hs _)
  intro k
  obtain ⟨ck, hxk, hyk0, hykH, hsk⟩ := cellAtInt_some (df k)
  have hlt4 : y + (k : Int) * 1 < 4 := by
    by_contra hge
    obtain ⟨c3, hx3, hy30, hy3H, hs3⟩ := cellAtInt_some (df 3)
    obtain ⟨c2, hx2, hy20, _, hs2⟩ := cellAtInt_some (df 2)
    have h3v : ((3 : Fin 4) : Int) = 3 := rfl
    have h2v : ((2 : Fin 4) : Int) = 2 := rfl
    have hkv := k.isLt
    simp only [mul_zero, add_zero, mul_one] at hxk hx3 hx2 hyk0 hy30 hy3H hy20 hge hs3 hs2
    rw [h3v] at hy30 hy3H hs3
    rw [h2v] at hy20 hs2
    have ec : c2 = c3 := Fin.ext (by omega)
    subst ec
    have hsup : stone (R c2) ((y + 3).toNat - 1) = some tgt :=
      hwatch_play c2 (y + 3).toNat (by omega) (by omega) hs3
    have hsup_play : stone (play R i (opponent tgt) c2) ((y + 3).toNat - 1) = some tgt := by
      by_cases e : c2 = i
      · subst c2; rw [play_eq]; exact stone_held hsup _
      · rw [play_ne _ _ _ _ e]; exact hsup
    have heq2 : (y + 2).toNat = (y + 3).toNat - 1 := by omega
    rw [heq2, hsup_play] at hs2
    exact player_ne_opponent tgt (Option.some.inj hs2)
  rw [hxk, cellAtInt_fin _ ck _ hyk0 hlt4]
  exact hsk

private theorem freeze_attack_safe {H : Nat} {tgt : Player} {R W : Board 5} {i : Fin 5}
    (live : ¬HasFour H R tgt) (safe : ¬HasFour H R (opponent tgt))
    (fw : FreezeWatch4 H tgt R)
    (low_eq : ∀ c y, y < 4 → stone (R c) y = stone (W c) y)
    (cf : ClearFreeze4 tgt W) :
    ¬HasFour H (play R i (opponent tgt)) (opponent tgt) := by
  intro bad
  have hlow_play : ∀ c y, y < 4 → stone (play R i (opponent tgt) c) y = stone (W c) y := by
    intro c y hy
    by_cases e : c = i
    · subst c
      have hcov := fw.covered i
      rw [play_eq, stone_append, ite_eq_left (by omega)]
      exact low_eq i y hy
    · rw [play_ne _ _ _ _ e]
      exact low_eq c y hy
  have hwatch_play : ∀ c y, 4 ≤ y → y < H →
      stone (play R i (opponent tgt) c) y = some (opponent tgt) →
      stone (R c) (y - 1) = some tgt := by
    intro c y lo hi hs
    by_cases e : c = i
    · subst c; rw [play_eq] at hs; exact fw.watch i y lo hi hs
    · rw [play_ne _ _ _ _ e] at hs
      exact fw.watch c y lo hi (stone_held hs _)
  have dir_bad (x y dx dy : Int) (sdir : Dir dx dy)
      (df : HasFourDir H (play R i (opponent tgt)) (opponent tgt) x y dx dy)
      (putR : HasFourDir H R tgt x (y - 1) dx dy → HasFour H R tgt)
      (putOpp : HasFourDir H R (opponent tgt) x y dx dy → HasFour H R (opponent tgt)) : False := by
    obtain ⟨k0, hx0, hy0⟩ := new_hit safe df putOpp
    have hcov_i := fw.covered i
    have hcand : FreezeCand4 tgt W x y dx dy := by
      refine ⟨sdir, ⟨k0, by omega⟩, fun k => ?_⟩
      obtain ⟨c, hx, hyl, hyH, hs⟩ := cellAtInt_some (df k)
      refine ⟨c, hx, hyl, ?_, ?_⟩
      · intro hlt
        rw [← hlow_play c _ (by omega)]
        exact hs
      · intro heq
        have hsup := hwatch_play c 4 le_rfl (by omega) (by simpa [heq] using hs)
        rw [← low_eq c 3 (by decide)]
        exact hsup
    apply live
    apply putR
    intro k
    obtain ⟨c, hx, hyl, hyH, hs⟩ := cellAtInt_some (df k)
    have hdy := sdir.2
    have hk := k.isLt
    have hk0 := k0.isLt
    have hge1 : 1 ≤ y + (k : Int) * dy := by
      rcases hdy with rfl | rfl | rfl <;> omega
    have hsub : (y - 1 + (k : Int) * dy).toNat = (y + (k : Int) * dy).toNat - 1 := by omega
    rw [hx, cellAtInt_fin _ c _ (by omega) (by omega), hsub]
    by_cases hge4 : (4 : Int) ≤ y + (k : Int) * dy
    · exact hwatch_play c _ (by omega) (by omega) hs
    · have hng := cf x y dx dy hcand k c hx (by omega)
      have hsW : stone (W c) (y + (k : Int) * dy).toNat = some (opponent tgt) := by
        rw [← hlow_play c _ (by omega)]
        exact hs
      rw [low_eq c _ (by omega)]
      by_contra hne
      exact hng ⟨by omega, by omega, hsW, hne⟩
  rcases bad with ⟨x, y, df⟩ | ⟨x, y, df⟩ | ⟨x, y, df⟩ | ⟨x, y, df⟩
  · have hlt := vertical_below4 fw.watch df
    obtain ⟨k0, _, hy0⟩ := new_hit safe df (fun d => .inl ⟨x, y, d⟩)
    obtain ⟨_, _, _, hy4, _⟩ := cellAtInt_some (hlt k0)
    have hcov_i := fw.covered i
    omega
  · exact dir_bad x y 1 0 ⟨rfl, .inl rfl⟩ df
      (fun d => .inr (.inl ⟨_, _, d⟩)) (fun d => .inr (.inl ⟨_, _, d⟩))
  · exact dir_bad x y 1 1 ⟨rfl, .inr (.inl rfl)⟩ df
      (fun d => .inr (.inr (.inl ⟨_, _, d⟩))) (fun d => .inr (.inr (.inl ⟨_, _, d⟩)))
  · exact dir_bad x y 1 (-1) ⟨rfl, .inr (.inr rfl)⟩ df
      (fun d => .inr (.inr (.inr ⟨_, _, d⟩))) (fun d => .inr (.inr (.inr ⟨_, _, d⟩)))

private theorem freeze_canAvoidLoss {H : Nat} {tgt : Player} {R W : Board 5}
    (v : Valid H R) (tm : toMove R = opponent tgt) (safe : ¬HasFour H R (opponent tgt))
    (fw : FreezeWatch4 H tgt R)
    (low_eq : ∀ c y, y < 4 → stone (R c) y = stone (W c) y)
    (cf : ClearFreeze4 tgt W) : CanAvoidLoss H tgt R := by
  by_cases win : HasFour H R tgt
  · exact canAvoidLoss_of_win safe win
  · by_cases full : BoardFull H R
    · exact canAvoidLoss_of_boardFull safe full
    · apply canAvoidLoss_of_opp_all safe tm
      intro i li
      have no1 : ¬HasFour H (play R i (opponent tgt)) (opponent tgt) :=
        freeze_attack_safe win safe fw low_eq cf
      have tm1 : toMove (play R i (opponent tgt)) = tgt := by
        rw [toMove_play, tm, opponent_involutive]
      have v1 : Valid H (play R i (opponent tgt)) := play_valid v li
      have low1 : ∀ c y, y < 4 → stone (play R i (opponent tgt) c) y = stone (W c) y := by
        intro c y hy
        by_cases e : c = i
        · subst c
          have hcov := fw.covered i
          rw [play_eq, stone_append, ite_eq_left (by omega)]
          exact low_eq i y hy
        · rw [play_ne _ _ _ _ e]
          exact low_eq c y hy
      by_cases full1 : BoardFull H (play R i (opponent tgt))
      · exact canAvoidLoss_of_boardFull no1 full1
      · by_cases room : (R i).length + 1 < H
        · have lj : Legal H (play R i (opponent tgt)) i := by simpa [Legal, play_eq] using room
          have no2 : ¬HasFour H (play (play R i (opponent tgt)) i tgt) (opponent tgt) :=
            fun bad => no1 (erase_other (player_ne_opponent tgt) bad)
          have low2 : ∀ c y, y < 4 →
              stone (play (play R i (opponent tgt)) i tgt c) y = stone (W c) y := by
            intro c y hy
            by_cases e : c = i
            · subst c
              have hcov := fw.covered i
              rw [play_eq, stone_append, ite_eq_left (by simp [play_eq]; omega)]
              exact low1 i y hy
            · rw [play_ne _ _ _ _ e]
              exact low1 c y hy
          exact canAvoidLoss_of_move no1 tm1 lj
            (freeze_canAvoidLoss (play_valid v1 lj) (by rw [toMove_play, tm1]) no2
              (fw.step_pair i) low2 cf)
        · obtain ⟨j, lj⟩ := exists_legal v1 full1
          have cap : (R i).length + 1 = H := by unfold Legal at li; omega
          have no2 : ¬HasFour H (play (play R i (opponent tgt)) j tgt) (opponent tgt) :=
            fun bad => no1 (erase_other (player_ne_opponent tgt) bad)
          have low2 : ∀ c y, y < 4 →
              stone (play (play R i (opponent tgt)) j tgt c) y = stone (W c) y := by
            intro c y hy
            by_cases e : c = j
            · subst c
              have hcov := fw.covered.put i (opponent tgt) j
              rw [play_eq, stone_append, ite_eq_left (by omega)]
              exact low1 j y hy
            · rw [play_ne _ _ _ _ e]
              exact low1 c y hy
          exact canAvoidLoss_of_move no1 tm1 lj
            (freeze_canAvoidLoss (play_valid v1 lj) (by rw [toMove_play, tm1]) no2
              (fw.step_cap_handoff cap j) low2 cf)
termination_by remaining H R
decreasing_by
  all_goals
    have r1 := remaining_play_lt (p := opponent tgt) v li
    have r2 := remaining_play_lt (p := tgt) v1 lj
    omega

private theorem normal_attack_low {H : Nat} {tgt : Player} {R V W : Board 5} {i : Fin 5}
    (live : ¬HasFour H R tgt)
    (wl : WatchLock4 H tgt R V)
    (low_eq : ∀ c y, y < 4 → stone (play R i (opponent tgt) c) y = stone (W c) y)
    (poss_ok : ∀ c y, 4 ≤ y → y < H →
      stone (play R i (opponent tgt) c) y = some (opponent tgt) → PossHigh4 tgt W c y)
    (cl : Clear4 tgt W)
    (bad : HasFour H (play R i (opponent tgt)) (opponent tgt)) :
    HasFour 4 W (opponent tgt) := by
  have hwatch_play : ∀ c y, 4 ≤ y → y < H →
      stone (play R i (opponent tgt) c) y = some (opponent tgt) →
      stone (R c) (y - 1) = some tgt := by
    intro c y lo hi hs
    by_cases e : c = i
    · subst c; rw [play_eq] at hs; exact wl.watch i y lo hi hs
    · rw [play_ne _ _ _ _ e] at hs
      exact wl.watch c y lo hi (stone_held hs _)
  have dir_low (x y dx dy : Int) (sdir : Dir dx dy)
      (df : HasFourDir H (play R i (opponent tgt)) (opponent tgt) x y dx dy)
      (putR : HasFourDir H R tgt x (y - 1) dx dy → HasFour H R tgt) :
      HasFourDir 4 W (opponent tgt) x y dx dy := by
    by_cases hhi : ∃ k : Fin 4, (4 : Int) ≤ y + (k : Int) * dy
    · exfalso
      obtain ⟨k_hi, hy_hi⟩ := hhi
      have hcand : CrossCand4 tgt W x y dx dy := by
        refine ⟨sdir, ⟨k_hi, hy_hi⟩, fun k => ?_⟩
        obtain ⟨c, hx, hyl, hyH, hs⟩ := cellAtInt_some (df k)
        refine ⟨c, hx, hyl, ?_, ?_⟩
        · intro hlt
          rw [← low_eq c _ (by omega)]
          exact hs
        · intro hge
          exact poss_ok c _ (by omega) (by omega) hs
      apply live
      apply putR
      intro k
      obtain ⟨c, hx, hyl, hyH, hs⟩ := cellAtInt_some (df k)
      have hdy := sdir.2
      have hk := k.isLt
      have hkhi := k_hi.isLt
      have hge1 : 1 ≤ y + (k : Int) * dy := by
        rcases hdy with rfl | rfl | rfl <;> omega
      have hsub : (y - 1 + (k : Int) * dy).toNat = (y + (k : Int) * dy).toNat - 1 := by omega
      rw [hx, cellAtInt_fin _ c _ (by omega) (by omega), hsub]
      by_cases hge4 : (4 : Int) ≤ y + (k : Int) * dy
      · exact hwatch_play c _ (by omega) (by omega) hs
      · have hng := cl x y dx dy hcand k c hx (by omega)
        have hsW : stone (W c) (y + (k : Int) * dy).toNat = some (opponent tgt) := by
          rw [← low_eq c _ (by omega)]
          exact hs
        have hlt_prev : (y + (k : Int) * dy).toNat - 1 < 4 := by omega
        have hlow_prev : stone (R c) ((y + (k : Int) * dy).toNat - 1) =
            stone (W c) ((y + (k : Int) * dy).toNat - 1) := by
          rw [← low_eq c _ hlt_prev]
          by_cases e : c = i
          · subst c
            rw [play_eq, stone_append]
            have hrb := stone_bound _ _ _ hs
            rw [play_eq, List.length_append, List.length_singleton] at hrb
            rw [ite_eq_left (by omega)]
          · rw [play_ne _ _ _ _ e]
        rw [hlow_prev]
        by_contra hne
        exact hng ⟨by omega, by omega, hsW, hne⟩
    · intro k
      obtain ⟨c, hx, hyl, _, hs⟩ := cellAtInt_some (df k)
      have hlt4 : y + (k : Int) * dy < 4 := by
        by_contra hge
        exact hhi ⟨k, by omega⟩
      rw [hx, cellAtInt_fin _ c _ hyl hlt4, ← low_eq c _ (by omega)]
      exact hs
  rcases bad with ⟨x, y, df⟩ | ⟨x, y, df⟩ | ⟨x, y, df⟩ | ⟨x, y, df⟩
  · have hlt := vertical_below4 wl.watch df
    exact .inl ⟨x, y, fun k => by
      obtain ⟨c, hx, hyl, hy4, hs⟩ := cellAtInt_some (hlt k)
      rw [hx, cellAtInt_fin _ c _ hyl hy4, ← low_eq c _ (by omega)]
      exact hs⟩
  · exact .inr (.inl ⟨x, y, dir_low x y 1 0 ⟨rfl, .inl rfl⟩ df (fun d => .inr (.inl ⟨_, _, d⟩))⟩)
  · exact .inr (.inr (.inl ⟨x, y, dir_low x y 1 1 ⟨rfl, .inr (.inl rfl)⟩ df
      (fun d => .inr (.inr (.inl ⟨_, _, d⟩)))⟩))
  · exact .inr (.inr (.inr ⟨x, y, dir_low x y 1 (-1) ⟨rfl, .inr (.inr rfl)⟩ df
      (fun d => .inr (.inr (.inr ⟨_, _, d⟩)))⟩))

/-! ### 5. `WatchLock4` Transitions and Main Lifting Theorem -/

private lemma WatchLock4.silent_poss {H : Nat} {tgt : Player} {R V : Board 5} {i : Fin 5}
    (wl : WatchLock4 H tgt R V) (li : Legal H R i)
    (ge : 4 ≤ (R i).length)
    {c : Fin 5} {y : Nat} (lo : 4 ≤ y) (hi : y < H)
    (hs : stone (play R i (opponent tgt) c) y = some (opponent tgt)) :
    PossHigh4 tgt V c y := by
  have hlenV : 4 ≤ (V c).length := by
    have hsz := wl.view.size c
    unfold count4 at hsz
    by_cases e : c = i
    · subst c; rw [ite_eq_right (by omega)] at hsz; omega
    · rw [play_ne _ _ _ _ e] at hs
      have hb := stone_bound _ _ _ hs
      rw [ite_eq_right (by omega)] at hsz; omega
  have h4 : y = 4 → stone (V c) 3 = some tgt := by
    intro rfl
    rw [wl.view.low c 3 (by decide)]
    by_cases e : c = i
    · subst c; rw [play_eq] at hs; exact wl.watch i 4 le_rfl hi hs
    · rw [play_ne _ _ _ _ e] at hs; exact wl.watch c 4 le_rfl hi (stone_held hs _)
  refine ⟨hlenV, h4, fun _ => ⟨?_, ?_⟩⟩
  · intro hlock
    by_cases e : c = i
    · subst c
      rw [play_eq, stone_append] at hs
      split at hs
      · exact wl.even_lock i hlock y lo hs
      · split at hs
        · rename_i heq
          rcases hlock with hv4 | htop
          · have hsz := wl.view.size i
            unfold count4 at hsz
            rw [ite_eq_right (by omega)] at hsz
            omega
          · have hH := wl.top i htop
            have hlt : (R i).length < H := li
            omega
        · cases hs
    · rw [play_ne _ _ _ _ e] at hs
      exact wl.even_lock c hlock y lo hs
  · intro hv5 hs3
    by_cases e : c = i
    · subst c
      rw [play_eq, stone_append] at hs
      split at hs
      · exact wl.odd_lock i hv5 hs3 y lo hs
      · split at hs
        · rename_i heq
          have hsz := wl.view.size i
          unfold count4 at hsz
          rw [ite_eq_right (by omega)] at hsz
          omega
        · cases hs
    · rw [play_ne _ _ _ _ e] at hs
      exact wl.odd_lock c hv5 hs3 y lo hs

private lemma WatchLock4.visible_poss {H : Nat} {tgt : Player} {R V : Board 5} {i : Fin 5}
    (wl : WatchLock4 H tgt R V) (odd : H % 2 = 1) (li : Legal H R i)
    (ns : ¬(4 ≤ (R i).length ∧ (R i).length + 1 < H)) (liV : Legal 5 V i)
    {c : Fin 5} {y : Nat} (lo : 4 ≤ y) (hi : y < H)
    (hs : stone (play R i (opponent tgt) c) y = some (opponent tgt)) :
    PossHigh4 tgt (play V i (opponent tgt)) c y := by
  have m := wl.view.put odd li ns (opponent tgt)
  have hlenW : 4 ≤ (play V i (opponent tgt) c).length := by
    have hsz := m.size c
    have hb := stone_bound _ _ _ hs
    unfold count4 at hsz
    rw [ite_eq_right (by omega)] at hsz
    omega
  have h4 : y = 4 → stone (play V i (opponent tgt) c) 3 = some tgt := by
    intro rfl
    rw [m.low c 3 (by decide)]
    have hsup : stone (R c) 3 = some tgt := by
      by_cases e : c = i
      · subst c; rw [play_eq] at hs; exact wl.watch i 4 le_rfl hi hs
      · rw [play_ne _ _ _ _ e] at hs; exact wl.watch c 4 le_rfl hi (stone_held hs _)
    by_cases e : c = i
    · subst c; rw [play_eq]; exact stone_held hsup _
    · rw [play_ne _ _ _ _ e]; exact hsup
  refine ⟨hlenW, h4, fun hgt4 => ⟨?_, ?_⟩⟩
  · intro hlock
    by_cases e : c = i
    · subst c
      have hb := stone_bound _ _ _ hs
      rcases hlock with hw4 | htop
      · have hsz := m.size i
        unfold count4 at hsz
        unfold Legal at li
        have hcap : (R i).length + 1 = H := by
          simp only [play_eq, List.length_append, List.length_singleton] at hb
          omega
        simp only [play_eq, List.length_append, List.length_singleton, hcap] at hsz
        simp only [play_eq, List.length_append, List.length_singleton] at hw4
        rw [ite_eq_right (by omega)] at hsz
        omega
      · have hv4 : (V i).length = 4 := by
          rw [play_eq, stone_append] at htop
          split at htop
          · unfold Legal at liV; omega
          · split at htop
            · omega
            · cases htop
        rw [play_eq, stone_append] at hs
        split at hs
        · exact wl.even_lock i (.inl hv4) y lo hs
        · split at hs
          · rename_i heq
            unfold Legal at li
            have hcap : (R i).length + 1 = H := by omega
            omega
          · cases hs
    · rw [play_ne _ _ _ _ e] at hs
      unfold Locked4 at hlock
      rw [play_ne _ _ _ _ e] at hlock
      exact wl.even_lock c hlock y lo hs
  · intro hw5 hs3
    by_cases e : c = i
    · subst c
      have hv4 : (V i).length = 4 := by
        simp only [play_eq, List.length_append, List.length_singleton] at hw5
        omega
      have hcap3 := wl.cap_def i hv4
      rw [play_eq, stone_append, ite_eq_left (by omega), hcap3] at hs3
      exact (player_ne_opponent tgt (Option.some.inj hs3)).elim
    · rw [play_ne _ _ _ _ e] at hw5 hs3 hs
      exact wl.odd_lock c hw5 hs3 y lo hs

private lemma WatchLock4.step_silent {H : Nat} {tgt : Player} {R V : Board 5} {i : Fin 5}
    (wl : WatchLock4 H tgt R V) (li : Legal H R i)
    (ge : 4 ≤ (R i).length) (room : (R i).length + 1 < H) :
    WatchLock4 H tgt (play (play R i (opponent tgt)) i tgt) V := by
  refine ⟨wl.view.step_silent ge, wl.cap_def, ?_, ?_, ?_, ?_⟩
  · intro c y lo hi hs
    by_cases e : c = i
    · subst c
      rw [play_eq, stone_append] at hs
      split at hs
      · rw [play_eq] at hs
        have h1 := stone_append_other (player_ne_opponent tgt) hs
        have hcov := wl.watch i y lo hi h1
        have hb := stone_bound _ _ _ hcov
        rw [play_eq, stone_append, ite_eq_left (by simp [play_eq]; omega)]
        rw [play_eq, stone_append, ite_eq_left (by omega)]
        exact hcov
      · split at hs
        · rename_i heq
          simp only [play_eq, List.length_append, List.length_singleton] at heq
          rw [play_eq, stone_append, ite_eq_right (by simp [play_eq]; omega),
              ite_eq_left (by simp [play_eq]; omega)]
        · cases hs
    · rw [play_ne _ _ _ _ e, play_ne _ _ _ _ e] at hs ⊢
      exact wl.watch c y lo hi hs
  · intro c htop
    by_cases e : c = i
    · subst c
      have hH := wl.top i htop
      have hlt : (R i).length < H := li
      omega
    · rw [play_ne _ _ _ _ e, play_ne _ _ _ _ e]
      exact wl.top c htop
  · intro c hlock y lo hs
    by_cases e : c = i
    · subst c
      rw [play_eq] at hs
      have h1 := stone_append_other (player_ne_opponent tgt) hs
      rw [play_eq, stone_append] at h1
      split at h1
      · exact wl.even_lock i hlock y lo h1
      · split at h1
        · rename_i heq
          rcases hlock with hv4 | htop
          · have hsz := wl.view.size i
            unfold count4 at hsz
            rw [ite_eq_right (by omega)] at hsz
            omega
          · have hH := wl.top i htop
            have hlt : (R i).length < H := li
            omega
        · cases h1
    · rw [play_ne _ _ _ _ e, play_ne _ _ _ _ e] at hs
      exact wl.even_lock c hlock y lo hs
  · intro c hv5 hs3 y lo hs
    by_cases e : c = i
    · subst c
      rw [play_eq] at hs
      have h1 := stone_append_other (player_ne_opponent tgt) hs
      rw [play_eq, stone_append] at h1
      split at h1
      · exact wl.odd_lock i hv5 hs3 y lo h1
      · split at h1
        · rename_i heq
          have hsz := wl.view.size i
          unfold count4 at hsz
          rw [ite_eq_right (by omega)] at hsz
          omega
        · cases h1
    · rw [play_ne _ _ _ _ e, play_ne _ _ _ _ e] at hs
      exact wl.odd_lock c hv5 hs3 y lo hs

private lemma WatchLock4.step_visible {H : Nat} {tgt : Player} {R V : Board 5} {i j : Fin 5}
    (wl : WatchLock4 H tgt R V) (odd : H % 2 = 1) (li : Legal H R i)
    (ns : ¬(4 ≤ (R i).length ∧ (R i).length + 1 < H))
    (liV : Legal 5 V i) (ljV : Legal 5 (play V i (opponent tgt)) j)
    (h3 : (V i).length = 3 → j = i) :
    WatchLock4 H tgt (play (play R i (opponent tgt)) j tgt)
      (play (play V i (opponent tgt)) j tgt) := by
  have m := wl.view.put odd li ns (opponent tgt)
  have u := m.put_reply ljV tgt
  refine ⟨u, ?_, ?_, ?_, ?_, ?_⟩
  · -- cap_def
    intro c hc4
    by_cases ej : c = j
    · subst c
      simp only [play_eq, List.length_append, List.length_singleton] at hc4
      rw [play_eq, stone_append, ite_eq_right (by omega), ite_eq_left (by omega)]
    · rw [play_ne _ _ _ _ ej] at hc4 ⊢
      by_cases ei : c = i
      · subst c
        simp only [play_eq, List.length_append, List.length_singleton] at hc4
        exact (ej (h3 (by omega)).symm).elim
      · rw [play_ne _ _ _ _ ei] at hc4 ⊢
        exact wl.cap_def c hc4
  · -- watch
    intro c y lo hi hs
    by_cases ej : c = j
    · subst c
      rw [play_eq, stone_append] at hs
      split at hs
      · have h1 := stone_append_other (player_ne_opponent tgt) hs
        have hsup : stone (R j) (y - 1) = some tgt := by
          by_cases eji : j = i
          · subst j; rw [play_eq] at h1; exact wl.watch i y lo hi h1
          · rw [play_ne _ _ _ _ eji] at h1; exact wl.watch j y lo hi (stone_held h1 _)
        have hsup1 : stone (play R i (opponent tgt) j) (y - 1) = some tgt := by
          by_cases eji : j = i
          · subst j; rw [play_eq]; exact stone_held hsup _
          · rw [play_ne _ _ _ _ eji]; exact hsup
        rw [play_eq]
        exact stone_held hsup1 _
      · split at hs
        · rename_i heq
          simp only [List.length_append, List.length_singleton] at heq
          rw [play_eq, stone_append, ite_eq_right (by omega), ite_eq_left (by omega)]
        · cases hs
    · rw [play_ne _ _ _ _ ej] at hs ⊢
      by_cases ei : c = i
      · subst c
        by_cases hlt3 : (R i).length < 3
        · have hb := stone_bound _ _ _ hs
          simp only [play_eq, List.length_append, List.length_singleton] at hb
          omega
        · by_cases heq3 : (R i).length = 3
          · have hv3 : (V i).length = 3 := by
              have hsz := wl.view.size i; unfold count4 at hsz; rw [ite_eq_left (by omega)] at hsz; omega
            exact (ej (h3 hv3).symm).elim
          · have hcap : (R i).length + 1 = H := by unfold Legal at li; omega
            have hlen1 : (play R i (opponent tgt) i).length = H := by simp [play_eq, hcap]
            rw [stone_append, ite_eq_left (by omega), play_eq] at hs
            have hsup := wl.watch i y lo hi hs
            rw [play_eq]
            exact stone_held hsup _
      · rw [play_ne _ _ _ _ ei] at hs ⊢
        exact wl.watch c y lo hi hs
  · -- top
    intro c htop
    by_cases ej : c = j
    · subst c
      rw [play_eq] at htop
      have h1 := stone_append_other (player_ne_opponent tgt) htop
      have hb := stone_bound _ _ _ h1
      unfold Legal at ljV
      omega
    · rw [play_ne _ _ _ _ ej] at htop ⊢
      by_cases ei : c = i
      · subst c
        rw [play_eq, stone_append] at htop
        split at htop
        · unfold Legal at liV; omega
        · split at htop
          · rename_i hv4
            have hsz := wl.view.size i
            unfold count4 at hsz
            have hge4 : 4 ≤ (R i).length := by
              split at hsz <;> omega
            have hcap : (R i).length + 1 = H := by unfold Legal at li; omega
            simp [play_eq, hcap]
          · cases htop
      · rw [play_ne _ _ _ _ ei] at htop ⊢
        exact wl.top c htop
  · -- even_lock
    intro c hlock y lo hs
    have h1 : stone (play R i (opponent tgt) c) y = some (opponent tgt) := by
      by_cases ej : c = j
      · subst c; rw [play_eq] at hs; exact stone_append_other (player_ne_opponent tgt) hs
      · rwa [play_ne _ _ _ _ ej] at hs
    rcases hlock with hc4 | htop
    · have hsz := u.size c
      have hb := stone_bound _ _ _ h1
      by_cases ej : c = j
      · subst c
        simp only [play_eq, List.length_append, List.length_singleton] at hc4
        have hszm := m.size j
        unfold count4 at hszm
        have hlt4 : (play R i (opponent tgt) j).length < 4 := by split at hszm <;> omega
        omega
      · rw [play_ne _ _ _ _ ej] at hc4
        by_cases ei : c = i
        · subst c
          simp only [play_eq, List.length_append, List.length_singleton] at hc4
          exact (ej (h3 (by omega)).symm).elim
        · rw [play_ne _ _ _ _ ei] at hc4 h1
          exact wl.even_lock c (.inl hc4) y lo h1
    · by_cases ej : c = j
      · subst c
        rw [play_eq] at htop
        have h1v := stone_append_other (player_ne_opponent tgt) htop
        have hb := stone_bound _ _ _ h1v
        unfold Legal at ljV
        omega
      · rw [play_ne _ _ _ _ ej] at htop
        by_cases ei : c = i
        · subst c
          rw [play_eq, stone_append] at htop
          split at htop
          · unfold Legal at liV; omega
          · split at htop
            · rename_i hv4
              have hsz := wl.view.size i
              unfold count4 at hsz
              have hge4 : 4 ≤ (R i).length := by split at hsz <;> omega
              have hcap : (R i).length + 1 = H := by unfold Legal at li; omega
              rw [play_eq, stone_append] at h1
              split at h1
              · exact wl.even_lock i (.inl hv4.symm) y lo h1
              · split at h1
                · omega
                · cases h1
            · cases htop
        · rw [play_ne _ _ _ _ ei] at htop h1
          exact wl.even_lock c (.inr htop) y lo h1
  · -- odd_lock
    intro c hc5 hs3 y lo hs
    have h1 : stone (play R i (opponent tgt) c) y = some (opponent tgt) := by
      by_cases ej : c = j
      · subst c; rw [play_eq] at hs; exact stone_append_other (player_ne_opponent tgt) hs
      · rwa [play_ne _ _ _ _ ej] at hs
    by_cases ej : c = j
    · subst c
      have hw4 : (play V i (opponent tgt) j).length = 4 := by
        simp only [play_eq, List.length_append, List.length_singleton] at hc5
        omega
      rw [play_eq, stone_append, ite_eq_left (by omega)] at hs3
      by_cases eji : j = i
      · subst j
        by_cases hv3 : (V i).length = 3
        · have hsz := wl.view.size i
          unfold count4 at hsz
          have hr3 : (R i).length = 3 := by split at hsz <;> omega
          have hb := stone_bound _ _ _ h1
          simp only [play_eq, List.length_append, List.length_singleton] at hb
          omega
        · simp only [play_eq, List.length_append, List.length_singleton] at hw4
          omega
      · rw [play_ne _ _ _ _ eji] at hw4 hs3
        have hcap := wl.cap_def j hw4
        rw [hcap] at hs3
        exact (player_ne_opponent tgt (Option.some.inj hs3)).elim
    · rw [play_ne _ _ _ _ ej] at hc5 hs3
      by_cases ei : c = i
      · subst c
        have hv4 : (V i).length = 4 := by
          simp only [play_eq, List.length_append, List.length_singleton] at hc5
          omega
        rw [play_eq, stone_append, ite_eq_left (by omega), wl.cap_def i hv4] at hs3
        exact (player_ne_opponent tgt (Option.some.inj hs3)).elim
      · rw [play_ne _ _ _ _ ei] at hc5 hs3 h1
        exact wl.odd_lock c hc5 hs3 y lo h1

private lemma freezeWatch4_of_full {H : Nat} {tgt : Player} {R V : Board 5}
    (wl : WatchLock4 H tgt R V) (fullV : Full5 V) : FreezeWatch4 H tgt R :=
  ⟨covered4_of_full5 wl.view fullV, wl.watch⟩

private lemma freezeWatch4_of_visible_cap_full {H : Nat} {tgt : Player} {R V : Board 5} {i : Fin 5}
    (wl : WatchLock4 H tgt R V) (odd : H % 2 = 1) (li : Legal H R i)
    (ns : ¬(4 ≤ (R i).length ∧ (R i).length + 1 < H))
    (fullW : Full5 (play V i (opponent tgt))) :
    FreezeWatch4 H tgt (play R i (opponent tgt)) := by
  have m := wl.view.put odd li ns (opponent tgt)
  have cov := covered4_of_full5 m fullW
  have cap : (R i).length + 1 = H := by
    have hci := cov i
    simp only [play_eq, List.length_append, List.length_singleton] at hci
    unfold Legal at li
    omega
  refine ⟨cov, ?_⟩
  intro c y lo hi hs
  by_cases e : c = i
  · subst c
    have hlen : (play R i (opponent tgt) i).length = H := by simp [play_eq, cap]
    rw [stone_append, ite_eq_left (by omega), play_eq] at hs
    have hcov := wl.watch i y lo hi hs
    rw [play_eq]
    exact stone_held hcov _
  · rw [play_ne _ _ _ _ e] at hs ⊢
    exact wl.watch c y lo hi hs

private theorem lift_blind4 {H : Nat} {tgt : Player} {R V : Board 5} {I : Board 5 → Prop}
    (closed : BlindClosed4 tgt I)
    (h5 : 5 ≤ H) (odd : H % 2 = 1)
    (v : Valid H R) (tm : toMove R = opponent tgt) (safe : ¬HasFour H R (opponent tgt))
    (wl : WatchLock4 H tgt R V) (iv : I V) :
    CanAvoidLoss H tgt R := by
  by_cases win : HasFour H R tgt
  · exact canAvoidLoss_of_win safe win
  have nv : ¬HasFour 4 V tgt := fun bad =>
    win (shiftHeight (fun c y hy hs => by rw [← wl.view.low c y hy]; exact hs) (by omega) bad)
  rcases closed.step V iv nv with ⟨fullV, cfV⟩ | ⟨_, clV, go⟩
  · exact freeze_canAvoidLoss v tm safe (freezeWatch4_of_full wl fullV)
      (fun c y hy => (wl.view.low c y hy).symm) cfV
  · apply canAvoidLoss_of_opp_all safe tm
    intro i li
    have tm1 : toMove (play R i (opponent tgt)) = tgt := by
      rw [toMove_play, tm, opponent_involutive]
    have v1 : Valid H (play R i (opponent tgt)) := play_valid v li
    by_cases silent : 4 ≤ (R i).length ∧ (R i).length + 1 < H
    · have lj : Legal H (play R i (opponent tgt)) i := by simpa [Legal, play_eq] using silent.2
      have same_low : ∀ c y, y < 4 → stone (play R i (opponent tgt) c) y = stone (V c) y := by
        intro c y hy
        by_cases e : c = i
        · subst c
          rw [play_eq, stone_append, ite_eq_left (by omega)]
          exact (wl.view.low i y hy).symm
        · rw [play_ne _ _ _ _ e]
          exact (wl.view.low c y hy).symm
      have no1 : ¬HasFour H (play R i (opponent tgt)) (opponent tgt) := fun bad =>
        closed.safe V iv
          (normal_attack_low win wl same_low
            (fun c y lo hi hs => wl.silent_poss li silent.1 lo hi hs) clV bad)
      have no2 : ¬HasFour H (play (play R i (opponent tgt)) i tgt) (opponent tgt) :=
        fun bad => no1 (erase_other (player_ne_opponent tgt) bad)
      have v2 := play_valid (p := tgt) v1 lj
      have wl2 := wl.step_silent li silent.1 silent.2
      exact canAvoidLoss_of_move no1 tm1 lj
        (lift_blind4 closed h5 odd v2 (by rw [toMove_play, tm1]) no2 wl2 iv)
    · obtain ⟨liV, _⟩ := wl.view.visible odd li silent
      obtain ⟨noW, clW, reply⟩ := go i liV
      have m := wl.view.put odd li silent (opponent tgt)
      have no1 : ¬HasFour H (play R i (opponent tgt)) (opponent tgt) := fun bad =>
        noW (normal_attack_low win wl (fun c y hy => (m.low c y hy).symm)
          (fun c y lo hi hs => wl.visible_poss odd li silent liV lo hi hs) clW bad)
      rcases reply with ⟨fullW, cfW⟩ | ⟨j, ljV, res⟩
      · by_cases fullR : BoardFull H (play R i (opponent tgt))
        · exact canAvoidLoss_of_boardFull no1 fullR
        · obtain ⟨j, lj⟩ := exists_legal v1 fullR
          have fw1 := freezeWatch4_of_visible_cap_full wl odd li silent fullW
          have no2 : ¬HasFour H (play (play R i (opponent tgt)) j tgt) (opponent tgt) :=
            fun bad => no1 (erase_other (player_ne_opponent tgt) bad)
          have low2 : ∀ c y, y < 4 →
              stone (play (play R i (opponent tgt)) j tgt c) y =
              stone (play V i (opponent tgt) c) y := by
            intro c y hy
            by_cases e : c = j
            · subst c
              have hcov := fw1.covered j
              rw [play_eq, stone_append, ite_eq_left (by omega)]
              exact (m.low j y hy).symm
            · rw [play_ne _ _ _ _ e]
              exact (m.low c y hy).symm
          exact canAvoidLoss_of_move no1 tm1 lj
            (freeze_canAvoidLoss (play_valid v1 lj) (by rw [toMove_play, tm1]) no2
              (fw1.step_def j) low2 cfW)
      · have lj := m.legal odd h5 v1 ljV
        have no2 : ¬HasFour H (play (play R i (opponent tgt)) j tgt) (opponent tgt) :=
          fun bad => no1 (erase_other (player_ne_opponent tgt) bad)
        have u := m.put_reply ljV tgt
        have v2 := play_valid (p := tgt) v1 lj
        apply canAvoidLoss_of_move no1 tm1 lj
        rcases res with lowwin | ⟨h3, next⟩
        · exact canAvoidLoss_of_win no2
            (shiftHeight (fun c y hy hs => by rw [← u.low c y hy]; exact hs) (by omega) lowwin)
        · exact lift_blind4 closed h5 odd v2 (by rw [toMove_play, tm1]) no2
            (wl.step_visible odd li silent liV ljV h3) next
termination_by remaining H R
decreasing_by
  all_goals
    have r1 := remaining_play_lt (p := opponent tgt) v li
    have r2 := remaining_play_lt (p := tgt) v1 lj
    omega

private lemma watchLock4_initial {H : Nat} {tgt : Player} {R : Board 5}
    (short : ∀ c, (R c).length ≤ 4)
    (top : ∀ c, (R c).length = 4 → stone (R c) 3 = some tgt) :
    WatchLock4 H tgt R R := by
  refine ⟨⟨?_, fun _ _ _ => rfl⟩, top, ?_, ?_, ?_, ?_⟩
  · intro c
    have := short c
    unfold count4
    split <;> omega
  · intro c y lo _ hs
    have hb := stone_bound _ _ _ hs
    simp only [List.length_append, List.length_singleton] at hb
    have hc := short c
    rw [show y - 1 = 3 by omega]
    exact top c (by omega)
  · intro c hs
    have hb := stone_bound _ _ _ hs
    have hc := short c
    omega
  · intro c _ y lo hs
    have hb := stone_bound _ _ _ hs
    have hc := short c
    omega
  · intro c hc5 _ _ _ _
    have hc := short c
    omega

/-! ### 6. Public Entry Theorems (`BlindBook4` → `CanAvoidLoss`) -/

theorem blindBook4_defend {H : Nat} {tgt : Player} {R : Board 5}
    (h5 : 5 ≤ H) (odd : H % 2 = 1)
    (short : ∀ c, (R c).length ≤ 4)
    (top : ∀ c, (R c).length = 4 → stone (R c) 3 = some tgt)
    (tm : toMove R = opponent tgt)
    (safe : ¬HasFour H R (opponent tgt))
    (book : BlindBook4 tgt R) :
    CanAvoidLoss H tgt R := by
  obtain ⟨_, closed, root⟩ := book
  have v : Valid H R := fun c => by have := short c; omega
  exact lift_blind4 closed h5 odd v tm safe (watchLock4_initial short top) root

theorem blindBook4_defend_move {H : Nat} {tgt : Player} {R : Board 5} {j : Fin 5}
    (h5 : 5 ≤ H) (odd : H % 2 = 1)
    (tm : toMove R = tgt)
    (safe : ¬HasFour H R (opponent tgt))
    (lj : Legal H R j)
    (short : ∀ c, (play R j tgt c).length ≤ 4)
    (top : ∀ c, (play R j tgt c).length = 4 → stone (play R j tgt c) 3 = some tgt)
    (book : BlindBook4 tgt (play R j tgt)) :
    CanAvoidLoss H tgt R := by
  apply canAvoidLoss_of_move safe tm lj
  exact blindBook4_defend h5 odd short top
    (by rw [toMove_play, tm])
    (fun bad => safe (erase_other (player_ne_opponent tgt) bad))
    book

end C4W5.OddCompact
