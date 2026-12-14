import C4W5.Compact.LongWallZero.CoverBarrier

/-! The exact scope of the unmodified single-file claim criterion
    on the ordinary-cover family. Safety outside the criterion stays open. -/
namespace Phase5
open Connect4 (Player)
open Connect4.NarrowBoards C4W5
set_option maxHeartbeats 750000
variable {a b u v d e H : Nat}

def CanClaim (H : Nat) (B : B5) : Prop :=
  ∃ q : Fin 5, (H - (B q).length)%2=1 ∧
    ∀ i r, Exceptional B i r ∨ PotExc H B i r → LinesDead H B q (B q).length i r

/-- Three fixed black stones block lines. The fourth stop is the
    black stone in (4,3) or its future claim. One extra stone kills
    the falling diagonal. Indices in this formula are zero based. -/
def Stop (a b : Nat) (x y : Int) : Prop :=
  (x=1 ∧ y=1) ∨ (x=2 ∧ (y=0 ∨ y=2)) ∨ (x=3 ∧ y=2) ∨
  (x=0 ∧ y=3 ∧ 2≤a) ∨ (x=1 ∧ y=2 ∧ b=1)

lemma hit (hb : 1 ≤ b) (f : Valid H (P a b u v d e))
    {x y : Int} (q : Stop a b x y) :
    cellAtInt H (P a b u v d e) x y = some .black ∨
      Claimed 3 (P a b u v d e 3).length x y := by
  have bd := fits.mp f
  have h3 : 3 ≤ H := by omega
  rcases q with ⟨rfl,rfl⟩|⟨rfl,rfl|rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl,ha⟩|⟨rfl,rfl,hb1⟩
  · left; norm_num [cellAtInt,P,wall_b]; omega
  · left; norm_num [cellAtInt,P,mid_b]; exact ⟨by omega,rfl⟩
  · left; norm_num [cellAtInt,P,mid_b]; exact ⟨by omega,rfl⟩
  · by_cases hd : d=0
    · right; subst d; norm_num [P,Claimed]
    · left; norm_num [cellAtInt,P,right_b]
      refine ⟨by omega,?_⟩
      change stone (right d) 2 = some .black
      rw [right_b]; omega
  · left; norm_num [cellAtInt,P,pair_b]; omega
  · left; norm_num [cellAtInt,P,wall_b]; omega

def Site (c r : Nat) : Prop :=
  (c=0 ∧ r=0) ∨ (c=1 ∧ r=0) ∨ (c=3 ∧ r≤1) ∨ (c=4 ∧ r=0)

instance (c r : Nat) : Decidable (Site c r) := by unfold Site; infer_instance
instance (a b : Nat) (x y : Int) : Decidable (Stop a b x y) := by
  unfold Stop; infer_instance

/-- Only the nonvertical lines through the five low exceptional sites
    need a geometric check. All coordinates here are bounded by 4. -/
lemma small : ∀ (k : Bool) (c : Fin 5) (r : Fin 2), Site c.val r.val →
    ∀ s ∈ ([0,1,-1] : List Int), ∀ i : Fin 4, ∃ j : Fin 4,
      let x := (c.val:Int) - i.val + j.val
      let y := (r.val:Int) - i.val*s + j.val*s
      x < 0 ∨ 5 ≤ x ∨ y < 0 ∨ Stop (if k then 2 else 0) (if k then 2 else 1) x y := by
  decide

lemma fourth (hb : 1 ≤ b) (f : Valid H (P a b u v d e)) (good : 2 ≤ a ∨ b=1)
    (i : Fin 5) (r : Nat) (g : Exceptional (P a b u v d e) i r ∨ PotExc H (P a b u v d e) i r) :
    LinesDead H (P a b u v d e) 3 (P a b u v d e 3).length i r := by
  intro s sl j
  have z := special g
  have h : Site i.val r := by
    unfold Site; simp only [Fin.ext_iff] at z; exact z
  have hr : r < 2 := by unfold Site at h; omega
  obtain ⟨l,hl⟩ := small (decide (2≤a)) i ⟨r,hr⟩ h s sl j
  refine ⟨l,?_⟩
  simp only [mul_one]
  dsimp only at hl
  rcases hl with x|x|y|g
  · right; right; omega
  · right; right; omega
  · right; right; omega
  refine (hit hb f ?_).imp_right Or.inl
  unfold Stop at g ⊢
  by_cases t : 2 ≤ a <;> simp [t] at g <;> omega

theorem safe (hh : H%2=0) (hb : 1 ≤ b) (f : Valid H (P a b u v d e))
    (good : 2 ≤ a ∨ b=1) : Safe H (P a b u v d e) := by
  refine claim_safe hh 3 (turn ..) (quiet _ _ _ _ _ _ _ .white) (quiet _ _ _ _ _ _ _ .black) f ?_ (fun i _ => no_top i)
    (fourth hb f good)
  have := fits.mp f; simp [P]; omega

lemma diagonal {q : Fin 5} (hh : H%2=0) (hb : 2 ≤ b) (ha : a≤1)
    (f : Valid H (P a b u v d e)) (hq : (H-(P a b u v d e q).length)%2=1) :
    ¬ LineOK H (P a b u v d e) q (P a b u v d e q).length 0 3 (-1) := by
  have bd := fits.mp f
  have h4 : 4 ≤ H := by omega
  rintro ⟨j,g|g|g⟩
  · fin_cases j <;> norm_num [cellAtInt,P,pair_b,wall_b,mid_b,right_b] at g <;> first | omega | (obtain ⟨_,g⟩ := g; exact (by decide : some Player.white ≠ some Player.black) g)
  · rcases fin5_cases q with rfl|rfl|rfl|rfl|rfl <;>
      norm_num [P,Claimed] at hq g <;> omega
  · simp at g; omega

theorem claim_iff (hh : H%2=0) (hb : 1 ≤ b) (f : Valid H (P a b u v d e)) :
    CanClaim H (P a b u v d e) ↔ 2 ≤ a ∨ b=1 := by
  constructor
  · rintro ⟨q,hq,h⟩
    by_contra! z
    have bottom : Exceptional (P a b u v d e) 3 0 := ⟨rfl,.inl rfl⟩
    apply diagonal hh (b:=b) (by omega) (by omega) f hq
    exact h 3 0 (.inl bottom) (-1) (by decide) 3
  · intro good
    refine ⟨3,?_,fourth hb f good⟩
    have := fits.mp f; simp [P]; omega

end Phase5
