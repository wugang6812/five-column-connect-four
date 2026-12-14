import C4W5.Compact.LongWallZero.CoverBarrier

/-! A one-move threat when White takes the third square of file one. -/
namespace Phase5
open Connect4 (Player)
open Connect4.NarrowBoards C4W5
set_option maxHeartbeats 750000
variable {a b u v d e H : Nat}

variable {i j : Fin 5}

def ask (b u v d e : Nat) := play (P 1 b u v d e) 0 .white
def reply (b u v d e : Nat) (j : Fin 5) := play (ask b u v d e) j .black

lemma other {l : Nat} (g : stone (ask b u v d e i) l = some .black) :
    stone (P 1 b u v d e i) l = some .black := by
  by_cases h : i=0
  · subst i; rw [ask,play_eq] at g
    exact stone_append_other (by decide) g
  · rwa [ask,play_ne _ _ _ _ h] at g

lemma no_vertical {x y : Int}
    (s : HasFourDir H (reply b u v d e j) .black x y 0 1) : False := by
  obtain ⟨i,h,g,_,top⟩ := cellAtInt_some (s 3)
  obtain ⟨_,_,y0,_,_⟩ := cellAtInt_some (s 0)
  norm_num at y0
  have ht := stone_bound _ _ _ top
  rw [reply,play_len] at ht
  norm_num at ht h g
  have l : (y+3).toNat ≤ (ask b u v d e i).length := by split at ht <;> omega
  have old (k : Fin 4) (lt : k.val < 3) :
      stone (P 1 b u v d e i) (y.toNat+k.val) = some .black := by
    obtain ⟨c,hc,_,_,t⟩ := cellAtInt_some (s k)
    simp only [mul_zero,mul_one,add_zero] at hc t
    have ci : c=i := Fin.ext (by omega)
    subst c
    apply other
    rw [show y.toNat+k.val=(y+k.val).toNat by omega]
    have lt' : (y+(k.val:Int)).toNat < (ask b u v d e i).length := by omega
    by_cases a : i=j
    · subst j; rwa [reply,play_eq,stone_append,ite_eq_left lt'] at t
    · rwa [reply,play_ne _ _ _ _ a] at t
  exact no_triple (a:=1) (b:=b) (u:=u) (v:=v) (d:=d) (e:=e) i y.toNat .black
    ⟨old 0 (by decide),old 1 (by decide),old 2 (by decide)⟩

def Dark (b d e j : Nat) (x y : Int) :=
  0≤x ∧ x<5 ∧ (x=0 → y=1) ∧ (x=1 → y%2=1 ∨ 2*(b:Int)≤y) ∧
  (x=2 → y%2=0 ∨ j=2) ∧ (x=3 → (y%2=0 ∧ y≤2*(d:Int)) ∨ j=3) ∧
  (x=4 → y≤2*(e:Int) ∧ (y%2=1 ∨ j=4))

lemma locate (ne : j≠0) {x y : Int}
    (s : cellAtInt H (reply b u v d e j) x y = some .black) : Dark b d e j.val x y := by
  obtain ⟨i,rfl,hy,_,t⟩ := cellAtInt_some s
  have q : stone (P 1 b u v d e i) y.toNat = some .black ∨
      (i=j ∧ y.toNat = (P 1 b u v d e i).length) := by
    by_cases c : i=j
    · subst j; rw [reply,play_eq,stone_append] at t
      split at t
      · exact .inl (other t)
      · split at t
        · right; refine ⟨rfl,?_⟩
          unfold ask at *; rw [← play_ne (P 1 b u v d e) 0 i .white ne]; assumption
        · contradiction
    · rw [reply,play_ne _ _ _ _ c] at t; exact .inl (other t)
  rcases fin5_cases i with rfl|rfl|rfl|rfl|rfl <;>
    simp [P,pair_b,wall_b,mid_b,right_b,Dark] at q ⊢ <;> simp only [Fin.ext_iff] at ne q <;> omega

/-- Sufficient room on either right file relative to the height of the
    second file excludes an immediate Black counter-win. -/
lemma clean (hb : 2≤b) (small : d+2≤b ∨ e+2≤b) (ne : j≠0) :
    ¬ HasFour H (reply b u v d e j) .black := by
  have cut {x y z : Int} (sl : z=0 ∨ z=1 ∨ z= -1)
      (s : HasFourDir H (reply b u v d e j) .black x y 1 z) : False := by
    have r0 := locate ne (s 0)
    have r1 := locate ne (s 1)
    have r2 := locate ne (s 2)
    have r3 := locate ne (s 3)
    have start : x=0 ∨ x=1 := by
      have h := r0.1; have g := r3.2.1
      norm_num at h g; omega
    rcases start with rfl|rfl <;> rcases sl with rfl|rfl|rfl <;>
      norm_num [Dark] at r0 r1 r2 r3 <;> omega
  rintro (⟨x,y,s⟩|⟨x,y,s⟩|⟨x,y,s⟩|⟨x,y,s⟩)
  · exact no_vertical s
  · exact cut (by decide) s
  · exact cut (by decide) s
  · exact cut (by decide) s

lemma win (hb : 2≤b) (hi : 4≤H) (ne : j≠0) :
    HasFour H (play (reply b u v d e j) 0 .white) .white := by
  refine .inr (.inr (.inr ⟨0,3,?_⟩))
  have col (i) : play (reply b u v d e j) 0 .white i =
      play (play (ask b u v d e) 0 .white) j .black i := by
    by_cases h : i=0
    · subst i; rw [play_eq,play_ne _ _ _ _ (Ne.symm ne),play_eq,reply,play_ne _ _ _ _ (Ne.symm ne)]
    · by_cases g : i=j
      · subst i; rw [play_ne _ _ _ _ h,reply,play_eq,play_eq,play_ne _ _ _ _ h]
      · rw [play_ne _ _ _ _ h,reply,play_ne _ _ _ _ g,play_ne _ _ _ _ g,play_ne _ _ _ _ h]
  rw [funext col]
  apply hasFourDir_play_mono
  rw [ask,P,play_ofCols_0,play_ofCols_0]
  intro k
  fin_cases k <;> norm_num [cellAtInt,wall_w,mid_w,right_w] <;> first | omega | exact ⟨by omega,rfl⟩

end Phase5
