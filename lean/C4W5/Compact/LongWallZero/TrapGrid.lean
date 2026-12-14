import C4W5.Compact.LongWallZero.CoverGrid
import C4W5.Compact.LongWallZero.CoverClaim

/-! Even-row threats in an odd-height column cannot start on the ordinary cone. -/
namespace Phase5
open Connect4 (Player)
open Connect4.NarrowBoards C4W5
set_option maxHeartbeats 750000
variable {a b u v d e H : Nat}

namespace Grid
variable {w : Nat}
lemma catWB (x y : Nat) : wb x ++ wb y = wb (x+y) := by
  induction x with
  | zero => simp [wb]
  | succ x ih => rw [Nat.succ_add]; simp only [wb,List.cons_append,ih]

lemma add_grid (R : Board w) (n m) :
    extend (extend R n) m = extend R (fun i => n i + m i) := by
  funext i; simp [extend,catWB]

theorem later {E : Board w → Prop} {R : Board w}
    {k : Nat} (z : capTest H E (k+1) R) (n) : capTest H E (k+1) (extend R n) := by
  rw [capTest] at z ⊢
  intro m
  rw [add_grid]
  exact z _

theorem further {a' u' v' d' e' : Nat} (ha : a≤a') (hu : u≤u') (hv : v≤v')
    (hd : d≤d') (he : e≤e') :
    ∃ n, extend (P a b u v d e) n = P a' b u' v' d' e' := by
  refine ⟨![a'-a,u'-u,v'-v,d'-d,e'-e],?_⟩
  funext i
  rcases fin5_cases i with rfl|rfl|rfl|rfl|rfl <;>
    simp [extend,P,wall,mid,right,catWB,ha,hu,hd,he]
  rw [show v+1+(v'-v)=v'+1 by omega]

end Grid

namespace Trap

def Target (H : Nat) (R : B5) : Prop :=
  ∃ (t : Fin 5) (ρ : Nat) (x y s : Int) (k : Fin 4),
    (R t).length%2=1 ∧ (R t).length<ρ ∧ ρ<H ∧ ρ%2=0 ∧
    x+k.val*1=t.val ∧ y+k.val*s=ρ ∧
    ∀ j : Fin 4, j≠k → cellAtInt H R (x+j.val*1) (y+j.val*s) = some .black

theorem no_target : ¬Target H (P a b u v d e) := by
  rintro ⟨t,ρ,x,y,s,k,odd,gt,lt,even,hx,hy,other⟩
  let T := P a b (u+H) (v+H) (d+H) e
  suffices line : HasFourDir H T .black x y 1 s from
    blocks (k:=1) (fun i r z => by
      have q := stripe (a:=a) (b:=b) (u:=u+H) (v:=v+H) (d:=d+H) (e:=e) z
      exact q) line
  intro j
  by_cases eq : j=k
  · subst j
    rw [hx,hy,cellAtInt_fin _ _ _ (by omega) (by omega),Int.toNat_natCast]
    rcases fin5_cases t with rfl|rfl|rfl|rfl|rfl <;>
      simp [T,P,wall_b,mid_b,right_b] at odd gt ⊢ <;> omega
  · obtain ⟨i,h,lo,hi,c⟩ := cellAtInt_some (other j eq)
    rw [h,cellAtInt_fin _ _ _ lo hi]
    rcases fin5_cases i with rfl|rfl|rfl|rfl|rfl <;>
      simp [T,P,wall_b,mid_b,right_b] at c ⊢ <;> first | assumption | omega

def Exit (H : Nat) (R : B5) : Prop :=
  HasFour H R .black ∨ BoardFull H R ∨ CanClaim H R ∨ Target H R

theorem no_exit (hh : H%2=0) (hb : 2≤b) (ha : a≤1) (f : Valid H (P a b u v d e)) :
    ¬Exit H (P a b u v d e) := by
  rintro (win|full|claim|long)
  · exact quiet _ _ _ _ _ _ _ .black win
  · have := full 1; simp [P] at this; omega
  · have := (claim_iff hh (by omega) f).mp claim; omega
  · exact no_target long

end Trap
end Phase5
