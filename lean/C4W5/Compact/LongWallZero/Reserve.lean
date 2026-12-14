import C4W5.Compact.LongWallZero.Victory

/-! A height-independent pairing theorem. A fixed point of the
    involution outside q has even remaining capacity. Two distinct
    partners have equal remaining parity. When White caps one, Black
    changes to its partner. Black reaches L in q before exhaustion. -/
namespace Phase5.Reserve
open Connect4 (Player)
open Connect4.NarrowBoards C4W5
set_option maxHeartbeats 1200000
variable {w H L : Nat} {R : Board w} {i j q : Fin w} {f : Fin w → Fin w}

def round (R : Board w) (i j : Fin w) := play (play R i .white) j .black

lemma length (R : Board w) (i j c : Fin w) :
    (round R i j c).length=(R c).length+(if c=i then 1 else 0)+(if c=j then 1 else 0) := by
  have size (B : Board w) (x : Fin w) (p : Player) :
      (play B x p c).length=(B c).length+(if c=x then 1 else 0) := by
    by_cases a : c=x
    · subst c;simp [play_eq]
    · simp [play_ne _ _ _ _ a,a]
  unfold round
  rw [size,size]

def Rule (H : Nat) (f : Fin w → Fin w) (R : Board w) (i j : Fin w) :=
  i=j ∨ ((R i).length+1=H ∧ j=f i ∧ i≠j)

structure Layout (H : Nat) (q : Fin w) (L : Nat) (f : Fin w → Fin w) (R : Board w) : Prop where
  target : (R q).length%2=L%2
  single : ∀ c, c≠q → f c=c → (R c).length%2=H%2
  pairs : ∀ c, (R c).length%2=(R (f c)).length%2

lemma Layout.reply (s : Layout H q L f R) (v : Valid H R) (limit : L≤H)
    (room : (R q).length<L) (g : Legal H R i) :
    ∃ j, Legal H (play R i .white) j ∧ Rule H f R i j := by
  have len : (R i).length<H := g
  by_cases cap : (R i).length+1=H
  · have ne : i≠q := by rintro rfl;have := s.target;omega
    have nf : f i≠i := by intro e;have := s.single i ne e;omega
    have p := s.pairs i
    have r := v (f i)
    exact ⟨f i,by unfold Legal;rw [play_ne _ _ _ _ nf];omega,.inr ⟨cap,rfl,Ne.symm nf⟩⟩
  exact ⟨i,by simp [Legal,play_eq];omega,.inl rfl⟩

lemma Layout.next (s : Layout H q L f R) (inv : ∀ c, f (f c)=c)
    (fix : f q=q) (act : Rule H f R i j) : Layout H q L f (round R i j) := by
  have t := s.target
  rcases act with rfl|⟨_,rfl,ne⟩
  · constructor
    · rw [length];split <;> omega
    · intro c a b;have := s.single c a b;rw [length];split <;> omega
    · intro c;have := s.pairs c;rw [length,length];split_ifs <;> omega
  have nq : q≠i := by rintro rfl;exact ne fix.symm
  have qf : q≠f i := by intro e;apply nq;rw [←inv i,←e,fix]
  constructor
  · rw [length];simp [nq,qf,t]
  · intro c a b
    have d := s.single c a b
    have ci : c≠i := by rintro rfl;exact ne b.symm
    have cf : c≠f i := by intro e;apply ci;rw [←inv i,←e,b]
    rw [length];simp [ci,cf,d]
  intro c
  have d := s.pairs c
  have fi : f c=i ↔ c=f i := ⟨fun e => by rw [←e,inv],fun e => by rw [e,inv]⟩
  have ff : f c=f i ↔ c=i := ⟨fun e => by rw [←inv c,e,inv],fun e => by rw [e]⟩
  rw [length,length,if_congr fi rfl rfl,if_congr ff rfl rfl]
  split_ifs <;> omega

theorem force (q : Fin w) (L : Nat) (f : Fin w → Fin w)
    (inv : ∀ c, f (f c)=c) (fix : f q=q) (limit : L≤H)
    (I : Board w → Prop)
    (now : ∀ B, I B → ¬HasFour H B .white)
    (hit : ∀ B, I B → L≤(B q).length → HasFour H B .black)
    (step : ∀ B, I B → ¬HasFour H B .black → (B q).length<L →
      ∀ i j, Legal H B i → Legal H (play B i .white) j →
      Rule H f B i j → I (round B i j))
    {R : Board w} (v : Valid H R) (tm : toMove R=.white)
    (s : Layout H q L f R) (a : I R) : Victory H R := by
  by_cases nb : HasFour H R .black
  · exact victory_end (now R a) nb
  have room : (R q).length<L := by by_contra! out;exact nb (hit R a out)
  refine victory_reply v tm ⟨q,by unfold Legal;omega⟩ ?_
  intro i g
  obtain ⟨j,l,y⟩ := s.reply v limit room g
  exact ⟨j,l,force q L f inv fix limit I now hit step (R:=round R i j)
    (play_valid (play_valid v g) l) (toMove_play_black (toMove_play_white tm i) j)
    (s.next inv fix y) (step R a nb room i j g l y)⟩
termination_by remaining H R
decreasing_by exact lt_trans (remaining_play_lt (p:=.black) (play_valid v g) l) (remaining_play_lt v g)

end Phase5.Reserve
