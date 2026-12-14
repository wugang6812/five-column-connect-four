import C4W5.Compact.LongWallZero.RelayBarrier

/-! Ordinary covers and two transfers use the same barrier. -/
namespace Phase5.Relay
open Connect4 (Player)
open Connect4.NarrowBoards C4W5
set_option maxHeartbeats 1000000
variable {b H k : Nat} {R : B5}

open Grid (after)
variable {i j c : Fin 5} {y : Nat}

def Held (R : B5) (i : Fin 5) (r : Nat) := stone (R i) r = some .black
def Aim (R : B5) (i : Fin 5) (r : Nat) := r < (R i).length → Held R i r

lemma retained {p : Player} (s : Held R c y) (i : Fin 5) : Held (play R i p) c y := by
  unfold Held at *
  by_cases t : c=i
  · subst i; rw [play_eq,stone_append,ite_eq_left (stone_bound _ _ _ s)]; exact s
  · rw [play_ne _ _ _ _ t]; exact s

lemma keep (s : Held R c y) (i j) : Held (after R i j) c y :=
  retained (retained s i) j

lemma aimB (s : Aim R c y) (j) : Aim (play R j .black) c y := by
  intro lt
  by_cases a : y<(R c).length
  · exact retained (s a) _
  by_cases eq : c=j
  · subst j; rw [play_len_self] at lt
    unfold Held; rw [play_eq,stone_append]; split_ifs <;> first | omega | rfl
  · rw [play_ne _ _ _ _ eq] at lt; contradiction

lemma aim (s : Aim R c y) (i j) (skip : (R c).length ≠ y) : Aim (after R i j) c y := by
  apply aimB
  intro lt
  rw [play_len] at lt
  exact retained (s (by split at lt <;> omega)) _

lemma size (R : B5) (i j x : Fin 5) :
    (after R i j x).length = (R x).length + (if x=i then 1 else 0) + (if x=j then 1 else 0) := by
  rw [after,play_len,play_len]

lemma grown (R : B5) (i j x : Fin 5) : (R x).length ≤ (after R i j x).length := by
  rw [size]; omega

lemma less (f : Valid H R) (g : Legal H R i) (l : Legal H (play R i .white) j) :
    remaining H (after R i j) < remaining H R :=
  lt_trans (remaining_play_lt (p:=.black) (play_valid f g) l) (remaining_play_lt f g)

structure Core (H b : Nat) (R : B5) : Prop where
  valid : Valid H R
  turn : toMove R=.white
  now : ¬HasFour H R .white
  clean : Clean R
  top : Top H R
  mark : ∃ q, q ≤ (R 2).length ∧ q ≤ (R 4).length ∧ Mark b q R
  first : (R 0).length%2=0
  wall : Held R 1 (2*b)

lemma Core.stepAt {q : Nat} (s : Core H b R)
    (g : Legal H R i) (l : Legal H (play R i .white) j)
    (cases : i=j ∨ (i≠0 ∧ j≠0 ∧ ((R i).length+1=H ∨ (R i).length=1)))
    (sh : (R 2).length < 2*b ∨ (R 3).length+1 < 2*b)
    (f3 : q ≤ (R 2).length) (f5 : q ≤ (R 4).length)
    (z : Mark b q R)
    (allow : i=3 → (R 3).length+2≤q ∨ (R 3).length%2=1) :
    Core H b (after R i j) ∧ Mark b q (after R i j) := by
  have first := s.first
  have wall : 2*b < (R 1).length := stone_bound _ _ _ s.wall
  have lo : Low b q i.val (R i).length := by
    rcases fin5_cases i with rfl|rfl|rfl|rfl|rfl <;> simp [Low] at allow ⊢ <;> omega
  have m := raiseW z i lo
  have c := cleanW s.clean s.top g
  have sh' : Short b (play R i .white) := by
    unfold Short; rw [play_len,play_len]; split_ifs <;> omega
  have newMark : Mark b q (after R i j) := fun _ _ h => m _ _ (old h)
  refine ⟨⟨play_valid (play_valid s.valid g) l,
    toMove_play_black (toMove_play_white s.turn i) j,
    (fun bad => quiet m c sh' (hasFour_play_other (by decide) bad)),
    ?_,topAfter s.top _ _ (cases.imp_right (fun x => x.2.2)),
    ⟨q,le_trans f3 (grown ..),le_trans f5 (grown ..),newMark⟩,?_,keep s.wall _ _⟩,newMark⟩
  · rintro a y pos ⟨x,y,z⟩
    exact c _ _ pos ⟨old x,old y,old z⟩
  · rw [size]
    rcases cases with rfl|⟨ne,ng,_⟩
    · split <;> omega
    · rw [ite_eq_right (Ne.symm ne),ite_eq_right (Ne.symm ng)]; omega

lemma Core.step (s : Core H b R) (hh : H%2=0)
    (four : (R 3).length=H ∨ (R 3).length%2=1)
    (g : Legal H R i) (l : Legal H (play R i .white) j)
    (cases : i=j ∨ ((R i).length+1=H ∧ (j=1 ∨ j=4 ∨ j=2)))
    (sh : (R 2).length < 2*b ∨ (R 3).length+1 < 2*b) :
    Core H b (after R i j) := by
  obtain ⟨q,f3,f5,m⟩ := s.mark
  refine (s.stepAt g l ?_ sh f3 f5 m ?_).1
  · have := s.first
    rcases cases with eq|⟨cap,r⟩
    · exact .inl eq
    · exact .inr ⟨by intro eq; subst i; omega,by omega,.inl cap⟩
  · rintro rfl; unfold Legal at g; omega

end Phase5.Relay
