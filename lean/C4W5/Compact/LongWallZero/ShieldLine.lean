import C4W5.Compact.LongWallZero.ShieldGuard
/- Analytic generalization of the CrestLines, CrestFence, and CrestChase shield lemmas. -/
namespace Phase5.Slope.Shield
open Connect4 (Player)
open Connect4.NarrowBoards C4W5
set_option maxHeartbeats 3000000
variable {H p m n b a d u v e : Nat} {R : B5} {i j : Fin 5}
open Grid (after)
open Relay
variable [pinAt : Post]


lemma ascending (ok : n+3<H)
    (u : Held R 1 n) (c : Held R 2 (n+1)) (x : Held R 3 (n+2))
    (y : Held R 4 (n+3)) : HasFour H R .black := by
  refine .inr (.inr (.inl ⟨1,(n:Int),?_⟩))
  intro k;fin_cases k
  · exact cell u (by omega)
  · convert cell c (H:=H) (by omega) using 2 <;> norm_num
  · convert cell x (H:=H) (by omega) using 2 <;> norm_num
  · convert cell y (H:=H) (by omega) using 2 <;> norm_num

lemma descending (ok : n+3<H)
    (u : Held R 1 (n+3)) (c : Held R 2 (n+2)) (x : Held R 3 (n+1))
    (y : Held R 4 n) : HasFour H R .black := by
  refine .inr (.inr (.inr ⟨1,((n+3:Nat):Int),?_⟩))
  intro k;fin_cases k
  · exact cell u (by omega)
  · convert cell c (H:=H) (by omega) using 2 <;> norm_num;omega
  · convert cell x (H:=H) (by omega) using 2 <;> norm_num;omega
  · convert cell y (H:=H) (by omega) using 2 <;> norm_num

lemma Frame.row (s : Frame H p m R)
    (c : Held R 2 (p+6)) (x : Held R 3 (p+6)) (y : Held R 4 (p+6)) : HasFour H R .black := by
  have h := s.hi
  refine .inr (.inl ⟨1,((p+6:Nat):Int),?_⟩)
  intro k;fin_cases k <;> simp only [mul_zero,add_zero]
  · exact cell s.top (by omega)
  · exact cell c (by omega)
  · exact cell x (by omega)
  · exact cell y (by omega)

lemma Frame.down (s : Frame H p m R)
    (c : Held R 2 (p+5)) (x : Held R 3 (p+4)) (y : Held R 4 (p+3)) : HasFour H R .black :=
  descending (n:=p+3) (by have := s.hi;omega) s.top c x y

lemma Frame.up (s : Frame H p m R)
    (c : Held R 2 (p+4)) (x : Held R 3 (p+5)) (y : Held R 4 (p+6)) : HasFour H R .black :=
  ascending (n:=p+3) (by have := s.hi;omega) (s.wall _ (by omega) (by have := s.even;omega)) c x y

lemma Frame.lower (s : Frame H p m R)
    (c : Held R 2 (p+4)) (x : Held R 3 (p+3)) (y : Held R 4 (p+2)) : HasFour H R .black :=
  descending (n:=p+2) (by have := s.hi;omega) (s.wall _ (by omega) (by have := s.even;omega)) c x y

lemma Frame.rise (s : Frame H p m R)
    (c : Held R 2 (p+2)) (x : Held R 3 (p+3)) (y : Held R 4 (p+4)) : HasFour H R .black :=
  ascending (n:=p+1) (by have := s.hi;omega) (s.wall _ (by omega) (by have := s.even;omega)) c x y

end Phase5.Slope.Shield

namespace Phase5.Slope.Shield
open Connect4 (Player)
open Connect4.NarrowBoards C4W5
set_option maxHeartbeats 3000000
variable {H p m n b a d u v e : Nat} {R : B5} {i j : Fin 5}
open Grid (after)
open Relay
variable [pinAt : Post]

variable {q : Fin 5}

/-- At a forcing exit only the indicated guard is still needed. -/
inductive Fence (p : Nat) (R : B5) : Nat → Fin 5 → Nat → Prop
  | plain {q : Fin 5} {n : Nat} : Fence p R 0 q n
  | short {n : Nat} (t : n≤p+2) : Fence p R 1 2 n
  | twins {n : Nat} (x : Held R 3 (p+2)) (t : n≤p+4) : Fence p R 4 2 n
  | strong {q : Fin 5} {n : Nat} (x : Held R 3 (p+2)) (y : Held R 3 (p+4))
      (z : Held R 3 (p+6)) : Fence p R 2 q n
  | narrow {n : Nat} (x : Held R 3 (p+2)) (y : Held R 3 (p+4)) (t : n≤p+6) : Fence p R 2 2 n
  | flank (x : Held R 3 (p+2)) (y : Held R 3 (p+4)) : Fence p R 2 3 (p+6)
  | upper (x : Held R 3 (p+2)) (y : Held R 3 (p+4)) (z : Held R 3 (p+5))
      (c : (R 2).length%2=0) (t : (R 3).length%2=0)
      (a : Aim R 2 (p+7)) (b : Aim R 3 (p+7)) : Fence p R 3 4 (p+6)

lemma Fence.gate (ev : p%2=0) (f : Fence p R m q n)
    (odd : (R q).length%2=1) (room : (R q).length<n+1) (i : Fin 5) :
    Screen p m (play R i .white) := by
  have wait : ∀ t, n≤t → t%2=0 → Aim (play R i .white) q t := by
    intro t z o h;rw [play_len] at h;split at h <;> omega
  cases f with
  | plain => exact blank
  | short t => exact ⟨fun _ => .inr (wait _ t (by omega)),by omega,by omega,by omega⟩
  | twins x t => exact ⟨fun _ => .inl (fixed x),by omega,by omega,fun _ => wait _ (by omega) (by omega)⟩
  | strong x y z => exact ⟨fun _ => .inl (fixed x),fun _ => ⟨fixed y,.inl (fixed z)⟩,by omega,by omega⟩
  | narrow x y t =>
    refine ⟨fun _ => .inl (fixed x),fun _ => ⟨fixed y,.inr ?_⟩,by omega,by omega⟩
    intro h;rw [play_len] at h;split at h <;> omega
  | flank x y =>
    exact ⟨fun _ => .inl (fixed x),fun _ => ⟨fixed y,.inl (wait _ le_rfl (by omega))⟩,by omega,by omega⟩
  | upper x y z c t a b =>
    exact ⟨fun _ => .inl (fixed x),fun _ => ⟨fixed y,.inr (wAim a (by omega))⟩,
      fun _ => ⟨fixed z,wAim b (by omega)⟩,by omega⟩

def partner (q i : Fin 5) : Fin 5 :=
  if q=2 then (if i=3 then 4 else if i=4 then 3 else i) else i

lemma Fence.next (ev : p%2=0) (f : Fence p R m q n)
    (act : Reserve.Rule H (partner q) R i j) : Fence p (after R i j) m q n := by
  cases f with
  | plain => exact .plain
  | short t => exact .short t
  | twins x t => exact .twins (keep x ..) t
  | strong x y z => exact .strong (keep x ..) (keep y ..) (keep z ..)
  | narrow x y t => exact .narrow (keep x ..) (keep y ..) t
  | flank x y => exact .flank (keep x ..) (keep y ..)
  | upper x y z c t a b =>
    have eq : i=j := by
      rcases act with e|⟨_,rfl,_⟩
      · exact e
      · simp
    subst j
    refine .upper (keep x ..) (keep y ..) (keep z ..) ?_ ?_
      (aim a i i (by omega)) (aim b i i (by omega))
    all_goals rw [size];split <;> omega

end Phase5.Slope.Shield

namespace Phase5.Slope.Shield
open Connect4 (Player)
open Connect4.NarrowBoards C4W5
set_option maxHeartbeats 3000000
variable {H p m n b a d u v e : Nat} {R : B5} {i j : Fin 5}
open Grid (after)
open Relay
variable [pinAt : Post]

variable {q : Fin 5}

def Saves (R T : B5) := ∀ {c y}, Held R c y → Held T c y

def Sole (q : Fin 5) (R : B5) :=
  (q=2 ∧ (R 3).length%2=(R 4).length%2) ∨
  (q=3 ∧ (R 2).length%2=0 ∧ (R 4).length%2=0) ∨
  (q=4 ∧ (R 2).length%2=0 ∧ (R 3).length%2=0)

lemma book (s : Frame H p m R) (ev : n%2=0)
    (o : (R q).length%2=1) (b : Sole q R) : Reserve.Layout H q (n+1) (partner q) R := by
  have a := s.first
  have w := s.second
  have e := s.hh
  refine ⟨by omega,?_,?_⟩
  · intro c k h
    rcases b with ⟨rfl,b⟩|⟨rfl,b,d⟩|⟨rfl,b,d⟩ <;>
      rcases fin5_cases c with rfl|rfl|rfl|rfl|rfl <;> simp [partner] at k h ⊢ <;> omega
  intro c
  rcases b with ⟨rfl,b⟩|⟨rfl,b,d⟩|⟨rfl,b,d⟩ <;>
    rcases fin5_cases c with rfl|rfl|rfl|rfl|rfl <;> simp [partner] <;> omega

theorem chase (s : Frame H p m R) (z : Fence p R m q n)
    (lim : n<H) (ev : n%2=0) (o : (R q).length%2=1) (b : Sole q R) (x : Aim R q n)
    (hit : ∀ T, Frame H p m T → Saves R T → Held T q n → HasFour H T .black) : Victory H R := by
  have inv : ∀ c, partner q (partner q c)=c := by
    have z : ∀ k c, partner k (partner k c)=c := by decide
    exact z q
  have fix : partner q q=q := (by decide : ∀ k, partner k k=k) q
  refine Reserve.force q (n+1) (partner q) inv fix (by omega)
    (fun T => Frame H p m T ∧ Fence p T m q n ∧ Saves R T ∧ Aim T q n ∧
      Reserve.Layout H q (n+1) (partner q) T)
    (fun _ k => k.1.now) (fun T k l => hit T k.1 k.2.2.1 (k.2.2.2.1 l))
    ?_ s.valid s.turn (book s ev o b) ⟨s,z,fun {_ _} h => h,x,book s ev o b⟩
  rintro T ⟨a,t,k,u,r⟩ nb room i j g l act
  have odd : (T q).length%2=1 := by have := r.target;omega
  have nw := a.white nb g (t.gate a.even odd room i)
  refine ⟨a.go g l nw (.inl rfl) ?_,t.next a.even act,fun {_ _} h => keep (k h) ..,
    aim u i j (by omega),r.next inv fix act⟩
  rcases act with e|⟨cap,rfl,ne⟩
  · exact .inl e
  right
  refine ⟨?_,?_,.inl cap⟩
  all_goals by_cases v : q=2 <;> rcases fin5_cases i with rfl|rfl|rfl|rfl|rfl <;> simp [partner,v] at ne ⊢

end Phase5.Slope.Shield
