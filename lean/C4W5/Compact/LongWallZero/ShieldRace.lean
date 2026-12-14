import C4W5.Compact.LongWallZero.ShieldLine
/- Analytic generalization of the CrestHigh, CrestRace, CrestEnd, and CrestLast shield lemmas. -/
namespace Phase5.Slope.Shield
open Connect4 (Player)
open Connect4.NarrowBoards C4W5
set_option maxHeartbeats 3000000
variable {H p m n b a d u v e : Nat} {R : B5} {i j : Fin 5}
open Grid (after)
open Relay
variable [pinAt : Post]


/-- The center filled first. File four aims below the horizontal.
    A cap on five changes the target up by one row. -/
theorem lift {R : B5} (s : Frame H p 0 R) (c : (R 2).length%2=0) (x : (R 3).length%2=0)
    (y : (R 4).length%2=1) (lo : Held R 2 (p+4)) (hi : Held R 2 (p+6))
    (a : Aim R 3 (p+5)) (b : Aim R 4 (p+6)) : Victory H R := by
  by_cases nb : HasFour H R .black
  · exact victory_end s.now nb
  have e := s.even
  have t := s.hi
  have h := s.hh
  have f := s.first
  have w := s.second
  by_cases reach : p+6≤(R 3).length
  · exact chase (q:=4) (n:=p+6) s .plain (by omega) (by omega) y (.inr (.inr ⟨rfl,c,x⟩)) b
      (fun _ z k u => z.up (k lo) (k (a reach)) u)
  refine victory_reply s.valid s.turn ⟨3,by unfold Legal;omega⟩ ?_
  intro i g
  have nw := s.white nb g blank
  have len : (R i).length<H := g
  by_cases cap : (R i).length+1=H
  · have eq : i=4 := by rcases fin5_cases i with rfl|rfl|rfl|rfl|rfl <;> omega
    subst i
    have l : Legal H (play R 4 .white) 3 := by simp [Legal,play_len];omega
    have z := s.go g l nw (.inl rfl) (.inr ⟨by decide,by decide,.inl cap⟩)
    refine ⟨3,l,chase (R:=after R 4 3) (q:=3) (n:=p+6) z .plain (by omega) (by omega) ?_
      (.inr (.inl ⟨rfl,?_,?_⟩)) ?_
      (fun _ v k r => v.row (k (keep hi 4 3)) r (k (keep (b (by omega)) 4 3)))⟩
    all_goals simp [size,Aim];omega
  have l : Legal H (play R i .white) i := by rw [Legal,play_len_self];omega
  exact ⟨i,l,lift (R:=after R i i) (s.same g l nw) (by rw [size];split <;> omega)
    (by rw [size];split <;> omega) (by rw [size];split <;> omega)
    (keep lo ..) (keep hi ..) (aim a i i (by omega)) (aim b i i (by omega))⟩
termination_by remaining H R
decreasing_by exact less s.valid g l

theorem high {R : B5} (s : Frame H p 0 R) (c : (R 2).length%2=1) (x : (R 3).length%2=1)
    (y : (R 4).length%2=1) (lo : Held R 2 (p+4)) (hi : Held R 2 (p+6))
    (a : Aim R 3 (p+6)) (b : Aim R 4 (p+6)) : Victory H R := by
  by_cases nb : HasFour H R .black
  · exact victory_end s.now nb
  have e := s.even
  have t := s.hi
  have h := s.hh
  have f := s.first
  have w := s.second
  have vc := s.valid 2
  have vx := s.valid 3
  refine victory_reply s.valid s.turn ⟨2,by unfold Legal;omega⟩ ?_
  intro i g
  have nw := s.white nb g blank
  have len : (R i).length<H := g
  by_cases cap : (R i).length+1=H
  · have eq : i=2 ∨ i=3 ∨ i=4 := by rcases fin5_cases i with rfl|rfl|rfl|rfl|rfl <;> omega
    rcases eq with rfl|rfl|rfl
    · have l : Legal H (play R 2 .white) 3 := by simp [Legal,play_len];omega
      have z := s.go g l nw (.inl rfl) (.inr ⟨by decide,by decide,.inl cap⟩)
      by_cases full : p+6<(R 3).length
      · refine ⟨3,l,chase (R:=after R 2 3) (q:=4) (n:=p+6) z .plain (by omega) (by omega) ?_
          (.inr (.inr ⟨rfl,?_,?_⟩)) (aim b 2 3 (by omega))
          (fun _ v k r => v.row (k (keep hi 2 3)) (k (keep (a full) 2 3)) r)⟩
        all_goals simp [size];omega
      refine ⟨3,l,lift (R:=after R 2 3) z ?_ ?_ ?_ (keep lo ..) (keep hi ..) ?_ (aim b 2 3 (by omega))⟩
      · simp [size];omega
      · simp [size];omega
      · simp [size,y]
      · apply aimB;unfold Aim;rw [play_len];split <;> omega
    · have l : Legal H (play R 3 .white) 2 := by simp [Legal,play_len];omega
      have z := s.go g l nw (.inl rfl) (.inr ⟨by decide,by decide,.inl cap⟩)
      refine ⟨2,l,chase (R:=after R 3 2) (q:=4) (n:=p+6) z .plain (by omega) (by omega) ?_
        (.inr (.inr ⟨rfl,?_,?_⟩)) (aim b 3 2 (by omega))
        (fun _ v k r => v.row (k (keep hi 3 2)) (k (keep (a (by omega)) 3 2)) r)⟩
      all_goals simp [size];omega
    · have l : Legal H (play R 4 .white) 2 := by simp [Legal,play_len];omega
      have z := s.go g l nw (.inl rfl) (.inr ⟨by decide,by decide,.inl cap⟩)
      refine ⟨2,l,chase (R:=after R 4 2) (q:=3) (n:=p+6) z .plain (by omega) (by omega) ?_
        (.inr (.inl ⟨rfl,?_,?_⟩)) (aim a 4 2 (by omega))
        (fun _ v k r => v.row (k (keep hi 4 2)) r (k (keep (b (by omega)) 4 2)))⟩
      all_goals simp [size];omega
  have l : Legal H (play R i .white) i := by rw [Legal,play_len_self];omega
  exact ⟨i,l,high (R:=after R i i) (s.same g l nw) (by rw [size];split <;> omega)
    (by rw [size];split <;> omega) (by rw [size];split <;> omega)
    (keep lo ..) (keep hi ..) (aim a i i (by omega)) (aim b i i (by omega))⟩
termination_by remaining H R
decreasing_by exact less s.valid g l

end Phase5.Slope.Shield

namespace Phase5.Slope.Shield
open Connect4 (Player)
open Connect4.NarrowBoards C4W5
set_option maxHeartbeats 3000000
variable {H p m n b a d u v e : Nat} {R : B5} {i j : Fin 5}
open Grid (after)
open Relay
variable [pinAt : Post]


/-- A diagonal through the center on row 2b is already supported
    by two stones. A cap on either odd file gives a horizontal
    or rising win on the center instead. -/
def Span (p : Nat) (R : B5) :=
  ((R 3).length%2=0 ∧ (R 4).length%2=1 ∧ Aim R 4 (p+6) ∧
    (Held R 3 (p+5) ∨ Held R 3 (p+6))) ∨
  ((R 3).length%2=1 ∧ (R 4).length%2=0 ∧ Aim R 3 (p+6) ∧ Held R 4 (p+6))

lemma Span.step (p0 : p%2=0) (z : Span p R) (i : Fin 5) : Span p (after R i i) := by
  rcases z with ⟨x,y,a,b|b⟩|⟨x,y,a,b⟩
  · refine .inl ⟨?_,?_,aim a i i (by omega),.inl (keep b ..)⟩
    all_goals rw [size];split <;> omega
  · refine .inl ⟨?_,?_,aim a i i (by omega),.inr (keep b ..)⟩
    all_goals rw [size];split <;> omega
  · refine .inr ⟨?_,?_,aim a i i (by omega),keep b ..⟩
    all_goals rw [size];split <;> omega

theorem race {R : B5} (s : Frame H p 2 R) (c : (R 2).length%2=0) (a : Aim R 2 (p+5))
    (low : Held R 3 (p+2)) (pin : Held R 3 (p+4)) (post : Held R 4 (p+3))
    (span : Span p R) : Victory H R := by
  by_cases nb : HasFour H R .black
  · exact victory_end s.now nb
  have h := s.hh
  have e := s.even
  have t := s.hi
  have f := s.first
  have u := s.second
  have small : (R 2).length≤p+4 := by
    by_contra bad;exact nb (s.down (a (by omega)) pin post)
  refine victory_reply s.valid s.turn ⟨2,by unfold Legal;omega⟩ ?_
  intro i g
  have len : (R i).length<H := g
  have gate : Screen p 2 (play R i .white) := by
    refine ⟨fun _ => .inl (fixed low),fun _ => ⟨fixed pin,.inr ?_⟩,by omega,by omega⟩
    intro q;rw [play_len] at q;split at q <;> omega
  have nw := s.white nb g gate
  by_cases cap : (R i).length+1=H
  · have fix : (i=3 ∨ i=4) ∧ (R 3).length%2≠(R 4).length%2 := by
      rcases span with ⟨x,y,_⟩|⟨x,y,_⟩ <;>
        rcases fin5_cases i with rfl|rfl|rfl|rfl|rfl <;> omega
    have l : Legal H (play R i .white) 2 := by rw [Legal,play_len,ite_eq_right (by omega)];omega
    have z := s.go g l nw (.inl rfl) (.inr ⟨by omega,by decide,.inl cap⟩)
    have o : (after R i 2 2).length%2=1 := by rw [size];split_ifs <;> omega
    have d : Sole 2 (after R i 2) := by
      left;refine ⟨rfl,?_⟩;rw [size,size];split_ifs <;> omega
    have y : Held R 4 (p+6) := by
      rcases span with ⟨x,y,v,_⟩|⟨_,_,_,v⟩
      · have eq : i=4 := by by_contra bad;have : i=3 := (by omega);subst i;omega
        subst i;exact v (by omega)
      · exact v
    have x : Held R 3 (p+5) ∨ Held R 3 (p+6) := by
      rcases span with ⟨_,_,_,v⟩|⟨x,y,v,_⟩
      · exact v
      · have eq : i=3 := by by_contra bad;have : i=4 := (by omega);subst i;omega
        subst i;exact .inr (v (by omega))
    have q : ∀ n, p+4≤n → Aim (after R i 2) 2 n := by
      intro n k;apply aimB;unfold Aim;rw [play_len,ite_eq_right (by omega)];omega
    rcases x with b|b
    · exact ⟨2,l,chase (R:=after R i 2) (q:=2) (n:=p+4) z (.narrow (keep low ..) (keep pin ..) (by omega))
        (by omega) (by omega) o d (q _ le_rfl)
        (fun _ v k r => v.up r (k (keep b i 2)) (k (keep y i 2)))⟩
    · exact ⟨2,l,chase (R:=after R i 2) (q:=2) (n:=p+6) z (.narrow (keep low ..) (keep pin ..) (by omega))
        (by omega) (by omega) o d (q _ (by omega))
        (fun _ v k r => v.row r (k (keep b i 2)) (k (keep y i 2)))⟩
  have l : Legal H (play R i .white) i := by rw [Legal,play_len_self];omega
  exact ⟨i,l,race (R:=after R i i) (s.same g l nw) (by rw [size];split <;> omega)
    (aim a i i (by omega)) (keep low ..) (keep pin ..) (keep post ..) (span.step e i)⟩
termination_by remaining H R
decreasing_by exact less s.valid g l

end Phase5.Slope.Shield

namespace Phase5.Slope.Shield
open Connect4 (Player)
open Connect4.NarrowBoards C4W5
set_option maxHeartbeats 3000000
variable {H p m n b a d u v e : Nat} {R : B5} {i j : Fin 5}
open Grid (after)
open Relay
variable [pinAt : Post]


lemma upper (s : Frame H p 3 R)
    (c : (R 2).length=p+6) (x : (R 3).length%2=0) (y : (R 4).length%2=1)
    (lo : Held R 3 (p+2)) (pin : Held R 3 (p+4)) (x0 : Held R 3 (p+5))
    (a : Held R 2 (p+4)) (b : Aim R 4 (p+6)) (r : Aim R 3 (p+7)) : Victory H R := by
  have t := s.hi
  have e := s.even
  exact chase (q:=4) (n:=p+6) s (.upper lo pin x0 (by omega) x (by unfold Aim;omega) r)
    (by omega) (by omega) y (.inr (.inr ⟨rfl,by omega,x⟩)) b
    (fun _ z k v => z.up (k a) (k x0) v)

lemma fifth (s : Frame H p 2 R)
    (c : (R 2).length%2=0) (x : (R 3).length%2=0) (y : (R 4).length%2=1)
    (lo : Held R 3 (p+2)) (pin : Held R 3 (p+4)) (x1 : Held R 3 (p+6))
    (a : Held R 2 (p+6)) (b : Aim R 4 (p+6)) : Victory H R := by
  have t := s.hi
  have e := s.even
  exact chase (q:=4) (n:=p+6) s (.strong lo pin x1)
    (by omega) (by omega) y (.inr (.inr ⟨rfl,c,x⟩)) b
    (fun _ z k v => z.row (k a) (k x1) v)

lemma fourth (s : Frame H p 2 R)
    (c : (R 2).length%2=0) (x : (R 3).length%2=1) (y : (R 4).length%2=0)
    (lo : Held R 3 (p+2)) (pin : Held R 3 (p+4)) (x1 : Aim R 3 (p+6))
    (a : Held R 2 (p+6)) (b : Held R 4 (p+6)) : Victory H R := by
  have t := s.hi
  have e := s.even
  exact chase (q:=3) (n:=p+6) s (.flank lo pin)
    (by omega) (by omega) x (.inr (.inl ⟨rfl,c,y⟩)) x1
    (fun _ z k v => z.row (k a) v (k b))

lemma shut (s : Frame H p 2 R)
    (c : (R 2).length%2=1) (x : (R 3).length%2=1) (y : (R 4).length%2=1)
    (lo : Held R 3 (p+2)) (pin : Held R 3 (p+4)) (post : Held R 4 (p+3))
    (a : Aim R 2 (p+6)) (f : Aim R 3 (p+6)) (b : Aim R 4 (p+6))
    (g : Legal H R i) (nw : ¬HasFour H (play R i .white) .white)
    (cap : (R i).length+1=H) (sel : i=3 ∨ i=4) :
    Legal H (play R i .white) 2 ∧ Victory H (after R i 2) := by
  have t := s.hi
  have e := s.even
  have v := s.valid 2
  have h := s.hh
  have l : Legal H (play R i .white) 2 := by rw [Legal,play_len,ite_eq_right (by omega)];omega
  have z := s.go g l nw (.inl rfl) (.inr ⟨by omega,by decide,.inl cap⟩)
  refine ⟨l,?_⟩
  by_cases high : p+6<(R 2).length
  · rcases sel with rfl|rfl
    · refine fifth z ?_ ?_ ?_ (keep lo ..) (keep pin ..) (keep (f (by omega)) ..)
        (keep (a high) ..) (aim b 3 2 (by omega))
      all_goals simp [size];omega
    · refine fourth z ?_ ?_ ?_ (keep lo ..) (keep pin ..) (aim f 4 2 (by omega))
        (keep (a high) ..) (keep (b (by omega)) ..)
      all_goals simp [size];omega
  refine race z ?_ ?_ (keep lo ..) (keep pin ..) (keep post ..) ?_
  · rw [size];split_ifs <;> omega
  · apply aimB;unfold Aim;rw [play_len,ite_eq_right (by omega)];omega
  rcases sel with rfl|rfl
  · refine .inl ⟨?_,?_,aim b 3 2 (by omega),.inr (keep (f (by omega)) ..)⟩
    all_goals simp [size];omega
  · refine .inr ⟨?_,?_,aim f 4 2 (by omega),keep (b (by omega)) ..⟩
    all_goals simp [size];omega

end Phase5.Slope.Shield

namespace Phase5.Slope.Shield
open Connect4 (Player)
open Connect4.NarrowBoards C4W5
set_option maxHeartbeats 3000000
variable {H p m n b a d u v e : Nat} {R : B5} {i j : Fin 5}
open Grid (after)
open Relay
variable [pinAt : Post]


/-- On the last two approaches to the horizontal we must change
    on the center's row 2b if file four has not passed it. -/
theorem last {R : B5} (s : Frame H p 2 R)
    (c : (R 2).length%2=1) (x : (R 3).length%2=1) (y : (R 4).length%2=1)
    (lo : Held R 3 (p+2)) (pin : Held R 3 (p+4)) (post : Held R 4 (p+3))
    (a : Aim R 2 (p+6)) (f : Aim R 3 (p+6)) (b : Aim R 4 (p+6))
    (base : Aim R 2 (p+4)) (r : p+5≤(R 3).length)
    (order : p+5<(R 2).length → p+5<(R 3).length) : Victory H R := by
  by_cases nb : HasFour H R .black
  · exact victory_end s.now nb
  have h := s.hh
  have e := s.even
  have t := s.hi
  have w := s.first
  have u := s.second
  have v := s.valid 3
  refine victory_reply s.valid s.turn ⟨3,by unfold Legal;omega⟩ ?_
  intro i g
  have len : (R i).length<H := g
  have gate : Screen p 2 (play R i .white) :=
    ⟨fun _ => .inl (fixed lo),fun _ => ⟨fixed pin,.inl (wAim f (by omega))⟩,by omega,by omega⟩
  have nw := s.white nb g gate
  by_cases cap : (R i).length+1=H
  · by_cases center : i=2
    · subst i
      have l : Legal H (play R 2 .white) 3 := by simp [Legal,play_len];omega
      have z := s.go g l nw (.inl rfl) (.inr ⟨by decide,by decide,.inl cap⟩)
      refine ⟨3,l,fifth (R:=after R 2 3) z ?_ ?_ ?_ (keep lo ..) (keep pin ..)
        (keep (f (by omega)) ..) (keep (a (by omega)) ..) (aim b 2 3 (by omega))⟩
      all_goals simp [size];omega
    exact ⟨2,shut s c x y lo pin post a f b g nw cap
      (by rcases fin5_cases i with rfl|rfl|rfl|rfl|rfl <;> omega)⟩
  by_cases stop : i=2 ∧ (R 2).length=p+5 ∧ (R 3).length=p+5
  · obtain ⟨rfl,hc,hx⟩ := stop
    have l : Legal H (play R 2 .white) 3 := by simp [Legal,play_len];omega
    have z := s.go g l nw (n:=3) (.inr (.inr (.inr ⟨rfl,rfl⟩)))
      (.inr ⟨by decide,by decide,.inr (.inr (.inr (.inr (.inl ⟨rfl,rfl,by omega⟩))))⟩)
    refine ⟨3,l,upper (R:=after R 2 3) z ?_ ?_ ?_ (keep lo ..) (keep pin ..)
      (place (by decide) hx) (keep (base (by omega)) ..) (aim b 2 3 (by omega)) ?_⟩
    all_goals simp [size,Aim];omega
  have l : Legal H (play R i .white) i := by rw [Legal,play_len_self];omega
  refine ⟨i,l,last (R:=after R i i) (s.same g l nw) ?_ ?_ ?_
    (keep lo ..) (keep pin ..) (keep post ..)
    (aim a i i (by omega)) (aim f i i (by omega)) (aim b i i (by omega))
    (aim base i i (by omega)) (r.trans (grown ..)) ?_⟩
  all_goals simp only [size];split_ifs <;> omega
termination_by remaining H R
decreasing_by exact less s.valid g l

end Phase5.Slope.Shield
