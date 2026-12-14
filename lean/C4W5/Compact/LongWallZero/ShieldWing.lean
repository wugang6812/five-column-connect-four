import C4W5.Compact.LongWallZero.ShieldRace
/- Analytic generalization of the CrestPair, CrestMiddle, and CrestFork shield lemmas. -/
namespace Phase5.Slope.Shield
open Connect4 (Player)
open Connect4.NarrowBoards C4W5
set_option maxHeartbeats 3000000
variable {H p m n b a d u v e : Nat} {R : B5} {i j : Fin 5}
open Grid (after)
open Relay
variable [pinAt : Post]


lemma west (s : Frame H p 1 R)
    (c : (R 2).length%2=1) (x : (R 3).length=p+4)
    (y : (R 4).length=p+2 ∨ (R 4).length=p+4)
    (lo : Held R 3 (p+2)) (pin : Held R 3 (p+3))
    (a : Aim R 2 (p+2)) (b : Aim R 2 (p+4))
    (g : Legal H R 3) (nw : ¬HasFour H (play R 3 .white) .white) :
    Legal H (play R 3 .white) 4 ∧ Victory H (after R 3 4) := by
  have t := s.hi
  have e := s.even
  have l : Legal H (play R 3 .white) 4 := by simp [Legal,play_len];omega
  have z := s.go g l nw (n:=4) (by unfold Extend;omega)
    (.inr ⟨by decide,by decide,.inr (.inr (.inr (.inr (.inr ⟨rfl,rfl,by omega⟩))))⟩)
  have o : (after R 3 4 2).length%2=1 := by simp [size,c]
  have d : Sole 2 (after R 3 4) := by left;simp [size];omega
  refine ⟨l,?_⟩
  rcases y with y|y
  · have r : Held (after R 3 4) 4 (p+2) := place (by decide) y
    exact chase (q:=2) (n:=p+4) z (.twins (keep lo ..) le_rfl)
      (by omega) (by omega) o d (aim b 3 4 (by omega))
      (fun _ v k w => v.lower w (k (keep pin 3 4)) (k r))
  · have r : Held (after R 3 4) 4 (p+4) := place (by decide) y
    exact chase (q:=2) (n:=p+2) z (.twins (keep lo ..) (by omega))
      (by omega) (by omega) o d (aim a 3 4 (by omega))
      (fun _ v k w => v.rise w (k (keep pin 3 4)) (k r))

theorem pair {R : B5} (s : Frame H p 1 R)
    (c : (R 2).length%2=1) (x : (R 3).length=p+4)
    (y : (R 4).length=p+2 ∨ (R 4).length=p+4)
    (lo : Held R 3 (p+2)) (pin : Held R 3 (p+3))
    (a : Aim R 2 (p+2)) (b : Aim R 2 (p+4))
    (u : (R 2).length≤p+5) (r : Aim R 4 (p+3)) : Victory H R := by
  by_cases nb : HasFour H R .black
  · exact victory_end s.now nb
  have h := s.hh
  have e := s.even
  have t := s.hi
  have w := s.first
  have v := s.second
  refine victory_reply s.valid s.turn ⟨4,by unfold Legal;omega⟩ ?_
  intro i g
  have len : (R i).length<H := g
  have gate : Screen p 1 (play R i .white) :=
    ⟨fun _ => .inl (fixed lo),by omega,by omega,by omega⟩
  have nw := s.white nb g gate
  by_cases side : i=3
  · subst i;exact ⟨4,west s c x y lo pin a b g nw⟩
  by_cases cross : i=4 ∧ (R 4).length=p+4
  · obtain ⟨rfl,k⟩ := cross
    have l : Legal H (play R 4 .white) 3 := by simp [Legal,play_len];omega
    have z := s.go g l nw (n:=2) (by unfold Extend;omega)
      (.inr ⟨by decide,by decide,.inr (.inr (.inr (.inl ⟨.inl rfl,rfl,by omega⟩)))⟩)
    refine ⟨3,l,last (R:=after R 4 3) z ?_ ?_ ?_ (keep lo ..) (place (by decide) x)
      (keep (r (by omega)) ..) ?_ ?_ ?_ (aim b 4 3 (by omega)) ?_ ?_⟩
    all_goals simp [size,Aim];omega
  by_cases hit : i=2 ∧ (R 2).length=p+5
  · obtain ⟨rfl,k⟩ := hit
    have l : Legal H (play R 2 .white) 4 := by simp [Legal,play_len];omega
    have z := s.go g l nw (n:=3) (by unfold Extend;omega)
      (.inr ⟨by decide,by decide,.inr (.inr (.inr (.inr (.inl ⟨rfl,rfl,by omega⟩))))⟩)
    refine ⟨4,l,victory_end z.now ?_⟩
    rcases y with y|y
    · exact z.lower (keep (b (by omega)) ..) (keep pin ..) (place (by decide) y)
    · exact z.rise (keep (a (by omega)) ..) (keep pin ..) (place (by decide) y)
  have l : Legal H (play R i .white) i := by
    rw [Legal,play_len_self];rcases fin5_cases i with rfl|rfl|rfl|rfl|rfl <;> omega
  refine ⟨i,l,pair (R:=after R i i) (s.same g l nw) ?_ ?_ ?_
    (keep lo ..) (keep pin ..) (aim a i i (by omega)) (aim b i i (by omega)) ?_
    (aim r i i (by omega))⟩
  all_goals simp only [size];split_ifs <;> omega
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


def Beam (p : Nat) (R : B5) :=
  Held R 3 (p+6) ∨ (Held R 3 (p+5) ∧ (R 2).length≤p+5 ∧ Aim R 3 (p+7))

lemma change_side (s : Frame H p 1 R)
    (c : (R 2).length%2=1) (x : (R 3).length%2=0)
    (lo : Held R 3 (p+2)) (pin : Held R 3 (p+4)) (post : Held R 4 (p+3))
    (a : Aim R 2 (p+6)) (beam : Beam p R)
    (g : Legal H R 4) (nw : ¬HasFour H (play R 4 .white) .white)
    (edge : (R 4).length=p+4) :
    Legal H (play R 4 .white) 2 ∧ Victory H (after R 4 2) := by
  have t := s.hi
  have h := s.hh
  have e := s.even
  have v := s.valid 2
  have l : Legal H (play R 4 .white) 2 := by simp [Legal,play_len];omega
  have z := s.go g l nw (n:=2) (by unfold Extend;omega)
    (.inr ⟨by decide,by decide,.inr (.inr (.inr (.inl ⟨.inl rfl,rfl,by omega⟩)))⟩)
  have y : Aim (after R 4 2) 4 (p+6) := by simp [Aim,size];omega
  refine ⟨l,?_⟩
  by_cases high : p+6<(R 2).length
  · have up : Held R 3 (p+6) := beam.resolve_right (by rintro ⟨_,k,_⟩;omega)
    refine fifth z ?_ ?_ ?_ (keep lo ..) (keep pin ..) (keep up ..) (keep (a high) ..) y
    all_goals simp [size];omega
  have r : Held R 3 (p+5) ∨ Held R 3 (p+6) := beam.elim Or.inr (fun k => Or.inl k.1)
  refine race z ?_ ?_ (keep lo ..) (keep pin ..) (keep post ..) (.inl ⟨?_,?_,y,?_⟩)
  · simp [size];omega
  · apply aimB;simp [Aim,play_len];omega
  · simp [size,x]
  · simp [size];omega
  exact r.imp (fun k => keep k ..) (fun k => keep k ..)

theorem run {R : B5} (s : Frame H p 1 R)
    (c : (R 2).length%2=1) (x : (R 3).length%2=0) (y : (R 4).length%2=0)
    (lo : Held R 3 (p+2)) (pin : Held R 3 (p+4))
    (a : Aim R 2 (p+6)) (base : Aim R 2 (p+4)) (beam : Beam p R)
    (bound : (R 4).length≤p+4) (post : Aim R 4 (p+3)) : Victory H R := by
  by_cases nb : HasFour H R .black
  · exact victory_end s.now nb
  have h := s.hh
  have e := s.even
  have t := s.hi
  have w := s.first
  have u := s.second
  refine victory_reply s.valid s.turn ⟨4,by unfold Legal;omega⟩ ?_
  intro i g
  have len : (R i).length<H := g
  have gate : Screen p 1 (play R i .white) :=
    ⟨fun _ => .inl (fixed lo),by omega,by omega,by omega⟩
  have nw := s.white nb g gate
  by_cases cap : (R i).length+1=H
  · have eq : i=2 := by rcases fin5_cases i with rfl|rfl|rfl|rfl|rfl <;> omega
    subst i
    have l : Legal H (play R 2 .white) 4 := by simp [Legal,play_len];omega
    have up : Held R 3 (p+6) := beam.resolve_right (by rintro ⟨_,k,_⟩;omega)
    have z := s.go g l nw (n:=2) (by unfold Extend;omega) (.inr ⟨by decide,by decide,.inl cap⟩)
    refine ⟨4,l,fifth (R:=after R 2 4) z ?_ ?_ ?_ (keep lo ..) (keep pin ..)
      (keep up ..) (keep (a (by omega)) ..) ?_⟩
    all_goals simp [size,Aim];omega
  by_cases edge : i=4 ∧ (R 4).length=p+4
  · obtain ⟨rfl,eq⟩ := edge
    exact ⟨2,change_side s c x lo pin (post (by omega)) a beam g nw eq⟩
  by_cases next : i=2 ∧ (R 2).length=p+5 ∧ ¬Held R 3 (p+6)
  · obtain ⟨rfl,k,low⟩ := next
    obtain ⟨x0,_,x2⟩ := beam.resolve_left low
    have l : Legal H (play R 2 .white) 4 := by simp [Legal,play_len];omega
    have z := s.go g l nw (n:=3) (by unfold Extend;omega)
      (.inr ⟨by decide,by decide,.inr (.inr (.inr (.inr (.inl ⟨rfl,rfl,by omega⟩))))⟩)
    refine ⟨4,l,upper (R:=after R 2 4) z ?_ ?_ ?_ (keep lo ..) (keep pin ..)
      (keep x0 ..) (keep (base (by omega)) ..) ?_ (aim x2 2 4 (by omega))⟩
    all_goals simp [size,Aim];omega
  have l : Legal H (play R i .white) i := by rw [Legal,play_len_self];omega
  refine ⟨i,l,run (R:=after R i i) (s.same g l nw) ?_ ?_ ?_ (keep lo ..) (keep pin ..)
    (aim a i i (by omega)) (aim base i i (by omega)) ?_ ?_ (aim post i i (by omega))⟩
  · rw [size];split <;> omega
  · rw [size];split <;> omega
  · rw [size];split <;> omega
  · by_cases b : Held R 3 (p+6)
    · exact .inl (keep b ..)
    obtain ⟨z,k,r⟩ := beam.resolve_left b
    have skip : ¬(i=2 ∧ (R 2).length=p+5) := fun f => next ⟨f.1,f.2,b⟩
    refine .inr ⟨keep z ..,?_,aim r i i (by omega)⟩
    rw [size];split <;> omega
  rw [size];split <;> omega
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


/-- A band of odd rows whose existing stones are black. -/
def Band (R : B5) (i : Fin 5) := ∀ y, 2≤y → y%2=0 → Aim R i y

lemma Band.next {c : Fin 5} (s : Band R c) (o : (R c).length%2=1) (i : Fin 5) :
    Band (after R i i) c := fun y h e => aim (s y h e) i i (by omega)

def Wing (p : Nat) (R : B5) := ∀ y, 2≤y → ((4≤p → 4≤y) ∧ ((R 3).length≤y+1 ∨ p+2≤y)) → y%2=0 → Aim R 4 y

lemma Wing.next (s : Wing p R) (o : (R 4).length%2=1) (i : Fin 5) :
    Wing p (after R i i) := by
  intro y h k e
  have g : (R 3).length≤(after R i i 3).length := grown ..
  exact aim (s y h ⟨k.1,by omega⟩ e) i i (by omega)

lemma low_exit (s : Frame H p 1 R)
    (c : (R 2).length%2=1) (x : (R 3).length%2=0) (y : (R 4).length%2=0)
    (center : Band R 2) (n : Nat) (_min : 2≤n) (ev : n%2=0) (max : n≤p)
    (four : Held R 3 (n+1)) (five : Held R 4 n) : Victory H R := by
  have hi := s.hi
  exact chase (q:=2) (n:=n+2) s (.short (by omega)) (by omega) (by omega) c
    (.inl ⟨rfl,by omega⟩) (center _ (by omega) (by omega))
    (fun _ a k b => descending (n:=n) (by omega) (a.wall _ (by omega) (by omega))
      b (k four) (k five))

lemma fork (s : Frame H p 0 R)
    (c : (R 2).length%2=1) (x : (R 3).length%2=1)
    (base : 3≤(R 3).length) (deep : 4≤p → 5≤(R 3).length) (limit : (R 2).length≤p+5)
    (a : Band R 2) (b : Band R 3) (r : Wing p R)
    (g : Legal H R 4) (nw : ¬HasFour H (play R 4 .white) .white)
    (edge : (R 4).length=p+1) :
    Legal H (play R 4 .white) 3 ∧ Victory H (after R 4 3) := by
  have t := s.hi
  have e := s.even
  have h := s.hh
  have v := s.valid 3
  have l : Legal H (play R 4 .white) 3 := by simp [Legal,play_len];omega
  have z := s.go g l nw (n:=1) (by unfold Extend;omega)
    (.inr ⟨by decide,by decide,.inr (.inr (.inl ⟨by decide,rfl,by omega⟩))⟩)
  have aimC : Band (after R 4 3) 2 := fun y h o => aim (a y h o) 4 3 (by omega)
  have cen : (after R 4 3 2).length%2=1 := by simp [size,c]
  have ev : (after R 4 3 3).length%2=0 := by simp [size];omega
  have y : (after R 4 3 4).length=p+2 := by simp [size,edge]
  have post : Aim (after R 4 3) 4 (p+3) := by unfold Aim;omega
  refine ⟨l,?_⟩
  by_cases small : (R 3).length≤p+1
  · let n := (R 3).length-1
    have hn : (R 3).length=n+1 := by unfold n;omega
    exact low_exit z cen ev (by omega) aimC n (by omega) (by omega) (by omega)
      (place (by decide) hn) (keep (r _ (by omega) (by omega) (by omega) (by omega)) ..)
  have lo := keep (b (p+2) (by omega) (by omega) (by omega)) 4 3
  by_cases eq : (R 3).length=p+3
  · refine pair z cen ?_ (.inl y) lo (place (by decide) eq)
      (aimC _ (by omega) (by omega)) (aimC _ (by omega) (by omega)) ?_ post
    all_goals simp [size];omega
  refine run z cen ev (by omega) lo (keep (b _ (by omega) (by omega) (by omega)) ..)
    (aimC _ (by omega) (by omega)) (aimC _ (by omega) (by omega)) ?_ (by omega) post
  by_cases reach : p+6<(R 3).length
  · exact .inl (keep (b _ (by omega) (by omega) reach) ..)
  refine .inr ⟨place (by decide) (by omega),?_,?_⟩
  all_goals simp [size,Aim];omega

end Phase5.Slope.Shield
