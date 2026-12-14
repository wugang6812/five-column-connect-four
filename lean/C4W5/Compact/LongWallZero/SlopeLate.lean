import C4W5.Compact.LongWallZero.RelayFront
import C4W5.Compact.LongWallZero.SlopeClaim
namespace Phase5.Slope
open Connect4 (Player)
open Connect4.NarrowBoards C4W5
set_option maxHeartbeats 1800000
variable {a b d e u v m H : Nat} {R : B5} {i j : Fin 5}
open Grid (after)
open Relay

def Marks (R : B5) := ∀ y, y=3 ∨ y=5 → Aim R 3 y

lemma Marks.next (p : Marks R) (h4 : (R 3).length%2=0) (i j) :
    Marks (after R i j) := fun y h => aim (p y h) i j (by omega)

lemma pivot (hh : H%2=0) (hb : 5≤b) (hi : 2*b+2≤H) (s : Base H b m R)
    (mode : m=0 ∨ m=b) (nb : ¬HasFour H R .black) (ok : Guard m R 3)
    (g : Legal H R 3) (right : Held R 4 3) (h4 : (R 3).length=6)
    (marks : Marks R) (vac : (R 4).length<H) : Respond H R 3 := by
  by_cases left : 4≤(R 0).length
  · have l : Legal H (play R 3 .white) 4 := by simpa [Legal,play_len] using vac
    exact ⟨4,l,to_claim hh hb hi s mode nb ok g l left right h4⟩
  have even := s.first
  let y := (R 0).length
  have m : y≤2 ∧ y%2=0 := by unfold y;omega
  have l : Legal H (play R 3 .white) 0 := by simp [Legal,play_len];omega
  have a : Held (after R 3 0) 0 y := by simp [Held,after,play_eq,play_ne,stone_append,y]
  have z2 := keep (s.wall (y+1) (by omega) (by omega)) 3 0
  have z3 := keep (s.center (y+2) (by omega) (by omega)) 3 0
  have z4 := keep (marks (y+3) (by omega) (by omega)) 3 0
  refine ⟨0,l,safeFor_of_blackFour (fun h => s.white (by omega) nb g ok
      (hasFour_play_other (by decide) h)) (.inr (.inr (.inl ⟨0,(y:Int),?_⟩)))⟩
  intro k
  fin_cases k
  · exact cell a (by omega)
  · simpa using cell z2 (H:=H) (by omega)
  · simpa using cell z3 (H:=H) (by omega)
  · simpa using cell z4 (H:=H) (by omega)

lemma settle (hh : H%2=0) (hb : 5≤b) (s : Base H b m R) (t : Twinned R)
    (nb : ¬HasFour H R .black) (g : Legal H R i) (ok : Guard m R i) (p : Mid i) :
    ∃ j, Legal H (play R i .white) j ∧ Base H b m (after R i j) ∧ Twinned (after R i j) ∧
      (after R i j 0).length=(R 0).length ∧ (after R i j 3).length=(R 3).length ∧
      (after R i j 4).length=(R 4).length := by
  have len : (R i).length<H := g
  by_cases cap : (R i).length+1=H
  · obtain ⟨j,l,k⟩ := twin_cap hh s.valid t cap p
    refine ⟨j,l,s.step (by omega) nb g l ok (.inr
      ⟨by unfold Mid at p;omega,by unfold Twins at k;omega,.inl ⟨rfl,cap⟩⟩),
      twin_next t (.inr (.inl k)),?_,?_,?_⟩
    all_goals rcases k with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> simp [size]
  have l : Legal H (play R i .white) i := by rw [Legal,play_len_self];omega
  refine ⟨i,l,s.step (by omega) nb g l ok (.inl ⟨rfl,rfl⟩),twin_next t (.inl rfl),?_,?_,?_⟩
  all_goals rcases p with rfl|rfl <;> simp [size]

lemma wing (t : Twinned R) (p : i=3 ∧ j=4 ∨ i=4 ∧ j=3) : Twinned (after R i j) := by
  rcases p with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> simpa [Twinned,size] using t

theorem late (hh : H%2=0) (hb : 5≤b) (hi : 2*b+2≤H)
    {R : B5} (s : Base H b b R) (right : Held R 4 3)
    (mid : Twinned R)
    (h4 : (R 3).length%2=0) (h5 : (R 4).length%2=1)
    (small : (R 3).length≤6) (marks : Marks R) (up : Aim R 4 (2*b)) : Safe H R := by
  by_cases nb : HasFour H R .black
  · exact safeFor_of_blackFour s.now nb
  have f := s.first
  have v := s.valid 4
  have z : Seal R := .inr right
  refine safe_white_reply s.turn ⟨3,by unfold Legal;omega⟩ ?_
  intro i g
  have len : (R i).length<H := g
  have ok : Guard b R i := by
    refine ⟨z.white i,?_,?_⟩
    all_goals unfold Aim;rw [play_len];split <;> omega
  by_cases p : Mid i
  · obtain ⟨j,l,a,t,_,r4,r5⟩ := settle hh hb s mid nb g ok p
    exact ⟨j,l,late hh hb hi (R:=after R i j) a (keep right ..) t (by omega) (by omega)
      (by omega) (marks.next h4 i j) (aim up i j (by omega))⟩
  unfold Mid at p
  by_cases move : i=3 ∧ (R 3).length=6
  · obtain ⟨rfl,h⟩ := move
    exact pivot hh hb hi s (.inr rfl) nb ok g right h marks (by omega)
  by_cases cap : (R i).length+1=H
  · have eq : i=4 := by rcases fin5_cases i with rfl|rfl|rfl|rfl|rfl <;> omega
    subst i
    have l : Legal H (play R 4 .white) 3 := by simp [Legal,play_len];omega
    refine ⟨3,l,(finish hh (by omega) hi (R:=after R 4 3)
      (s.step (by omega) nb g l ok (.inr ⟨by decide,by decide,.inl ⟨rfl,cap⟩⟩))
      (z.next ..) ⟨?_,?_⟩ (twin_next mid (.inr (.inr ⟨rfl,rfl⟩))) ?_ ?_ ?_ (keep (up (by omega)) ..)).1⟩
    all_goals simp [Aim,size];omega
  have l : Legal H (play R i .white) i := by rw [Legal,play_len_self];omega
  refine ⟨i,l,late hh hb hi (R:=after R i i)
    (s.step (by omega) nb g l ok (.inl ⟨rfl,rfl⟩)) (keep right ..)
    (twin_next mid (.inl rfl)) ?_ ?_ ?_ (marks.next h4 i i) (aim up i i (by omega))⟩
  all_goals rw [size];split <;> omega
termination_by remaining H R
decreasing_by all_goals exact less s.valid g l

end Phase5.Slope
