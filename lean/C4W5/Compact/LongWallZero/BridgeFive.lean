import C4W5.Compact.LongWallZero.BridgeStopper
namespace Phase5.Slope.Bridge
open Connect4 (Player)
open Connect4.NarrowBoards C4W5
set_option maxHeartbeats 1800000
variable {a b d e u v m H : Nat} {R : B5} {i j : Fin 5}
open Grid (after)
open Relay
variable {q t : Nat}


lemma thin_white (s : Rail H 5 10 R) (thin : Thin 5 H R)
    (nb : ¬HasFour H R .black) (g : Legal H R i)
    (x : (R 3).length≤8) (y : (R 4).length=9) :
    ¬HasFour H (play R i .white) .white := by
  have a := s.first
  let m := if i=3 then 0 else 5
  have m0 : i=3 → m=0 := by intro h;simp [m,h]
  have m5 : i≠3 → m=5 := by intro h;simp [m,h]
  have p : m≤5 := by unfold m;split <;> omega
  have lock : Lock m (play R i .white) := by
    unfold Lock Aim
    rw [play_len]
    split <;> omega
  refine stop (by decide : 3≤5) p
    (mask_of (wAim (s.left 3 rfl) (by omega)) (fun y h o => retained (s.wall y h o) i)
      (fun y h o => retained (s.center y h o) i) lock)
    (.inr (fun _ => retained (s.right 3 (.inr rfl)) i)) ?_
    (fun h => nb (hasFour_play_other (by decide) h))
  intro c v e
  have u : Exceptional R c v ∨ PotExc H R c v := by
    rcases exceptional_play e with k|⟨rfl,r,_,lo⟩
    · exact .inl k
    · exact .inr ⟨r,g,lo⟩
  rcases thin c v u with (k|k|⟨rfl,rfl⟩)|⟨rfl,eq⟩
  · exact .inl (.inl k)
  · exact .inl (.inr (.inl k))
  · exact .inr ⟨rfl,.inl rfl,fun z h => wAim (s.left z (by omega)) (by omega),
      fun z h => retained (s.right z (by omega)) i⟩
  have l := stone_bound _ _ _ e.1
  rw [play_len] at l
  left;unfold Spot;split at l <;> omega

def Choice (H : Nat) (R : B5) :=
  Stopper H R ∨ ((R 3).length≤6 ∧ Held R 1 12 ∧ Held R 2 11)

theorem race_five (hh : H%2=0) (hi : 12≤H)
    {R : B5} (s : Rail H 5 10 R) (thin : Thin 5 H R) (m : Studs R)
    (ev : (R 3).length%2=0) (range : 2≤(R 3).length ∧ (R 3).length≤8)
    (edge : (R 4).length=9) (ch : Choice H R) : Safe H R := by
  by_cases nb : HasFour H R .black
  · exact safeFor_of_blackFour s.now nb
  have f := s.first
  have u := s.second
  have c := s.third
  refine safe_white_reply s.turn ⟨4,by unfold Legal;omega⟩ ?_
  intro i g
  have len : (R i).length<H := g
  have nw := thin_white s thin nb g range.2 edge
  by_cases top : (i=3 ∨ i=4) ∧ (R 3).length=8
  · have z : Stopper H R := ch.resolve_right (by omega)
    by_cases left : 6≤(R 0).length
    · rcases top with ⟨rfl|rfl,h⟩
      · exact to_four hh le_rfl hi s thin h (by omega) left g nw
      · exact last_claim hh hi s thin h edge z left g nw
    exact strike le_rfl hi s.wall (fun y r o => s.center y (by omega) o)
      m f nw (by omega) (by omega) (by omega)
  have l : Legal H (play R i .white) i := by
    rw [Legal,play_len_self];rcases fin5_cases i with rfl|rfl|rfl|rfl|rfl <;> omega
  have a := s.step g l nw (.inl rfl) (by omega)
  by_cases five : i=4
  · subst i
    have z : Held (after R 4 4) 4 10 := by
      unfold Held after;rw [play_eq,stone_append,play_len_self,edge];rfl
    refine ⟨4,l,(win hh le_rfl hi (R:=after R 4 4) a (.inr ⟨rfl,.inl z⟩)
      (.inl ⟨?_,?_,?_,?_,?_⟩) ?_ ?_).1⟩
    all_goals simp [Aim,size];omega
  by_cases choose : Choice H (after R i i)
  · refine ⟨i,l,race_five hh hi (R:=after R i i) a (thin.next g)
        (fun y p q o => aim (m y p q o) i i (by omega)) ?_ ?_ ?_ choose⟩
    all_goals rw [size];split <;> omega
  rcases ch with safe|⟨sm,v,t⟩
  · exact False.elim (choose (.inl (safe.next i i)))
  have big : 6<(after R i i 3).length := by
    by_contra! h;exact choose (.inr ⟨h,keep v ..,keep t ..⟩)
  rw [size] at big
  have eq : i=3 := by split at big <;> omega
  subst i
  have x : (R 3).length=6 := by simp at big;omega
  have l5 : Legal H (play R 3 .white) 4 := by simp [Legal,play_len];omega
  have a5 := s.step g l5 nw (.inr (.inl ⟨rfl,rfl⟩)) (by simp [Flag,x])
  have h5 : Held (after R 3 4) 4 9 := by simp [Held,after,play_eq,play_ne,stone_append,edge]
  refine ⟨4,l5,(win hh le_rfl hi (R:=after R 3 4) a5
    (.inr ⟨rfl,.inr ⟨keep v ..,keep t ..,h5⟩⟩)
    (.inr ⟨?_,?_⟩) ?_ ?_).1⟩
  all_goals simp [size,Aim,edge,x]
termination_by remaining H R
decreasing_by all_goals exact less s.valid g l

end Phase5.Slope.Bridge
