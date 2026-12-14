import C4W5.Compact.LongWallZero.Reserve
import C4W5.Compact.LongWallZero.StakeFamily
namespace Phase5.Slope.LocalRise
open Connect4 (Player)
open Connect4.NarrowBoards C4W5
set_option maxHeartbeats 1800000
variable {a b d e u v m H : Nat} {R : B5} {i j : Fin 5}
open Grid (after)
open Relay


/-! d is read from the current fourth file. A much taller wall is allowed.
    The three stones on rows 2d, 2d+1, 2d+2 are permanent. -/
structure Run (H d : Nat) (R : B5) : Prop where
  valid : Valid H R
  turn : toMove R=.white
  now : ¬HasFour H R .white
  first : (R 0).length%2=0
  left : Aim R 0 3
  wall : ∀ y, y<6 → y%2=1 → Held R 1 y
  center : ∀ y, y≤6 → y%2=0 → Held R 2 y
  low : Held R 3 2
  high : Held R 3 4
  spots : ∀ c y, Exceptional R c y ∨ PotExc H R c y → Spot 2 c y
  base : Held R 1 (2*d-1)
  joint : Held R 2 (2*d)
  last : Held R 3 (2*d+1)
  target : Aim R 4 (2*d+2)

lemma Run.white (s : Run H d R) (nb : ¬HasFour H R .black)
    (g : Legal H R i) : ¬HasFour H (play R i .white) .white := by
  have f := s.first
  have lock : Lock 2 (play R i .white) :=
    ⟨fun _ _ => retained s.high i,fun _ _ => retained s.low i⟩
  refine stop (le_rfl : 3≤3) (by decide) (mask_of (wAim s.left (by omega))
    (fun y h o => retained (s.wall y h o) i)
    (fun y h o => retained (s.center y h o) i) lock)
    (.inl (fun _ => retained s.low i)) ?_ (fun h => nb (hasFour_play_other (by decide) h))
  intro c y h
  left
  rcases exceptional_play h with k|⟨rfl,r,_,lo⟩
  · exact s.spots c y (.inl k)
  · exact s.spots _ _ (.inr ⟨r,g,lo⟩)

lemma Run.step (s : Run H d R) (nb : ¬HasFour H R .black)
    (g : Legal H R i) (l : Legal H (play R i .white) j)
    (how : i=j ∨ (i≠0 ∧ j≠0 ∧ ((R i).length+1=H ∨ (i=4 ∧ (R 4).length=2))))
    (miss : (R 4).length%2=1 ∨ (R 4).length<2*d+2) :
    Run H d (after R i j) := by
  have a := s.first
  refine ⟨play_valid (play_valid s.valid g) l,toMove_play_black (toMove_play_white s.turn i) j,
    fun h => s.white nb g (hasFour_play_other (by decide) h),?_,aim s.left i j (by omega),
    fun y h o => keep (s.wall y h o) ..,fun y h o => keep (s.center y h o) ..,
    keep s.low ..,keep s.high ..,Stake.advance s.spots g ?_,keep s.base ..,keep s.joint ..,
    keep s.last ..,aim s.target i j (by omega)⟩
  · rw [size];split_ifs <;> omega
  · intro ne ht
    have eq : i=4 := by omega
    subst i;unfold Spot;omega

lemma Run.reached (hd : 3≤d) (hi : 2*d+4≤H) (s : Run H d R)
    (endAt : 2*d+3≤(R 4).length) : HasFour H R .black := by
  refine .inr (.inr (.inl ⟨1,((2*d-1:Nat):Int),?_⟩))
  intro k
  fin_cases k
  · exact cell s.base (by omega)
  · convert cell s.joint (H:=H) (by omega) using 2 <;> norm_num;omega
  · convert cell s.last (H:=H) (by omega) using 2 <;> norm_num;omega
  · convert cell (s.target (by omega)) (H:=H) (by omega) using 2 <;> norm_num;omega

def mate (i : Fin 5) : Fin 5 := if i=1 then 2 else if i=2 then 1 else i

theorem finish (hh : H%2=0) (hd : 3≤d) (hi : 2*d+4≤H) (s : Run H d R)
    (tw : Twinned R) (x : (R 3).length%2=0) (y : (R 4).length%2=1) : Victory H R := by
  refine Reserve.force 4 (2*d+3) mate (by decide) (by decide) (by omega) (fun B => Run H d B ∧ (B 4).length%2=1)
    (fun _ a => a.1.now) (fun _ a k => a.1.reached hd hi k) ?_ s.valid s.turn ?_ ⟨s,y⟩
  · intro B h nb room i j g l how
    have z : i=j ∨ (i≠0 ∧ j≠0 ∧ ((B i).length+1=H ∨ (i=4 ∧ (B 4).length=2))) := by
      rcases how with a|⟨k,rfl,ne⟩
      · exact .inl a
      rcases fin5_cases i with rfl|rfl|rfl|rfl|rfl <;> simp [mate] at ne ⊢ <;> omega
    refine ⟨h.1.step nb g l z (.inl h.2),?_⟩
    have t := h.2
    rw [Reserve.length]
    rcases how with rfl|⟨k,rfl,ne⟩
    · split <;> omega
    rcases fin5_cases i with rfl|rfl|rfl|rfl|rfl <;> simp [mate] at ne ⊢ <;> omega
  · have a := s.first
    unfold Twinned at tw
    refine ⟨by omega,?_,?_⟩
    · intro c ne e
      rcases fin5_cases c with rfl|rfl|rfl|rfl|rfl <;> simp [mate] at ne e ⊢ <;> omega
    intro c;rcases fin5_cases c with rfl|rfl|rfl|rfl|rfl <;> simp [mate] <;> omega

end Phase5.Slope.LocalRise
