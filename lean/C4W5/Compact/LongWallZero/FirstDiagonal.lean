import C4W5.Compact.LongWallZero.FirstGuard
namespace Phase5.Slope.FirstRise
open Connect4 (Player)
open Connect4.NarrowBoards C4W5
set_option maxHeartbeats 1800000
variable {a b d e u v m H : Nat} {R : B5} {i j : Fin 5}
open Grid (after)
open Relay

lemma advance (old : ∀ c y, Exceptional R c y ∨ PotExc H R c y → Spot m c y)
    (g : Legal H R i)
    (extra : i≠j → (R i).length+1<H → Spot m i ((R i).length+1)) :
    ∀ c y, Exceptional (after R i j) c y ∨ PotExc H (after R i j) c y → Spot m c y := by
  intro c y h
  rcases h with z|pot
  · rcases exceptional_play z with z|⟨_,_,bad,_⟩
    · rcases exceptional_play z with k|⟨rfl,r,_,low⟩
      · exact old _ _ (.inl k)
      · exact old _ _ (.inr ⟨r,g,low⟩)
    · contradiction
  by_cases cj : c=j
  · subst c;exact False.elim (not_exc_top_black pot)
  by_cases ci : c=i
  · subst c
    have ht := pot.2.1
    have hit := pot.1
    rw [size,ite_eq_left rfl,ite_eq_right cj] at ht hit
    rw [hit];exact extra cj ht
  · unfold PotExc after at pot
    rw [play_ne _ _ _ _ cj,play_ne _ _ _ _ ci] at pot
    exact old c y (.inr pot)




structure Run (H d : Nat) (R : B5) : Prop where
  valid : Valid H R
  turn : toMove R=.white
  now : ¬HasFour H R .white
  first : (R 0).length%2=0
  left : Aim R 0 3
  wall : Held R 1 1
  center : ∀ y, y≤2 → y%2=0 → Held R 2 y
  low : Held R 3 2
  spots : ∀ c y, Exceptional R c y ∨ PotExc H R c y → Spot 1 c y
  base : Held R 1 (2*d-1)
  joint : Held R 2 (2*d)
  last : Held R 3 (2*d+1)
  target : Aim R 4 (2*d+2)

lemma Run.white (s : Run H d R) (nb : ¬HasFour H R .black)
    (g : Legal H R i) : ¬HasFour H (play R i .white) .white := by
  have f := s.first
  refine exclude ?_ ?_ (fun h => nb (hasFour_play_other (by decide) h))
  · intro c y p
    have len := stone_bound _ _ _ p
    have bad : Held R c y → False := by
      intro a
      have z : Held (play R i .white) c y := retained a i
      unfold Held at z;rw [z] at p;contradiction
    rcases fin5_cases c with rfl|rfl|rfl|rfl|rfl <;> simp [Free]
    · intro eq;apply bad;rw [show y=3 by omega];apply s.left
      rw [play_len] at len;split at len <;> omega
    · intro eq;apply bad;rw [show y=1 by omega];exact s.wall
    · intro lt;by_contra ne;exact bad (s.center y (by omega) (by omega))
    · intro eq;apply bad;rw [show y=2 by omega];exact s.low
  intro c y p
  rcases exceptional_play p with z|⟨rfl,r,_,low⟩
  · exact s.spots c y (.inl z)
  · exact s.spots _ _ (.inr ⟨r,g,low⟩)

lemma Run.step (s : Run H d R) (nb : ¬HasFour H R .black)
    (g : Legal H R i) (l : Legal H (play R i .white) j)
    (how : i=j ∨ (i≠0 ∧ j≠0 ∧ ((R i).length+1=H)))
    (miss : (R 4).length%2=1 ∨ (R 4).length<2*d+2) :
    Run H d (after R i j) := by
  have a := s.first
  refine ⟨play_valid (play_valid s.valid g) l,toMove_play_black (toMove_play_white s.turn i) j,
    fun h => s.white nb g (hasFour_play_other (by decide) h),?_,aim s.left i j (by omega),
    keep s.wall ..,fun y h o => keep (s.center y h o) ..,
    keep s.low ..,advance s.spots g (by omega),keep s.base ..,keep s.joint ..,
    keep s.last ..,aim s.target i j (by omega)⟩
  · rw [size];split_ifs <;> omega

lemma Run.reached (hd : 1≤d) (hi : 2*d+4≤H) (s : Run H d R)
    (endAt : 2*d+3≤(R 4).length) : HasFour H R .black := by
  refine .inr (.inr (.inl ⟨1,((2*d-1:Nat):Int),?_⟩))
  intro k
  fin_cases k
  · exact cell s.base (by omega)
  · convert cell s.joint (H:=H) (by omega) using 2 <;> norm_num;omega
  · convert cell s.last (H:=H) (by omega) using 2 <;> norm_num;omega
  · convert cell (s.target (by omega)) (H:=H) (by omega) using 2 <;> norm_num;omega

def mate (i : Fin 5) : Fin 5 := if i=1 then 2 else if i=2 then 1 else i

theorem finish (hh : H%2=0) (hd : 1≤d) (hi : 2*d+4≤H) (s : Run H d R)
    (tw : Twinned R) (x : (R 3).length%2=0) (y : (R 4).length%2=1) : Victory H R := by
  refine Reserve.force 4 (2*d+3) mate (by decide) (by decide) (by omega) (fun B => Run H d B ∧ (B 4).length%2=1)
    (fun _ a => a.1.now) (fun _ a k => a.1.reached hd hi k) ?_ s.valid s.turn ?_ ⟨s,y⟩
  · intro B h nb room i j g l how
    have z : i=j ∨ (i≠0 ∧ j≠0 ∧ ((B i).length+1=H)) := by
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

end Phase5.Slope.FirstRise
