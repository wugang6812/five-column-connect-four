import C4W5.Compact.LongWallZero.LowerGuard
namespace Phase5.Slope.Lower
open Connect4 (Player)
open Connect4.NarrowBoards C4W5
set_option maxHeartbeats 1800000
variable {a b d e u v m H : Nat} {R : B5} {i j : Fin 5}
open Grid (after)
open Relay
variable {q : Nat}

structure Tie (H b : Nat) (R : B5) : Prop where
  valid : Valid H R
  turn : toMove R=.white
  now : ¬HasFour H R .white
  first : (R 0).length%2=0
  second : (R 1).length=H
  third : (R 2).length%2=0
  side : ((R 3).length%2=0 ∧ (R 3).length≤4 ∧ (R 4).length+1=2*b) ∨
    ((R 3).length%2=1 ∧ (R 4).length%2=0)
  left : Aim R 0 3
  wall : ∀ y, y<2*b → y%2=1 → Held R 1 y
  top : Held R 1 (2*b)
  center : ∀ y, y<2*b → y%2=0 → Held R 2 y
  hit : Held R 2 (2*b-1)
  right : Held R 4 3
  last : Held R 4 (2*b-3)
  target : Aim R 3 (2*b-2)
  spots : ∀ c y, Exceptional R c y ∨ PotExc H R c y → Flag b c y

lemma Tie.height (hb : 5≤b) (hi : 2*b+2≤H) (s : Tie H b R)
    (nb : ¬HasFour H R .black) : (R 3).length+3≤2*b := by
  have := s.side
  by_contra bad
  have h := s.target (by omega)
  apply nb
  refine .inr (.inr (.inr ⟨1,((2*b:Nat):Int),?_⟩))
  intro k
  fin_cases k
  · exact cell s.top (by omega)
  · convert cell s.hit (H:=H) (by omega) using 2 <;> norm_num;omega
  · convert cell h (H:=H) (by omega) using 2 <;> norm_num;omega
  · convert cell s.last (H:=H) (by omega) using 2 <;> norm_num;omega

lemma Tie.white (hb : 5≤b) (s : Tie H b R)
    (nb : ¬HasFour H R .black) (g : Legal H R i) (lo : (R 3).length+3≤2*b) :
    ¬HasFour H (play R i .white) .white := by
  refine exclude hb ?_ ?_ (fun h => nb (hasFour_play_other (by decide) h))
  · intro c y h
    have len := stone_bound _ _ _ h
    have block : Held R c y → False := by
      intro z
      have z' : Held (play R i .white) c y := retained z i
      unfold Held at z';rw [z'] at h;contradiction
    rcases fin5_cases c with rfl|rfl|rfl|rfl|rfl <;> simp [Pale]
    · have ev := s.first;intro eq
      have t := wAim s.left (i:=i) (by omega)
      have e : y=3 := by omega
      subst y;have a := t len;unfold Held at a;rw [a] at h;contradiction
    · intro ht;by_contra bad;exact block (s.wall _ (by omega) (by omega))
    · intro ht;by_contra bad;exact block (s.center _ (by omega) (by omega))
    · rw [play_len] at len;split at len <;> omega
    · intro eq;exact block (by rw [show y=3 by omega];exact s.right)
  · intro c y h
    rcases exceptional_play h with k|⟨rfl,r,_,lo⟩
    · exact s.spots c y (.inl k)
    · exact s.spots _ _ (.inr ⟨r,g,lo⟩)

theorem tie_win (hh : H%2=0) (hb : 5≤b) (hi : 2*b+2≤H)
    {R : B5} (s : Tie H b R) : Victory H R := by
  by_cases nb : HasFour H R .black
  · exact victory_end s.now nb
  have lo := s.height hb hi nb
  have f := s.first
  have h2 := s.second
  have h3 := s.third
  have right := s.side
  refine victory_reply s.valid s.turn ⟨3,by unfold Legal;omega⟩ ?_
  intro i g
  have len : (R i).length<H := g
  have no : i≠1 := by rintro rfl;omega
  obtain ⟨j,l,sel⟩ : ∃ j, Legal H (play R i .white) j ∧
      ((i=j ∧ ((R 3).length%2=1 ∨ (i≠3 ∧ i≠4))) ∨
       ((R 3).length%2=0 ∧ ((i=3 ∧ j=4) ∨ (i=4 ∧ j=3)))) := by
    by_cases sw : (R 3).length%2=0 ∧ (i=3 ∨ i=4)
    · rcases sw with ⟨_,rfl|rfl⟩
      · exact ⟨4,by simp [Legal,play_len];omega,by omega⟩
      · exact ⟨3,by simp [Legal,play_len];omega,by omega⟩
    refine ⟨i,?_,by omega⟩
    rw [Legal,play_len_self]
    rcases fin5_cases i with rfl|rfl|rfl|rfl|rfl <;> omega
  have nw := s.white hb nb g lo
  refine ⟨j,l,tie_win hh hb hi (R:=after R i j) ⟨play_valid (play_valid s.valid g) l,
    toMove_play_black (toMove_play_white s.turn i) j,
    fun h => nw (hasFour_play_other (by decide) h),?_,?_,?_,?_,
    aim s.left i j (by omega),fun y h o => keep (s.wall y h o) ..,keep s.top ..,
    fun y h o => keep (s.center y h o) ..,keep s.hit ..,keep s.right ..,keep s.last ..,
    aim s.target i j (by omega),update s.spots g ?_⟩⟩
  · rw [size];split_ifs <;> omega
  · rw [size];split_ifs <;> omega
  · rw [size];split_ifs <;> omega
  · simp only [size];split_ifs <;> omega
  · intro ne ht
    rcases sel with ⟨eq,_⟩|⟨_,⟨rfl,rfl⟩|⟨rfl,rfl⟩⟩ <;> unfold Flag <;> omega
termination_by remaining H R
decreasing_by exact less s.valid g l

end Phase5.Slope.Lower
