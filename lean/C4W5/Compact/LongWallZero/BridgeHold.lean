import C4W5.Compact.LongWallZero.BridgeGuard
namespace Phase5.Slope.Bridge
open Connect4 (Player)
open Connect4.NarrowBoards C4W5
set_option maxHeartbeats 1800000
variable {a b d e u v m H : Nat} {R : B5} {i j : Fin 5}
open Grid (after)
open Relay
variable {q t : Nat}


def Bottom (c : Fin 5) (y : Nat) := (c≠2 ∧ y=0) ∨ (c=3 ∧ y=1) ∨ (c=3 ∧ y=2)

structure Hold (H b : Nat) (R : B5) : Prop where
  valid : Valid H R
  turn : toMove R=.white
  now : ¬HasFour H R .white
  first : (R 0).length%2=0
  second : (R 1).length%2=0
  third : (R 2).length%2=1
  fourth : (R 3).length%2=0
  fifth : (R 4).length%2=0
  ht : 3≤(R 2).length
  min4 : 2≤(R 3).length
  bound : (R 4).length+2≤2*b
  left : Clear R
  wall : ∀ y, y<2*b → y%2=1 → Held R 1 y
  top : Held R 1 (2*b)
  center : ∀ y, y%2=0 → Aim R 2 y
  min5 : 4≤(R 4).length
  marks : ∀ y, 3≤y → y%2=1 → Aim R 3 y
  right : Clear5 R
  spots : ∀ c y, Exceptional R c y ∨ PotExc H R c y → Bottom c y

lemma Hold.guard (s : Hold H b R) (c : Fin 5) (y : Nat) (v : Bottom c y) :
    Sites R 0 c y := by
  have h := s.min5
  rcases v with a|a|⟨rfl,rfl⟩
  · exact .inl (.inl a)
  · exact .inl (.inr (.inl a))
  exact .inr ⟨rfl,.inl rfl,fun z k => s.left z (by omega),fun z k => s.right z (by omega) (by omega)⟩

lemma Hold.full (s : Hold H b R) (hi : 2*b<(R 2).length) : Base H b 0 R true :=
  ⟨s.valid,s.turn,s.now,s.first,s.left 3 rfl,s.wall,s.top,
   fun y h o => s.center y o (by omega),fun c y h => s.guard c y (s.spots c y h),by omega⟩

lemma Hold.gate (s : Hold H b R) (i : Fin 5) : Guard 0 R i := by
  have h := s.fifth
  exact ⟨.inr (wAim (s.right 3 rfl) (by omega)),by unfold Lock;omega⟩

lemma Hold.white (hb : 5≤b) (s : Hold H b R) (nb : ¬HasFour H R .black)
    (g : Legal H R i) : ¬HasFour H (play R i .white) .white := by
  have f := s.first
  have c3 := s.third
  refine stop (by omega : 3≤b) (Nat.zero_le b) ?_ (s.gate i).1 ?_
    (fun h => nb (hasFour_play_other (by decide) h))
  · intro c y h
    have len := stone_bound _ _ _ h
    have bad : Aim R c y → (R c).length≠y → False := by
      intro a skip
      have t := wAim a (i:=i) (by omega) len
      unfold Held at t;rw [t] at h;contradiction
    rcases fin5_cases c with rfl|rfl|rfl|rfl|rfl <;> simp [Light]
    · intro z;exact bad (s.left y (by omega)) (by omega)
    · intro le;by_contra ne
      have t : Held (play R i .white) 1 y := retained (s.wall y (by omega) (by omega)) i
      unfold Held at t;rw [t] at h;contradiction
    · intro le;by_contra ne;exact bad (s.center y (by omega)) (by omega)
  intro c y h
  have z : Bottom c y := by
    rcases exceptional_play h with k|⟨rfl,r,_,lo⟩
    · exact s.spots c y (.inl k)
    · exact s.spots _ _ (.inr ⟨r,g,lo⟩)
  rcases s.guard c y z with k|⟨rfl,t,left,right⟩
  · exact .inl k
  exact .inr ⟨rfl,t,fun a h => wAim (left a h) (by omega),fun a h => retained (right a h) i⟩

lemma advance (old : ∀ c y, Exceptional R c y ∨ PotExc H R c y → Bottom c y)
    (g : Legal H R i)
    (extra : i≠j → (R i).length+1<H → Bottom i ((R i).length+1)) :
    ∀ c y, Exceptional (after R i j) c y ∨ PotExc H (after R i j) c y → Bottom c y := by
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



lemma Hold.next (s : Hold H b R) (g : Legal H R i) (l : Legal H (play R i .white) i)
    (nw : ¬HasFour H (play R i .white) .white)
    (skip : ¬(i=4 ∧ (R 4).length+2=2*b)) : Hold H b (after R i i) := by
  have f := s.first
  have h2 := s.second
  have h3 := s.third
  have h4 := s.fourth
  have h5 := s.fifth
  have hi := s.bound
  have len : (R i).length<H := g
  refine ⟨play_valid (play_valid s.valid g) l,toMove_play_black (toMove_play_white s.turn i) i,
    fun h => nw (hasFour_play_other (by decide) h),?_,?_,?_,?_,?_,
    s.ht.trans (grown ..),s.min4.trans (grown ..),?_,s.left.next f i i,
    fun y h o => keep (s.wall y h o) ..,keep s.top ..,fun y o => aim (s.center y o) i i (by omega),
    s.min5.trans (grown ..),
    fun y h o => aim (s.marks y h o) i i (by omega),fun y o => aim (s.right y o) i i (by omega),
    advance s.spots g (by omega)⟩
  all_goals rw [size];split <;> omega

end Phase5.Slope.Bridge
