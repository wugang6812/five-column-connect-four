import C4W5.Compact.LongWallZero.ShortGuard
namespace Phase5.Slope.Bridge
open Connect4 (Player)
open Connect4.NarrowBoards C4W5
set_option maxHeartbeats 1800000
variable {a b d e u v m H : Nat} {R : B5} {i j : Fin 5}
open Grid (after)
open Relay
variable {q t : Nat}

namespace Short

structure Seed (H b : Nat) (R : B5) : Prop where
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
  marks : ∀ y, 3≤y → y%2=1 → Aim R 3 y
  right : Clear5 R
  spots : ∀ c y, Exceptional R c y ∨ PotExc H R c y → Bottom c y

lemma Seed.ready (s : Seed H b R) (e : 4≤(R 4).length) : Hold H b R :=
  ⟨s.valid,s.turn,s.now,s.first,s.second,s.third,s.fourth,s.fifth,s.ht,s.min4,s.bound,
   s.left,s.wall,s.top,s.center,e,s.marks,s.right,s.spots⟩

lemma Seed.white (hb : 5≤b) (s : Seed H b R) (nb : ¬HasFour H R .black)
    (g : Legal H R i) : ¬HasFour H (play R i .white) .white := by
  have h := s.first
  have k := s.third
  have v := s.fifth
  refine exclude ?_ ?_ (fun h => nb (hasFour_play_other (by decide) h))
  · intro c y p
    have len := stone_bound _ _ _ p
    have bad : Held R c y → False := by
      intro a
      have z : Held (play R i .white) c y := retained a i
      unfold Held at z;rw [z] at p;contradiction
    rcases fin5_cases c with rfl|rfl|rfl|rfl|rfl <;> simp [Free]
    · constructor <;> intro eq <;> apply bad <;> apply s.left y (by omega) <;>
        rw [play_len] at len <;> split at len <;> omega
    · intro lt;by_contra ne;exact bad (s.wall y (by omega) (by omega))
    · intro lt;by_contra ne;apply bad;apply s.center y (by omega)
      rw [play_len] at len;split at len <;> omega
    · constructor <;> intro eq <;> apply bad <;> apply s.right y (by omega) <;>
        rw [play_len] at len <;> split at len <;> omega
  intro c y p
  rcases exceptional_play p with z|⟨rfl,r,_,low⟩
  · exact s.spots c y (.inl z)
  · exact s.spots _ _ (.inr ⟨r,g,low⟩)

lemma Seed.next (s : Seed H b R) (g : Legal H R i) (l : Legal H (play R i .white) i)
    (nw : ¬HasFour H (play R i .white) .white)
    (skip : ¬(i=4 ∧ (R 4).length+2=2*b)) : Seed H b (after R i i) := by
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
    fun y h o => aim (s.marks y h o) i i (by omega),fun y o => aim (s.right y o) i i (by omega),
    advance s.spots g (by omega)⟩
  all_goals rw [size];split <;> omega

end Short
end Phase5.Slope.Bridge
