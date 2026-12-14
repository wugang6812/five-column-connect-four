import C4W5.Compact.LongWallZero.Triangle
/- Analytic generalization of the CrestGuard and CrestFrame shield lemmas. -/
namespace Phase5.Slope.Shield
open Connect4 (Player)
open Connect4.NarrowBoards C4W5
set_option maxHeartbeats 3000000
variable {H p m n b a d u v e : Nat} {R : B5} {i j : Fin 5}
open Grid (after)
open Relay


class Post where
  row : Nat

variable [pinAt : Post]
def Extra (p : Nat) := 5≤pinAt.row ∧ pinAt.row≤p+1 ∧ pinAt.row%2=1

def Low (p : Nat) (c : Fin 5) (y : Nat) :=
  (c≠2 ∧ y=0) ∨ (c=3 ∧ y=1) ∨ (c=4 ∧ (y=1 ∨ (4≤p ∧ y=3) ∨ (Extra p ∧ y=pinAt.row)))

def Mark (p m : Nat) (c : Fin 5) (y : Nat) :=
  Low p c y ∨ (1≤m ∧ c=4 ∧ y=p+2) ∨
  ((m=2 ∨ m=3) ∧ c=4 ∧ y=p+5) ∨ (m=3 ∧ c=2 ∧ y=p+6) ∨ (m=4 ∧ c=3 ∧ y=p+5)

def Free (p c : Nat) (y : Int) :=
  c<5 ∧ 0≤y ∧ (c=0 → y≠3) ∧ (c=1 → y≠1 ∧ y≠3 ∧ y+1≠p ∧ y≠(p:Int)+3 ∧
    y≠(p:Int)+5 ∧ y≠(p:Int)+6) ∧
  (c=2 → y≠0 ∧ y≠2) ∧ (c=3 → y≠2 ∧ (4≤p → y≠4))

def Screen (p m : Nat) (R : B5) :=
  (1≤m → Aim R 3 (p+2) ∨ Aim R 2 (p+2)) ∧
  (m=2 ∨ m=3 → Aim R 3 (p+4) ∧ (Aim R 3 (p+6) ∨ Aim R 2 (p+7))) ∧
  (m=3 → Aim R 3 (p+5) ∧ Aim R 3 (p+7)) ∧
  (m=4 → Aim R 2 (p+6))

def SafePost (p : Nat) (R : B5) :=
  Extra p → (Held R 1 pinAt.row ∧ Held R 3 (pinAt.row-1) ∧ Held R 3 (pinAt.row+1))

lemma no_line
    (pins : SafePost p R) (mask : ∀ c y, stone (R c) y = some .white → Free p c.val y)
    (e : ∀ c y, Exceptional R c y → Mark p m c y) (guard : Screen p m R)
    (nb : ¬ HasFour H R .black)
    {x y s : Int} (sl : s=0 ∨ s=1 ∨ s= -1) (h : HasFourDir H R .white x y 1 s) : False := by
  have atK (k : Fin 4) : 0≤x+k.val ∧ Free p (x+k.val).toNat (y+k.val*s) := by
    obtain ⟨c,eq,lo,_,z⟩ := cellAtInt_some (h k)
    simp only [mul_one] at eq
    have v := mask c _ z
    rw [Int.toNat_of_nonneg lo] at v
    rw [eq,Int.toNat_natCast]
    exact ⟨by omega,v⟩
  have miss {c : Fin 5} {t : Nat} (a : Aim R c t) :
      ∀ k : Fin 4, x+k.val=c.val → y+k.val*s≠(t:Int) := by
    intro k q eq
    obtain ⟨i,ix,_,_,z⟩ := cellAtInt_some (h k)
    simp only [mul_one] at ix
    have ic : i=c := Fin.ext (by omega)
    subst i
    rw [eq,Int.toNat_natCast] at z
    have r := a (stone_bound _ _ _ z)
    unfold Held at r;rw [r] at z;contradiction
  have l := atK 0
  have u := atK 1
  have n := atK 2
  have r := atK 3
  have x0 : x=0 ∨ x=1 := by have := r.2.1; omega
  obtain ⟨k,c,eq,bad⟩ := exists_exceptional_in_line
    (Or.inr (by rcases sl with rfl|rfl|rfl <;> simp)) nb h
  have fl := e c _ bad
  have lo := (atK k).2.2.1
  simp only [mul_one] at eq
  clear h bad
  rcases fl with b|⟨a,rfl,f⟩|⟨a,rfl,f⟩|⟨a,rfl,f⟩|⟨a,rfl,f⟩
  · have fixed : ¬ (c=4 ∧ Extra p ∧ (y + (k.val : Int)*s).toNat = pinAt.row) := by
      rintro ⟨rfl,ex,atY⟩
      obtain ⟨hw,hx,hy⟩ := pins ex
      have wu : Aim R 1 pinAt.row := fun _ => hw
      have xl : Aim R 3 (pinAt.row-1) := fun _ => hx
      have xu : Aim R 3 (pinAt.row+1) := fun _ => hy
      have one : x=1 := by simp at eq;omega
      subst x
      have a0 := miss wu 0 rfl
      have a1 := miss xl 2 rfl
      have a2 := miss xu 2 rfl
      unfold Extra at ex
      simp at eq
      rcases sl with rfl|rfl|rfl <;> omega
    have base : (c≠2 ∧ (y+(k.val:Int)*s).toNat=0) ∨
        (c=3 ∧ (y+(k.val:Int)*s).toNat=1) ∨
        (c=4 ∧ ((y+(k.val:Int)*s).toNat=1 ∨ (4≤p ∧ (y+(k.val:Int)*s).toNat=3))) := by
      unfold Low at b
      tauto
    clear b fixed
    rcases x0 with rfl|rfl <;> simp [Free] at l u n r <;> rcases sl with rfl|rfl|rfl <;> omega
  · have ex : x=1 := by omega
    subst x
    simp [Free] at l
    rcases guard.1 a with v|v
    · have := miss v 2 rfl;rcases sl with rfl|rfl|rfl <;> omega
    · have := miss v 1 rfl;rcases sl with rfl|rfl|rfl <;> omega
  · have ex : x=1 := by omega
    subst x
    simp [Free] at l
    have v := miss (guard.2.1 a).1 2 rfl
    rcases (guard.2.1 a).2 with z|z
    · have := miss z 2 rfl;rcases sl with rfl|rfl|rfl <;> omega
    · have := miss z 1 rfl;rcases sl with rfl|rfl|rfl <;> omega
  · obtain ⟨b,d⟩ := guard.2.2.1 a
    rcases x0 with rfl|rfl
    · have := miss b 3 rfl;have := miss d 3 rfl
      simp [Free] at u;rcases sl with rfl|rfl|rfl <;> omega
    · have := miss b 2 rfl;have := miss d 2 rfl
      simp [Free] at l;rcases sl with rfl|rfl|rfl <;> omega
  · have b := guard.2.2.2 a
    rcases x0 with rfl|rfl
    · have := miss b 2 rfl;simp [Free] at u;rcases sl with rfl|rfl|rfl <;> omega
    · have := miss b 1 rfl;simp [Free] at l;rcases sl with rfl|rfl|rfl <;> omega

theorem exclude
    (pins : SafePost p R) (mask : ∀ c y, stone (R c) y = some .white → Free p c.val y)
    (e : ∀ c y, Exceptional R c y → Mark p m c y) (guard : Screen p m R)
    (nb : ¬ HasFour H R .black) :
    ¬ HasFour H R .white := by
  rintro (⟨x,y,p⟩|⟨x,y,p⟩|⟨x,y,p⟩|⟨x,y,p⟩)
  · obtain ⟨i,c1,g,_,s⟩ := cellAtInt_some (p 1)
    obtain ⟨j,c2,_,_,t⟩ := cellAtInt_some (p 2)
    obtain ⟨l,c3,_,_,u⟩ := cellAtInt_some (p 3)
    obtain ⟨z,cz,lo,_,w⟩ := cellAtInt_some (p 0)
    norm_num at c1 g s c2 t c3 u lo cz w
    have ji : j=i := Fin.ext (by omega)
    have li : l=i := Fin.ext (by omega)
    subst j; subst l
    have k := e i _ ⟨t,.inr (by rwa [show (y+2).toNat-1=(y+1).toNat by omega])⟩
    have d := e i _ ⟨u,.inr (by rwa [show (y+3).toNat-1=(y+2).toNat by omega])⟩
    have zi : z=i := Fin.ext (by omega)
    subst z
    have v := e i _ ⟨s,.inr (by rwa [show (y+1).toNat-1=y.toNat by omega])⟩
    unfold Mark Low Extra at v k d;omega
  all_goals exact no_line pins mask e guard nb (by decide) p


end Phase5.Slope.Shield

namespace Phase5.Slope.Shield
open Connect4 (Player)
open Connect4.NarrowBoards C4W5
set_option maxHeartbeats 3000000
variable {H p m n b a d u v e : Nat} {R : B5} {i j : Fin 5}
open Grid (after)
open Relay
variable [pinAt : Post]


lemma advance (old : ∀ c y, Exceptional R c y ∨ PotExc H R c y → Mark p m c y)
    (g : Legal H R i)
    (extra : i≠j → (R i).length+1<H → Mark p m i ((R i).length+1)) :
    ∀ c y, Exceptional (after R i j) c y ∨ PotExc H (after R i j) c y → Mark p m c y := by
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





structure Frame (H p m : Nat) (R : B5) : Prop where
  valid : Valid H R
  turn : toMove R=.white
  now : ¬HasFour H R .white
  even : p%2=0
  hi : p+8≤H
  hh : H%2=0
  first : (R 0).length%2=0
  second : (R 1).length%2=0
  left : Aim R 0 3
  wall : ∀ y, y≤p+5 → y%2=1 → Held R 1 y
  top : Held R 1 (p+6)
  base : Held R 2 0
  low : Held R 2 2
  bolt : Held R 3 2
  pin : 4≤p → Held R 3 4
  post : SafePost p R
  spots : ∀ c y, Exceptional R c y ∨ PotExc H R c y → Mark p m c y

def Extend (m n : Nat) := m=n ∨ m=0 ∨ (m=1 ∧ 1≤n) ∨ (m=2 ∧ n=3)

lemma Frame.widen (s : Frame H p m R) (ex : Extend m n) : Frame H p n R := by
  refine {s with spots := ?_}
  intro c y e
  have h := s.spots c y e
  unfold Extend at ex
  rcases h with k | ⟨k,v⟩ | ⟨k,v⟩ | ⟨k,v⟩ | ⟨k,v⟩
  · exact .inl k
  · exact .inr (.inl ⟨by omega,v⟩)
  · exact .inr (.inr (.inl ⟨by omega,v⟩))
  · exact .inr (.inr (.inr (.inl ⟨by omega,v⟩)))
  · exact .inr (.inr (.inr (.inr ⟨by omega,v⟩)))

lemma Frame.white (s : Frame H p m R) (nb : ¬HasFour H R .black)
    (g : Legal H R i) (guard : Screen p m (play R i .white)) :
    ¬HasFour H (play R i .white) .white := by
  have f := s.first
  have ev := s.even
  have pins : SafePost p (play R i .white) := by
    intro hp
    obtain ⟨a,b,c⟩ := s.post hp
    exact ⟨retained a i,retained b i,retained c i⟩
  refine exclude pins ?_ ?_ guard (fun h => nb (hasFour_play_other (by decide) h))
  · intro c y z
    have len := stone_bound _ _ _ z
    have bad : Held R c y → False := by
      intro a
      have v : Held (play R i .white) c y := retained a i
      unfold Held at v;rw [v] at z;contradiction
    rcases fin5_cases c with rfl|rfl|rfl|rfl|rfl <;> simp [Free]
    · intro eq;apply bad;rw [show y=3 by omega];apply s.left
      rw [play_len] at len;split at len <;> omega
    · have j : y≠p+6 := by intro eq;apply bad;rw [eq];exact s.top
      have k : y≤p+5 → y%2≠1 := fun le o => bad (s.wall y le o)
      omega
    · have r : y≠0 := by intro eq;apply bad;rw [eq];exact s.base
      have t : y≠2 := by intro eq;apply bad;rw [eq];exact s.low
      omega
    · have r : y≠2 := by intro eq;apply bad;rw [eq];exact s.bolt
      have t : 4≤p → y≠4 := by intro hp eq;apply bad;rw [eq];exact s.pin hp
      omega
  intro c y z
  rcases exceptional_play z with k|⟨rfl,r,_,low⟩
  · exact s.spots c y (.inl k)
  · exact s.spots _ _ (.inr ⟨r,g,low⟩)

lemma Frame.go (s : Frame H p m R) (g : Legal H R i)
    (l : Legal H (play R i .white) j) (nw : ¬HasFour H (play R i .white) .white)
    (ord : Extend m n)
    (act : i=j ∨ (2≤i.val ∧ 2≤j.val ∧ ((R i).length+1=H ∨ Mark p n i ((R i).length+1)))) :
    Frame H p n (after R i j) := by
  have f := s.first
  have t := s.second
  refine ⟨play_valid (play_valid s.valid g) l,toMove_play_black (toMove_play_white s.turn i) j,
    fun h => nw (hasFour_play_other (by decide) h),s.even,s.hi,s.hh,?_,?_,
    aim s.left i j (by omega),fun y k o => keep (s.wall y k o) ..,keep s.top ..,
    keep s.base ..,keep s.low ..,keep s.bolt ..,fun h => keep (s.pin h) ..,
    fun hp => ⟨keep (s.post hp).1 ..,keep (s.post hp).2.1 ..,keep (s.post hp).2.2 ..⟩,
    advance (s.widen ord).spots g (fun ne lt => ((act.resolve_left ne).2.2.resolve_left (by omega)))⟩
  all_goals rw [size];split_ifs <;> omega

lemma Frame.same (s : Frame H p m R) (g : Legal H R i)
    (l : Legal H (play R i .white) i) (nw : ¬HasFour H (play R i .white) .white) :
    Frame H p m (after R i i) := s.go g l nw (.inl rfl) (.inl rfl)

lemma place (neq : j≠i) (z : (R j).length=n) : Held (after R i j) j n := by
  simp [Held,after,play_eq,play_ne _ _ _ _ neq,stone_append,z]

lemma fixed {c : Fin 5} {y : Nat} (h : Held R c y) : Aim (play R i .white) c y :=
  fun _ => retained h i

lemma blank : Screen p 0 R := by unfold Screen;omega

end Phase5.Slope.Shield
