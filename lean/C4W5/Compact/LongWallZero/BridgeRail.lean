import C4W5.Compact.LongWallZero.BridgeGuard
namespace Phase5.Slope.Bridge
open Connect4 (Player)
open Connect4.NarrowBoards C4W5
set_option maxHeartbeats 1800000
variable {a b d e u v m H : Nat} {R : B5} {i j : Fin 5}
open Grid (after)
open Relay
variable {q t : Nat}


structure Rail (H b t : Nat) (R : B5) : Prop where
  valid : Valid H R
  turn : toMove R=.white
  now : ¬HasFour H R .white
  first : (R 0).length%2=0
  second : (R 1).length%2=0
  third : (R 2).length%2=0
  left : Clear R
  wall : ∀ y, y<2*b → y%2=1 → Held R 1 y
  top : Held R 1 (2*b)
  center : ∀ y, y≤t → y%2=0 → Held R 2 y
  right : ∀ y, y=1 ∨ y=3 → Held R 4 y
  spots : ∀ c y, Exceptional R c y ∨ PotExc H R c y → Flag b t c y

def Guarded (b t : Nat) (R : B5) :=
  (R 3).length<t ∧ (R 3).length+2≠2*b ∧ Aim R 3 (2*b-2)

lemma Rail.white (hb : 5≤b) (ht : Target b t) (s : Rail H b t R)
    (nb : ¬HasFour H R .black) (g : Legal H R i) (lo : Guarded b t R) :
    ¬HasFour H (play R i .white) .white := by
  have h := s.first
  unfold Guarded at lo
  refine exclude hb ht ?_ ?_ (fun h => nb (hasFour_play_other (by decide) h))
  · intro c y p
    have len := stone_bound _ _ _ p
    have bad : Held R c y → False := by
      intro a
      have v : Held (play R i .white) c y := retained a i
      unfold Held at v;rw [v] at p;contradiction
    have skip : Aim R c y → (R c).length≠y → False := by
      intro z f;rw [play_len] at len;apply bad;apply z;split at len <;> omega
    rcases fin5_cases c with rfl|rfl|rfl|rfl|rfl <;> simp [Pale]
    · constructor <;> intro eq <;> exact skip (s.left y (by omega)) (by omega)
    · intro lt;by_contra ne;exact bad (s.wall y (by omega) (by omega))
    · intro lt;by_contra ne;exact bad (s.center y (by omega) (by omega))
    · constructor
      · rw [play_len] at len;split at len <;> omega
      intro eq
      have e : y=2*b-2 := by omega
      subst y;exact skip lo.2.2 (by omega)
    · constructor <;> intro eq <;> exact bad (s.right y (by omega))
  intro c y p
  rcases exceptional_play p with k|⟨rfl,r,_,low⟩
  · exact s.spots c y (.inl k)
  · exact s.spots _ _ (.inr ⟨r,g,low⟩)

lemma Rail.step (s : Rail H b t R) (g : Legal H R i)
    (l : Legal H (play R i .white) j) (nw : ¬HasFour H (play R i .white) .white)
    (sw : i=j ∨ (i=3 ∧ j=4 ∨ i=4 ∧ j=3))
    (extra : i≠j → (R i).length+1<H → Flag b t i ((R i).length+1)) :
    Rail H b t (after R i j) := by
  have a := s.first
  have h2 := s.second
  have h3 := s.third
  refine ⟨play_valid (play_valid s.valid g) l,toMove_play_black (toMove_play_white s.turn i) j,
    fun h => nw (hasFour_play_other (by decide) h),?_,?_,?_,s.left.next a i j,
    fun y h o => keep (s.wall y h o) ..,keep s.top ..,fun y h o => keep (s.center y h o) ..,
    fun y h => keep (s.right y h) ..,update s.spots g extra⟩
  all_goals rw [size];split_ifs <;> omega

def Line (b t : Nat) (R : B5) :=
  (t+2=2*b ∧ Held R 2 (2*b-1) ∧ Held R 4 (2*b-3)) ∨
  (t=2*b ∧ (Held R 4 (2*b) ∨
    (Held R 1 (2*b+2) ∧ Held R 2 (2*b+1) ∧ Held R 4 (2*b-1))))

lemma Line.next (s : Line b t R) (i j) : Line b t (after R i j) := by
  rcases s with ⟨a,c,e⟩|⟨a,e|⟨u,v,k⟩⟩
  · exact .inl ⟨a,keep c ..,keep e ..⟩
  · exact .inr ⟨a,.inl (keep e ..)⟩
  · exact .inr ⟨a,.inr ⟨keep u ..,keep v ..,keep k ..⟩⟩

lemma Rail.done (hb : 5≤b) (hi : 2*b+2≤H) (s : Rail H b t R)
    (line : Line b t R) (hit : Held R 3 t) : HasFour H R .black := by
  rcases line with ⟨e,c,z⟩|⟨rfl,z|⟨w,c,d⟩⟩
  · refine .inr (.inr (.inr ⟨1,((2*b:Nat):Int),?_⟩))
    intro k
    fin_cases k
    · exact cell s.top (by omega)
    · convert cell c (H:=H) (by omega) using 2 <;> norm_num;omega
    · convert cell hit (H:=H) (by omega) using 2 <;> norm_num;omega
    · convert cell z (H:=H) (by omega) using 2 <;> norm_num;omega
  · refine .inr (.inl ⟨1,((2*b:Nat):Int),?_⟩)
    intro k
    fin_cases k <;> simp only [mul_zero,add_zero]
    · exact cell s.top (by omega)
    · exact cell (s.center _ le_rfl (by omega)) (by omega)
    · exact cell hit (by omega)
    · exact cell z (by omega)
  have v := s.valid 1
  have u : 2*b+2<(R 1).length := stone_bound _ _ _ w
  refine .inr (.inr (.inr ⟨1,((2*b+2:Nat):Int),?_⟩))
  intro k
  fin_cases k
  · exact cell w (by omega)
  · convert cell c (H:=H) (by omega) using 2 <;> norm_num;omega
  · convert cell hit (H:=H) (by omega) using 2 <;> norm_num
  · convert cell d (H:=H) (by omega) using 2 <;> norm_num;omega

end Phase5.Slope.Bridge
