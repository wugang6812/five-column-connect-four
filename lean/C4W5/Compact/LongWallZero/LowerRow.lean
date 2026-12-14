import C4W5.Compact.LongWallZero.LowerClaim
namespace Phase5.Slope.Lower
open Connect4 (Player)
open Connect4.NarrowBoards C4W5
set_option maxHeartbeats 1800000
variable {a b d e u v m H : Nat} {R : B5} {i j : Fin 5}
open Grid (after)
open Relay
variable {q : Nat}

def Land (R : B5) := after R 4 2

lemma Wait.land (_hb : 5≤b) (s : Wait H b R)
    (g : Legal H R 4) (edge : (R 4).length+2=2*b) :
    ∀ c y, Exceptional (Land R) c y ∨ PotExc H (Land R) c y → Spot b c y := by
  have sub : ∀ c y, Exceptional R c y ∨ PotExc H R c y → Spot b c y := by
    intro c y t
    have v := s.spots c y t
    unfold Spot at *;omega
  intro c y h
  rcases h with z|pot
  · rcases exceptional_play z with z|⟨_,_,bad,_⟩
    · rcases exceptional_play z with k|⟨rfl,r,_,low⟩
      · exact sub _ _ (.inl k)
      · exact sub _ _ (.inr ⟨r,g,low⟩)
    · contradiction
  by_cases cj : c=2
  · subst c;exact False.elim (not_exc_top_black pot)
  by_cases ci : c=4
  · subst c
    have hit := pot.1
    simp [Land,size] at hit
    unfold Spot;omega
  · unfold PotExc Land after at pot
    rw [play_ne _ _ _ _ cj,play_ne _ _ _ _ ci] at pot
    exact sub c y (.inr pot)

lemma tidy (k : ∀ c y, Exceptional R c y ∨ PotExc H R c y → Spot b c y) : Clean R ∧ Top H R := by
  constructor
  · rintro i y lo ⟨u,v,w⟩
    have a := k i (y+1) (.inl ⟨v,.inr u⟩)
    have t := k i (y+2) (.inl ⟨w,.inr v⟩)
    unfold Spot at *;omega
  · rintro i y lo g r ⟨u,v⟩
    have a := k i (y+1) (.inl ⟨v,.inr u⟩)
    have t := k i (y+2) (.inr ⟨r,g,.inr (by rwa [show (R i).length-1=y+1 by omega])⟩)
    unfold Spot at *;omega

lemma Wait.mark (s : Wait H b R) (next : (R 2).length+1=q) (small : (R 3).length+2≤q)
    (edge : (R 4).length+2=2*b) (lo : q+2≤2*b) : Mark b q (Land R) := by
  have a := s.first
  have h := s.third
  have t := s.fifth
  intro c y w
  have len := stone_bound _ _ _ w
  have bad : Aim R c y → (R c).length≠y → False := by
    intro u k
    have z := aim u 4 2 k len
    unfold Held at z;unfold Land at w;rw [z] at w;contradiction
  rcases fin5_cases c with rfl|rfl|rfl|rfl|rfl <;> simp [Low]
  · by_contra z;exact bad (s.left _ (by omega)) (by omega)
  · intro ht;by_contra z
    have k := keep (s.wall y (by omega) (by omega)) 4 2
    unfold Held at k;unfold Land at w;rw [k] at w;contradiction
  · intro ht;by_contra z;exact bad (s.center _ (by omega)) (by omega)
  · simp [Land,size] at len;omega
  · intro ht;by_contra z;exact bad (s.right _ (by omega)) (by omega)

lemma Wait.hit (_s : Wait H b R) (next : (R 2).length+1=q) : Held (Land R) 2 (q-1) := by
  subst q;simp [Held,Land,after,play_eq,play_ne,stone_append]

lemma lower_row (hh : H%2=0) (hb : 5≤b) (hi : 2*b+2≤H) (s : Wait H b R)
    (g : Legal H R 4) (edge : (R 4).length+2=2*b)
    (nw : ¬HasFour H (play R 4 .white) .white)
    (next : (R 2).length+1=q) (small : (R 3).length+2≤q) (lo : q+2≤2*b) :
    Respond H R 4 := by
  have h := s.third
  have v := s.ht
  have t := s.fourth
  have u := s.second
  have k := s.fifth
  have ev : q%2=0 := by omega
  have l : Legal H (play R 4 .white) 2 := by simp [Legal,play_len];omega
  have cut := s.mark next small edge lo
  have c3 : q≤(Land R 2).length := by simp [Land,size];omega
  have c5 : q≤(Land R 4).length := by simp [Land,size];omega
  obtain ⟨clean,top⟩ := tidy (s.land hb g edge)
  have a : Core H b (Land R) :=
    ⟨play_valid (play_valid s.valid g) l,toMove_play_black (toMove_play_white s.turn 4) 2,
      fun h => nw (hasFour_play_other (by decide) h),clean,top,⟨q,c3,c5,cut⟩,
      by simpa [Land,size] using s.first,keep s.top ..⟩
  have p : Goals b (Land R) := by
    refine ⟨?_,?_,keep (s.right _ (by omega) (by omega)) ..,?_,?_⟩
    all_goals simp [Aim,Land,size];omega
  have low : LowRow b q (Land R) :=
    ⟨cut,c3,c5,keep (s.wall _ (by omega) (by omega)) ..,s.hit next,
      keep (s.right _ (by omega) (by omega)) ..⟩
  refine ⟨2,l,low_row hh (by omega) hi ev (by omega) a p low ?_ ?_ ?_ ?_ ?_⟩
  all_goals simp [size,Aim];omega

end Phase5.Slope.Lower
