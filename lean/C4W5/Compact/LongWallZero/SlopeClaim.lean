import C4W5.Compact.LongWallZero.SlopeEarly
namespace Phase5.Slope
open Connect4 (Player)
open Connect4.NarrowBoards C4W5
set_option maxHeartbeats 1800000
variable {a b d e u v m H : Nat} {R : B5} {i j : Fin 5}
open Grid (after)
open Relay

lemma even_site (_hb : 5≤b) (hi : 2*b+2≤H) (z : Anchors b R)
    {y : Nat} (odd : y%2=1) (le : y<2*b) :
    LinesDead H R 3 (R 3).length 3 y := by
  intro d hd k
  have sl : d=0 ∨ d=1 ∨ d= -1 := by simpa using hd
  have k23 : k=2 ∨ k=3 ∨ k.val≤1 := by omega
  rcases k23 with rfl|rfl|l
  · rcases sl with rfl|rfl|rfl
    · refine ⟨0,.inl ?_⟩
      simpa using cell (z.wall y le odd) (H:=H) (by omega)
    · refine ⟨1,.inl ?_⟩
      convert cell (z.center (y-1) (by omega) (by omega)) (H:=H) (by omega) using 2 <;> norm_num;omega
    · refine ⟨1,.inl ?_⟩
      convert cell (z.center (y+1) (by omega) (by omega)) (H:=H) (by omega) using 2 <;> norm_num;omega
  · rcases sl with rfl|rfl|rfl
    · refine ⟨1,.inl ?_⟩
      simpa using cell (z.wall y le odd) (H:=H) (by omega)
    · refine ⟨2,.inl ?_⟩
      convert cell (z.center (y-1) (by omega) (by omega)) (H:=H) (by omega) using 2 <;> norm_num;omega
    · refine ⟨2,.inl ?_⟩
      convert cell (z.center (y+1) (by omega) (by omega)) (H:=H) (by omega) using 2 <;> norm_num;omega
  · exact ⟨3,.inr (.inr (by simp;omega))⟩

lemma claim (hh : H%2=0) (hb : 5≤b) (hi : 2*b+2≤H)
    (v : Valid H R) (tm : toMove R=.white) (nw : ¬HasFour H R .white)
    (z : Anchors b R) (first : Held R 0 3)
    (small : (R 3).length≤7) (odd : (R 3).length%2=1)
    (spots : ∀ c y, Exceptional R c y ∨ PotExc H R c y →
      Spots b R c y ∨ (c=3 ∧ y=1)) : Safe H R := by
  by_cases win : HasFour H R .black
  · exact safeFor_of_blackFour nw win
  refine claim_safe hh 3 tm nw win v (by omega) ?_ ?_
  · intro c _
    rintro ⟨h,x,y,t⟩
    have l := spots c ((R c).length-1) (.inl ⟨x,.inr (by rwa [show (R c).length-1-1=(R c).length-2 by omega])⟩)
    have k := spots c ((R c).length-2) (.inl ⟨y,.inr (by rwa [show (R c).length-2-1=(R c).length-3 by omega])⟩)
    unfold Spots at l k
    by_cases eq : c=3
    · subst c;omega
    · omega
  · intro c y t
    rcases spots c y t with h|⟨rfl,rfl⟩
    · exact claim_lines hb hi z first small odd h
    · exact even_site hb hi z rfl (by omega)

lemma to_claim (hh : H%2=0) (hb : 5≤b) (hi : 2*b+2≤H)
    (s : Base H b m R) (mode : m=0 ∨ m=b) (nb : ¬HasFour H R .black)
    (ok : Guard m R 3) (g : Legal H R 3) (l : Legal H (play R 3 .white) 4)
    (left : 4≤(R 0).length) (right : Held R 4 3) (h4 : (R 3).length=6) :
    Safe H (after R 3 4) := by
  refine claim (R:=after R 3 4) hh hb hi (play_valid (play_valid s.valid g) l)
    (toMove_play_black (toMove_play_white s.turn 3) 4)
    (fun h => s.white (by omega) nb g ok (hasFour_play_other (by decide) h))
    ⟨fun y h o => keep (s.wall y h o) ..,fun y h o => keep (s.center y h o) ..,keep right ..⟩
    (keep (s.left (by omega)) ..) (by simp [size,h4]) (by simp [size,h4]) ?_
  intro c y k
  have small : ∀ c y, Exceptional R c y ∨ PotExc H R c y →
      Spots b (after R 3 4) c y ∨ (c=3 ∧ y=1) := by
    intro c y u
    have j := s.spots c y u
    change Spot m c y at j
    unfold Spot at j;unfold Spots;omega
  rcases k with p|p
  · rcases exceptional_play p with k|⟨_,_,bad,_⟩
    · rcases exceptional_play k with t|⟨rfl,r,_,lo⟩
      · exact small _ _ (.inl t)
      · exact small _ _ (.inr ⟨r,g,lo⟩)
    · contradiction
  by_cases side : c=4
  · subst c; exact False.elim (not_exc_top_black p)
  by_cases here : c=3
  · subst c; exact .inl (.inr (.inr ⟨rfl,p.1⟩))
  unfold PotExc after at p
  rw [play_ne _ _ _ _ side,play_ne _ _ _ _ here] at p
  exact small _ _ (.inr p)

end Phase5.Slope
