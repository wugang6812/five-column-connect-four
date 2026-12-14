import C4W5.Compact.LongWallZero.SlopeOdd
namespace Phase5.Slope
open Connect4 (Player)
open Connect4.NarrowBoards C4W5
set_option maxHeartbeats 1800000
variable {a b d e u v m H : Nat} {R : B5} {i j : Fin 5}
open Grid (after)
open Relay

lemma gap_white (hb : 5≤b) (s : Base H b m R) (z : Seal R)
    (nb : ¬HasFour H R .black) (g : Legal H R i)
    (edge : (R 4).length+1=2*m) (skip : i≠4) :
    ¬HasFour H (play R i .white) .white := by
  have ev := s.first
  refine stop (by omega : 3≤b) (Nat.zero_le b) (mask_of (wAim s.left (by omega))
    (fun y r o => retained (s.wall y r o) i)
    (fun y r o => retained (s.center y r o) i) (m:=0) (by unfold Lock;omega))
    (z.white i) ?_ (fun h => nb (hasFour_play_other (by decide) h))
  intro c y t
  have old : Exceptional R c y ∨ PotExc H R c y := by
    rcases exceptional_play t with k|⟨rfl,r,_,low⟩
    · exact .inl k
    · exact .inr ⟨r,g,low⟩
  have u : Spot m c y := s.spots c y old
  have h := stone_bound _ _ _ t.1
  rw [play_len] at h
  left;unfold Spot at *
  by_cases eq : c=4
  · subst c;rw [ite_eq_right (Ne.symm skip)] at h;omega
  omega

lemma six_claim (hh : H%2=0) (hb : 5≤b) (hi : 2*b+2≤H)
    (v : Valid H R) (tm : toMove R=.white) (nw : ¬HasFour H R .white)
    (z : Anchors b R) (first : Held R 0 3)
    (ht : (R 3).length=7) (end5 : (R 4).length=6) (low : Held R 3 4)
    (spots : ∀ c y, Exceptional R c y ∨ PotExc H R c y →
      Spot 0 c y ∨ (c=3 ∧ y=7) ∨ (c=4 ∧ (y=5 ∨ y=6) ∧ Held R 3 6)) : Safe H R := by
  by_cases win : HasFour H R .black
  · exact safeFor_of_blackFour nw win
  refine claim_safe hh 3 tm nw win v (by omega) ?_ ?_
  · intro c _
    rintro ⟨h,x,y,t⟩
    have l := spots c ((R c).length-1) (.inl ⟨x,.inr (by rwa [show (R c).length-1-1=(R c).length-2 by omega])⟩)
    have k := spots c ((R c).length-2) (.inl ⟨y,.inr (by rwa [show (R c).length-2-1=(R c).length-3 by omega])⟩)
    unfold Spot at l k
    by_cases eq : c=3
    · subst c;omega
    · by_cases eq5 : c=4
      · subst c;omega
      omega
  intro c y t
  rcases spots c y t with (h|⟨rfl,rfl⟩|bad)|⟨rfl,rfl⟩|⟨rfl,rfl|rfl,high⟩
  · exact claim_lines hb hi z first ht.le (by omega) (.inl h)
  · exact even_site hb hi z rfl (by omega)
  · omega
  · exact even_site hb hi z rfl (by omega)
  rotate_left
  ·
    intro d hd k
    have sl : d=0 ∨ d=1 ∨ d= -1 := by simpa using hd
    by_cases eq : k=3
    · subst k
      rcases sl with rfl|rfl|rfl
      · exact ⟨1,.inl (by simpa using cell (z.center 6 (by omega) rfl) (H:=H) (by omega))⟩
      · exact ⟨0,.inl (by simpa using cell (z.wall 3 (by omega) rfl) (H:=H) (by omega))⟩
      · exact ⟨0,.inl (by simpa using cell (z.wall 9 (by omega) rfl) (H:=H) (by omega))⟩
    exact ⟨3,.inr (.inr (by simp;omega))⟩
  intro d hd k
  have sl : d=0 ∨ d=1 ∨ d= -1 := by simpa using hd
  by_cases eq : k=3
  · subst k
    rcases sl with rfl|rfl|rfl
    · exact ⟨0,.inl (by simpa using cell (z.wall 5 (by omega) rfl) (H:=H) (by omega))⟩
    · exact ⟨2,.inl (by simpa using cell low (H:=H) (by omega))⟩
    · exact ⟨2,.inl (by simpa using cell high (H:=H) (by omega))⟩
  exact ⟨3,.inr (.inr (by simp;omega))⟩

lemma last_swap (hh : H%2=0) (hb : 5≤b) (hi : 2*b+2≤H) (s : Base H b 3 R)
    (h4 : (R 3).length=6) (h5 : (R 4).length=5) (left : 4≤(R 0).length)
    (right : Held R 4 3) (low : Held R 3 4)
    (g : Legal H R i) (sel : (i=3 ∧ j=4) ∨ (i=4 ∧ j=3))
    (nw : ¬HasFour H (play R i .white) .white) :
    Respond H R i := by
  have l : Legal H (play R i .white) j := by
    rcases sel with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> simp [Legal,play_len] <;> omega
  refine ⟨j,l,six_claim (R:=after R i j) hh hb hi (play_valid (play_valid s.valid g) l)
    (toMove_play_black (toMove_play_white s.turn i) j)
    (fun h => nw (hasFour_play_other (by decide) h))
    ⟨fun y h o => keep (s.wall y h o) ..,fun y h o => keep (s.center y h o) ..,keep right ..⟩
    (keep (s.left (by omega)) ..) ?_ ?_ (keep low ..) ?_⟩
  · rcases sel with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> simp [size,h4]
  · rcases sel with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> simp [size,h5]
  intro c y k
  have q : Spot 3 c y ∨ (c=i ∧ y=(after R i j c).length) := by
    rcases k with p|p
    · rcases exceptional_play p with k|⟨_,_,bad,_⟩
      · rcases exceptional_play k with t|⟨rfl,r,_,ll⟩
        · exact .inl (s.spots _ _ (.inl t))
        · exact .inl (s.spots _ _ (.inr ⟨r,g,ll⟩))
      · contradiction
    by_cases side : c=j
    · subst c; exact False.elim (not_exc_top_black p)
    by_cases here : c=i
    · exact .inr ⟨here,p.1⟩
    unfold PotExc after at p
    rw [play_ne _ _ _ _ side,play_ne _ _ _ _ here] at p
    exact .inl (s.spots _ _ (.inr p))
  rcases sel with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · by_cases side : c=4
    · subst c
      have hh : Held (after R 3 4) 4 5 := by simp [Held,after,play_eq,play_ne,stone_append,h5]
      rcases k with t|t
      · have eq : y≠5 := by rintro rfl;have := t.1;unfold Held at hh;rw [hh] at this;contradiction
        unfold Spot at q ⊢;omega
      · exact False.elim (not_exc_top_black t)
    by_cases eq : c=3
    · subst c;simp [size,h4] at q;unfold Spot at *;omega
    unfold Spot at *;omega
  · have hh : Held (after R 4 3) 3 6 := by simp [Held,after,play_eq,play_ne,stone_append,h4]
    by_cases side : c=4
    · subst c
      simp [size,h5] at q
      by_cases e : y=5 ∨ y=6
      · exact .inr (.inr ⟨rfl,e,hh⟩)
      left;unfold Spot at *;omega
    unfold Spot at *;omega

end Phase5.Slope
