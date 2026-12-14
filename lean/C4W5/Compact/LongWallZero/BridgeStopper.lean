import C4W5.Compact.LongWallZero.BridgeEdge
namespace Phase5.Slope.Bridge
open Connect4 (Player)
open Connect4.NarrowBoards C4W5
set_option maxHeartbeats 1800000
variable {a b d e u v m H : Nat} {R : B5} {i j : Fin 5}
open Grid (after)
open Relay
variable {q t : Nat}


def Stopper (H : Nat) (R : B5) :=
  H=12 ∨ Held R 1 13 ∨ Held R 2 12

lemma Stopper.next (u : Stopper H R) (i j) : Stopper H (after R i j) :=
  u.imp_right (fun h => h.imp (fun e => keep e ..) (fun e => keep e ..))

lemma blocked (hi : 12≤H) (s : Anchors 5 R) (u : Stopper H R)
    (h : Held R 1 10) (k : Held R 3 8) (d : (R 3).length=9)
    {y : Nat} (z : y=9 ∨ y=10) : LinesDead H R 3 (R 3).length 4 y := by
  intro e he i
  by_cases eq : i=3
  · subst i
    have sl : e=0 ∨ e=1 ∨ e= -1 := by simpa using he
    rcases z with rfl|rfl <;> rcases sl with rfl|rfl|rfl
    · exact ⟨0,.inl (by simpa using cell (s.wall 9 (by decide) rfl) (H:=H) (by omega))⟩
    · exact ⟨2,.inl (by simpa using cell k (H:=H) (by omega))⟩
    · exact ⟨2,.inr (.inl (by norm_num [Claimed,d]))⟩
    · exact ⟨0,.inl (by simpa using cell h (H:=H) (by omega))⟩
    · exact ⟨1,.inl (by simpa using cell (s.center 8 (by decide) rfl) (H:=H) (by omega))⟩
    · rcases u with rfl|a|a
      · exact ⟨0,.inr (.inr (by norm_num))⟩
      · by_cases b : 13<H
        · exact ⟨0,.inl (by simpa using cell a b)⟩
        · exact ⟨0,.inr (.inr (by norm_num;omega))⟩
      by_cases b : 12<H
      · exact ⟨1,.inl (by simpa using cell a b)⟩
      · exact ⟨1,.inr (.inr (by norm_num;omega))⟩
  exact ⟨3,.inr (.inr (by simp;omega))⟩

lemma last_claim (hh : H%2=0) (hi : 12≤H) (s : Rail H 5 10 R)
    (m : Thin 5 H R) (x : (R 3).length=8) (y : (R 4).length=9)
    (u : Stopper H R) (left : 6≤(R 0).length) (g : Legal H R 4)
    (nw : ¬HasFour H (play R 4 .white) .white) : Respond H R 4 := by
  have l : Legal H (play R 4 .white) 3 := by simp [Legal,play_len];omega
  let T := after R 4 3
  have f : Valid H T := play_valid (play_valid s.valid g) l
  have tm : toMove T=.white := toMove_play_black (toMove_play_white s.turn 4) 3
  have ok : ¬HasFour H T .white := fun h => nw (hasFour_play_other (by decide) h)
  have right := s.right 3 (.inr rfl)
  have z : Anchors 5 T := ⟨fun v h o => keep (s.wall v h o) ..,
    fun v h o => keep (s.center v h o) ..,keep right ..⟩
  have d : (T 3).length=9 := by simp [T,size,x]
  have e : (T 4).length=10 := by simp [T,size,y]
  have k : Held T 3 8 := by simp [T,after,Held,play_eq,play_ne,stone_append,x]
  have mask : ∀ c v, Exceptional T c v ∨ PotExc H T c v →
      Bottom c v ∨ (c=4 ∧ (v=9 ∨ v=10)) := by
    intro c v h
    have old (j r) (p : Exceptional R j r ∨ PotExc H R j r) :
        Bottom j r ∨ (j=4 ∧ (r=9 ∨ r=10)) := by
      exact (m j r p).imp_right (fun h => ⟨h.1,.inl (by omega)⟩)
    rcases h with p|p
    · rcases exceptional_play p with a|⟨_,_,bad,_⟩
      · rcases exceptional_play a with w|⟨rfl,r,_,low⟩
        · exact old _ _ (.inl w)
        · exact old _ _ (.inr ⟨r,g,low⟩)
      · contradiction
    by_cases c4 : c=4
    · subst c;exact .inr ⟨rfl,.inr (p.1.trans e)⟩
    by_cases c3 : c=3
    · subst c;exact False.elim (not_exc_top_black p)
    unfold PotExc T after at p
    rw [play_ne _ _ _ _ c3,play_ne _ _ _ _ c4] at p
    exact old _ _ (.inr p)
  refine ⟨3,l,?_⟩
  change Safe H T
  by_cases nb : HasFour H T .black
  · exact safeFor_of_blackFour ok nb
  refine claim_safe hh 3 tm ok nb f (by omega) ?_ ?_
  · intro c _
    rintro ⟨h,p,q,r⟩
    have v := mask c ((T c).length-1) (.inl ⟨p,.inr (by rwa [show (T c).length-1-1=(T c).length-2 by omega])⟩)
    have w := mask c ((T c).length-2) (.inl ⟨q,.inr (by rwa [show (T c).length-2-1=(T c).length-3 by omega])⟩)
    unfold Bottom at v w
    rcases fin5_cases c with rfl|rfl|rfl|rfl|rfl <;> omega
  intro c v p
  rcases mask c v p with (a|⟨rfl,rfl⟩|⟨rfl,rfl⟩)|⟨rfl,w⟩
  · intro j hj r
    obtain ⟨i,hr⟩ := Cap.bottom false c a.1 j hj r
    refine ⟨i,?_⟩
    rw [a.2]
    simp only [mul_one,Nat.cast_zero,zero_sub]
    dsimp only at hr
    rcases hr with h|h|h|h
    · right;right;omega
    · right;right;omega
    · right;right;omega
    exact .inl (blocker le_rfl hi z (keep (s.left 3 rfl (by omega)) ..) h)
  · exact even_site le_rfl hi z rfl (by decide)
  · exact third_site (by omega) (keep (s.left 5 rfl (by omega)) ..)
      (z.center 2 (by decide) rfl) (keep (s.right 1 (.inl rfl)) ..) z.right 3
  · exact blocked hi z (u.next 4 3) (keep s.top ..) k d w

end Phase5.Slope.Bridge
