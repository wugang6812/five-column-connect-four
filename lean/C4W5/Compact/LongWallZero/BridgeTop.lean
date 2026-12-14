import C4W5.Compact.LongWallZero.BridgeWin
import C4W5.Compact.LongWallZero.BridgeLow
namespace Phase5.Slope.Bridge
open Connect4 (Player)
open Connect4.NarrowBoards C4W5
set_option maxHeartbeats 1800000
variable {a b d e u v m H : Nat} {R : B5} {i j : Fin 5}
open Grid (after)
open Relay
variable {q t : Nat}


def Thin (b H : Nat) (R : B5) :=
  ∀ c y, Exceptional R c y ∨ PotExc H R c y → Bottom c y ∨ (c=4 ∧ y+1=2*b)

lemma Thin.next (s : Thin b H R) (g : Legal H R i) : Thin b H (after R i i) := by
  intro c y h
  rcases h with z|p
  · rcases exceptional_play z with z|⟨_,_,bad,_⟩
    · rcases exceptional_play z with k|⟨rfl,r,_,low⟩
      · exact s _ _ (.inl k)
      · exact s _ _ (.inr ⟨r,g,low⟩)
    · contradiction
  by_cases ci : c=i
  · subst c;exact False.elim (not_exc_top_black p)
  unfold PotExc after at p;rw [play_ne _ _ _ _ ci,play_ne _ _ _ _ ci] at p
  exact s _ _ (.inr p)

lemma strike (hb : 5≤b) (hi : 2*b+2≤H)
    (wall : ∀ y, y<2*b → y%2=1 → Held R 1 y)
    (cen : ∀ y, y≤2*b-2 → y%2=0 → Held R 2 y)
    (mk : ∀ y, 3≤y → y≤7 → y%2=1 → Aim R 3 y)
    (first : (R 0).length%2=0)
    (nw : ¬HasFour H (play R i .white) .white)
    (ne : i≠0) (small : (R 0).length≤4)
    (c4 : (R 0).length+4≤(R 3).length) : Respond H R i := by
  let y := (R 0).length
  have m : y≤4 ∧ y%2=0 := by unfold y;omega
  have l : Legal H (play R i .white) 0 := by rw [Legal,play_len,ite_eq_right (Ne.symm ne)];omega
  have a : Held (after R i 0) 0 y := by
    simp [Held,after,play_eq,play_ne _ _ _ _ (Ne.symm ne),stone_append,y]
  have z2 := keep (wall (y+1) (by omega) (by omega)) i 0
  have z3 := keep (cen (y+2) (by omega) (by omega)) i 0
  have z4 := keep (mk (y+3) (by omega) (by omega) (by omega) (by unfold y;omega)) i 0
  refine ⟨0,l,safeFor_of_blackFour (fun h => nw (hasFour_play_other (by decide) h))
    (.inr (.inr (.inl ⟨0,(y:Int),?_⟩)))⟩
  intro k
  fin_cases k
  · exact cell a (by omega)
  · simpa using cell z2 (H:=H) (by omega)
  · simpa using cell z3 (H:=H) (by omega)
  · simpa using cell z4 (H:=H) (by omega)

lemma to_four (hh : H%2=0) (hb : 5≤b) (hi : 2*b+2≤H) (s : Rail H b (2*b) R)
    (m : Thin b H R) (x : (R 3).length=8) (y : (R 4).length+1=2*b)
    (left : 6≤(R 0).length) (g : Legal H R 3)
    (nw : ¬HasFour H (play R 3 .white) .white) : Respond H R 3 := by
  have l : Legal H (play R 3 .white) 4 := by simp [Legal,play_len];omega
  let T := after R 3 4
  have f : Valid H T := play_valid (play_valid s.valid g) l
  have tm : toMove T=.white := toMove_play_black (toMove_play_white s.turn 3) 4
  have ok : ¬HasFour H T .white := fun h => nw (hasFour_play_other (by decide) h)
  have right := s.right 3 (.inr rfl)
  have z : Anchors b T := ⟨fun v h o => keep (s.wall v h o) ..,
    fun v h o => keep (s.center v h o) ..,keep right ..⟩
  have d : (T 3).length=9 := by simp [T,size,x]
  have mask : ∀ c v, Exceptional T c v ∨ PotExc H T c v →
      Bottom c v ∨ (c=3 ∧ v=9) := by
    intro c v h
    rcases h with p|p
    · left
      rcases exceptional_play p with z|⟨_,_,bad,_⟩
      · rcases exceptional_play z with a|⟨rfl,r,_,low⟩
        · rcases m _ _ (.inl a) with u|⟨rfl,eq⟩
          · exact u
          · have := stone_bound _ _ _ a.1;omega
        · exact (m _ _ (.inr ⟨r,g,low⟩)).resolve_right (by simp)
      · contradiction
    by_cases c4 : c=4
    · subst c;exact False.elim (not_exc_top_black p)
    by_cases c3 : c=3
    · subst c;exact .inr ⟨rfl,p.1.trans d⟩
    unfold PotExc T after at p
    rw [play_ne _ _ _ _ c4,play_ne _ _ _ _ c3] at p
    exact .inl ((m c v (.inr p)).resolve_right (by omega))
  refine ⟨4,l,?_⟩
  change Safe H T
  by_cases nb : HasFour H T .black
  · exact safeFor_of_blackFour ok nb
  refine claim_safe hh 3 tm ok nb f (by omega) ?_ ?_
  · intro c _
    rintro ⟨h,x,y,v⟩
    have k := mask c ((T c).length-1) (.inl ⟨x,.inr (by rwa [show (T c).length-1-1=(T c).length-2 by omega])⟩)
    unfold Bottom at k
    by_cases eq : c=3
    · subst c;omega
    · omega
  intro c v p
  rcases mask c v p with (a|⟨rfl,rfl⟩|⟨rfl,rfl⟩)|⟨rfl,rfl⟩
  · intro e he k
    obtain ⟨r,hr⟩ := Cap.bottom false c a.1 e he k
    refine ⟨r,?_⟩
    rw [a.2]
    simp only [mul_one,Nat.cast_zero,zero_sub]
    dsimp only at hr
    rcases hr with h|h|h|h
    · right;right;omega
    · right;right;omega
    · right;right;omega
    exact .inl (blocker hb hi z (keep (s.left 3 rfl (by omega)) ..) h)
  · exact even_site hb hi z rfl (by omega)
  · exact third_site (by omega) (keep (s.left 5 rfl (by omega)) ..)
      (z.center 2 (by omega) rfl) (keep (s.right 1 (.inl rfl)) ..) z.right 3
  · exact even_site hb hi z rfl (by omega)

end Phase5.Slope.Bridge
