import C4W5.Compact.LongWallZero.CrownRow
import C4W5.Compact.LongWallZero.CappedClaim
namespace Phase5.Relay
open Connect4 (Player)
open Connect4.NarrowBoards C4W5
set_option maxHeartbeats 1250000
variable {b H : Nat} {R : B5} {i j : Fin 5}
open Grid (after)

structure Anchors (b : Nat) (R : B5) : Prop where
  wall : ∀ y, y<2*b → y%2=1 → Held R 1 y
  center : ∀ y, y≤2*b → y%2=0 → Held R 2 y
  right : Held R 4 3

lemma Anchors.next (s : Anchors b R) (i j) : Anchors b (after R i j) :=
  ⟨fun y h o => keep (s.wall y h o) i j,fun y h o => keep (s.center y h o) i j,
   keep s.right i j⟩

def Spots (b : Nat) (R : B5) (i : Fin 5) (y : Nat) : Prop :=
  (i≠2 ∧ y=0) ∨ (i=4 ∧ y+1=2*b) ∨ (i=3 ∧ y=(R 3).length)

lemma blocker (hb : 5≤b) (hi : 2*b+2≤H) (s : Anchors b R) (first : Held R 0 3)
    {x y : Int} (h : Cap.Guard false x y) : cellAtInt H R x y = some .black := by
  rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl|rfl⟩|⟨bad,_⟩|⟨_,rfl,rfl⟩
  · exact cell first (by omega)
  · exact cell (s.wall 1 (by omega) rfl) (by omega)
  · exact cell (s.center 0 (by omega) rfl) (by omega)
  · exact cell (s.center 2 (by omega) rfl) (by omega)
  · contradiction
  · exact cell s.right (by omega)

lemma claim_lines (hb : 5≤b) (hi : 2*b+2≤H) (s : Anchors b R) (first : Held R 0 3)
    (small : (R 3).length≤7) (odd : (R 3).length%2=1) {y : Nat} (z : Spots b R i y) :
    LinesDead H R 3 (R 3).length i y := by
  intro d hd k
  have sl : d=0 ∨ d=1 ∨ d= -1 := by simpa using hd
  rcases z with ⟨ne,rfl⟩|⟨rfl,top⟩|⟨rfl,rfl⟩
  · obtain ⟨l,hl⟩ := Cap.bottom false i ne d hd k
    refine ⟨l,?_⟩
    simp only [mul_one,Nat.cast_zero,zero_sub]
    dsimp only at hl
    rcases hl with x|x|y|s'
    · right; right; omega
    · right; right; omega
    · right; right; omega
    exact .inl (blocker hb hi s first s')
  · by_cases eq : k=3
    · subst k
      rcases sl with rfl|rfl|rfl
      · refine ⟨0,.inl ?_⟩
        simpa using cell (s.wall y (by omega) (by omega)) (H:=H) (by omega)
      · refine ⟨2,.inr (.inl ?_)⟩; norm_num [Claimed]; omega
      · refine ⟨2,.inr (.inl ?_)⟩; norm_num [Claimed]; omega
    · exact ⟨3,.inr (.inr (by simp;omega))⟩
  · have k23 : k=2 ∨ k=3 ∨ k.val≤1 := by omega
    rcases k23 with rfl|rfl|l
    · rcases sl with rfl|rfl|rfl
      · refine ⟨0,.inl ?_⟩
        simpa using cell (s.wall (R 3).length (by omega) odd) (H:=H) (by omega)
      · refine ⟨1,.inl ?_⟩
        convert cell (s.center ((R 3).length-1) (by omega) (by omega)) (H:=H) (by omega) using 2 <;> norm_num; omega
      · refine ⟨1,.inl ?_⟩
        convert cell (s.center ((R 3).length+1) (by omega) (by omega)) (H:=H) (by omega) using 2 <;> norm_num; omega
    · rcases sl with rfl|rfl|rfl
      · refine ⟨1,.inl ?_⟩
        simpa using cell (s.wall (R 3).length (by omega) odd) (H:=H) (by omega)
      · refine ⟨2,.inl ?_⟩
        convert cell (s.center ((R 3).length-1) (by omega) (by omega)) (H:=H) (by omega) using 2 <;> norm_num; omega
      · refine ⟨2,.inl ?_⟩
        convert cell (s.center ((R 3).length+1) (by omega) (by omega)) (H:=H) (by omega) using 2 <;> norm_num; omega
    · exact ⟨3,.inr (.inr (by simp;omega))⟩

end Phase5.Relay
