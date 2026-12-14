import C4W5.Compact.LongWallZero.SlopeFork
namespace Phase5.Slope
open Connect4 (Player)
open Connect4.NarrowBoards C4W5
set_option maxHeartbeats 1800000
variable {a b d e u v m H : Nat} {R : B5} {i j : Fin 5}
open Grid (after)
open Relay

theorem five (hh : H%2=0) (hb : 5≤b) (hi : 2*b+2≤H)
    {R : B5} (s : Base H b 0 R) (mid : Twinned R)
    (h4 : (R 3).length=5) (h5 : (R 4).length=4)
    (right : Held R 4 3) (low : Held R 3 4) : Safe H R := by
  by_cases nb : HasFour H R .black
  · exact safeFor_of_blackFour s.now nb
  have z : Seal R := .inr right
  have f := s.first
  refine safe_white_reply s.turn ⟨3,by unfold Legal;omega⟩ ?_
  intro i g
  have len : (R i).length<H := g
  have ok := pins0.guard z i
  by_cases p : Mid i
  · obtain ⟨j,l,a,t,_,r4,r5⟩ := settle hh hb s mid nb g ok p
    exact ⟨j,l,five hh hb hi (R:=after R i j) a t (by omega) (by omega)
      (keep right ..) (keep low ..)⟩
  have rr : i=0 ∨ i=3 ∨ i=4 := by
    unfold Mid at p
    rcases fin5_cases i with rfl|rfl|rfl|rfl|rfl <;> omega
  rcases rr with rfl|rfl|rfl
  · have l : Legal H (play R 0 .white) 0 := by rw [Legal,play_len_self];omega
    refine ⟨0,l,five hh hb hi (R:=after R 0 0) (s.step (by omega) nb g l ok
      (.inl ⟨rfl,rfl⟩)) (twin_next mid (.inl rfl)) ?_ ?_ (keep right ..) (keep low ..)⟩
    all_goals simp [size];omega
  · have l : Legal H (play R 3 .white) 3 := by rw [Legal,play_len_self];omega
    have p : Pins 3 (after R 3 3) := by
      refine ⟨fun _ => ?_,fun _ => keep low ..⟩
      unfold Held after;rw [play_eq,stone_append,play_len_self];simp [h4]
    refine ⟨3,l,(odd_four hh hb hi (R:=after R 3 3)
      (s.step (by omega) nb g l ok (.inl ⟨rfl,rfl⟩)) (z.next ..) p (twin_next mid (.inl rfl))
      ?_ ?_ (by omega) ?_).1⟩
    all_goals simp [Aim,size,h4,h5] <;> omega
  · have l : Legal H (play R 4 .white) 3 := by simp [Legal,play_len];omega
    refine ⟨3,l,six hh hb hi (R:=after R 4 3)
      (s.step (by omega) nb g l ok (.inr ⟨by decide,by decide,.inr ⟨rfl,rfl,by omega,by omega⟩⟩))
      (wing mid (.inr ⟨rfl,rfl⟩)) ?_ ?_ (keep right ..) (keep low ..) ?_⟩
    all_goals simp [Held,after,play_ne,play_eq,stone_append,h4,h5]
termination_by remaining H R
decreasing_by all_goals exact less s.valid g l

def Clear5 (R : B5) := ∀ t, t%2=1 → Aim R 4 t

theorem corner (hh : H%2=0) (hb : 5≤b) (hi : 2*b+2≤H)
    {R : B5} (s : Base H b 0 R) (mid : Twinned R)
    (h4 : (R 3).length=3) (h5 : (R 4).length%2=0) (lo : 2≤(R 4).length)
    (up : (R 4).length+2≤2*b)
    (y : Held R 3 2) (first : Clear R) (last : Clear5 R) : Safe H R := by
  by_cases nb : HasFour H R .black
  · exact safeFor_of_blackFour s.now nb
  have z : Seal R := .inl y
  have f := s.first
  refine safe_white_reply s.turn ⟨3,by unfold Legal;omega⟩ ?_
  intro i g
  have len : (R i).length<H := g
  have ok := pins0.guard z i
  by_cases p : Mid i
  · obtain ⟨j,l,a,t,_,r4,r5⟩ := settle hh hb s mid nb g ok p
    refine ⟨j,l,corner hh hb hi (R:=after R i j) a t (by omega) (by omega) (by omega)
      (by omega) (keep y ..) (first.next f i j) (fun u k => aim (last u k) i j (by omega))⟩
  have rr : i=0 ∨ i=3 ∨ i=4 := by
    unfold Mid at p
    rcases fin5_cases i with rfl|rfl|rfl|rfl|rfl <;> omega
  by_cases advance : i=3
  · subst i
    by_cases tall : 6≤(R 4).length
    · obtain ⟨l,w⟩ := flank hh hb hi s z mid (.inr h4)
        h5 up first (fun a h => last a (by omega) (by omega)) (s.white (by omega) nb g ok)
      exact ⟨4,l,w.1⟩
    have l : Legal H (play R 3 .white) 3 := by rw [Legal,play_len_self];omega
    have a := s.step (by omega) nb g l ok (.inl ⟨rfl,rfl⟩)
    have mark : Held (after R 3 3) 3 4 := by unfold Held after;rw [play_eq,stone_append,play_len_self];simp [h4]
    by_cases small : (R 4).length=2
    · have p : Pins 2 (after R 3 3) := ⟨fun _ => mark,fun _ => keep y ..⟩
      refine ⟨3,l,(odd_four hh hb hi (R:=after R 3 3) a (z.next ..) p (twin_next mid (.inl rfl))
        ?_ ?_ (by omega) ?_).1⟩
      all_goals simp [Aim,size,h4,small] <;> omega
    refine ⟨3,l,five hh hb hi (R:=after R 3 3) a (twin_next mid (.inl rfl))
      ?_ ?_ (keep (last 3 rfl (by omega)) ..) mark⟩
    all_goals simp [size];omega
  by_cases edge : i=4 ∧ (R 0).length=0 ∧ (R 4).length=2 ∧ Held R 3 1
  · obtain ⟨rfl,eq,sm,held⟩ := edge
    have l : Legal H (play R 4 .white) 3 := by simp [Legal,play_len];omega
    refine ⟨3,l,fork hb hi (R:=after R 4 3)
      (s.step (by omega) nb g l ok (.inr ⟨by decide,by decide,.inr ⟨rfl,rfl,by omega,by omega⟩⟩))
      ?_ ?_ ?_ (keep held ..) (keep y ..) ?_⟩
    all_goals simp [Held,after,play_ne,play_eq,stone_append,h4,sm,eq]
  by_cases top : i=4 ∧ (R 4).length+2=2*b
  · obtain ⟨rfl,eq⟩ := top
    have l : Legal H (play R 4 .white) 3 := by simp [Legal,play_len];omega
    have next : Twinned (after R 4 3) := wing mid (.inr ⟨rfl,rfl⟩)
    refine ⟨3,l,late hh hb hi (R:=after R 4 3)
      (s.step (by omega) nb g l ok (.inr ⟨by decide,by decide,.inr ⟨rfl,rfl,eq,le_rfl⟩⟩))
      (keep (last 3 rfl (by omega)) ..) next
      ?_ ?_ ?_ ?_ ?_⟩
    · simp [size,h4]
    · simp [size];omega
    · simp [size,h4]
    · intro t k
      apply aimB;simp [Aim,play_len,h4];omega
    · simp [Aim,size];omega
  have l : Legal H (play R i .white) i := by
    rw [Legal,play_len_self];rcases rr with rfl|rfl|rfl <;> omega
  refine ⟨i,l,corner hh hb hi (R:=after R i i)
    (s.step (by omega) nb g l ok (.inl ⟨rfl,rfl⟩)) (twin_next mid (.inl rfl))
    ?_ ?_ ?_ ?_ (keep y ..) (first.next f i i) (fun t k => aim (last t k) i i (by omega))⟩
  · rw [size,ite_eq_right (Ne.symm advance)];omega
  · rw [size];split <;> omega
  · rw [size];split <;> omega
  · rw [size];split <;> omega
termination_by remaining H R
decreasing_by all_goals exact less s.valid g l

end Phase5.Slope
