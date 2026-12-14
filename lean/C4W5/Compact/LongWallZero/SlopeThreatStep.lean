import C4W5.Compact.LongWallZero.SlopeThreat
namespace Phase5.Slope
open Connect4 (Player)
open Connect4.NarrowBoards C4W5
set_option maxHeartbeats 1800000
variable {a b d e u v m H : Nat} {R : B5} {i j : Fin 5}
open Grid (after)
open Relay

namespace Threat

structure State (H b : Nat) (R : B5) : Prop where
  valid : Valid H R
  turn : toMove R=.white
  now : ¬HasFour H R .white
  side : ((R 0).length=0 ∧ (R 3).length=7) ∨
    ((R 0).length=1 ∧ 8≤(R 3).length ∧ (R 3).length%2=0)
  mid : Twinned R
  even : (R 4).length%2=0
  z : Anchors b R
  low : Held R 3 4
  mark : Held R 3 5
  either : Held R 3 6 ∨ Held R 4 5
  right : ∀ y, y=7 ∨ y=9 → Aim R 4 y
  spots : ∀ c y, Exceptional R c y ∨ PotExc H R c y → Flag c y

lemma State.white (hb : 5≤b) (s : State H b R) (nb : ¬HasFour H R .black)
    (g : Legal H R i) : ¬HasFour H (play R i .white) .white := by
  obtain ⟨p,k,q⟩ : ∃ p : Bool, (p=true → Held R 3 6) ∧ (p=false → Held R 4 5) := by
    rcases s.either with h|h
    · exact ⟨true,fun _ => h,by simp⟩
    · exact ⟨false,by simp,fun _ => h⟩
  refine exclude (p:=p) hb ?_ ?_ (fun h => nb (hasFour_play_other (by decide) h))
  · intro c y h
    have len := stone_bound _ _ _ h
    have block : Held R c y → False := by
      intro z
      have z' : Held (play R i .white) c y := retained z i
      unfold Held at z';rw [z'] at h;contradiction
    rcases fin5_cases c with rfl|rfl|rfl|rfl|rfl <;> simp [Pale]
    · have := s.side;rw [play_len] at len;split at len <;> omega
    · intro ht;by_contra bad;exact block (s.z.wall _ (by omega) (by omega))
    · intro ht;by_contra bad;exact block (s.z.center _ (by omega) (by omega))
    · exact ⟨fun e => block (by rw [show y=4 by omega];exact s.low),fun t e => block (by rw [show y=6 by omega];exact k t)⟩
    · have u : y≠7 ∧ y≠9 := by
        have t := s.even
        by_contra bad
        have a := wAim (s.right y (by omega)) (i:=i) (by omega) len
        unfold Held at a;rw [a] at h;contradiction
      exact ⟨fun e => block (by rw [show y=3 by omega];exact s.z.right),by omega,by omega,
        fun t e => block (by rw [show y=5 by omega];exact q t)⟩
  · intro c y h
    rcases exceptional_play h with k|⟨rfl,r,_,lo⟩
    · exact s.spots c y (.inl k)
    · exact s.spots _ _ (.inr ⟨r,g,lo⟩)

lemma update (old : ∀ c y, Exceptional R c y ∨ PotExc H R c y → Flag c y)
    (g : Legal H R i)
    (extra : i≠j → (R i).length+1<H → Flag i ((R i).length+1)) :
    ∀ c y, Exceptional (after R i j) c y ∨ PotExc H (after R i j) c y → Flag c y := by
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

lemma State.step (s : State H b R) (g : Legal H R i) (l : Legal H (play R i .white) j)
    (nw : ¬HasFour H (play R i .white) .white)
    (sel : (i=j ∧ i≠0 ∧ (i=3 → (R 0).length=1)) ∨
      (Twins i j ∧ (R i).length+1=H) ∨
      ((R 0).length=0 ∧ ((i=0 ∧ j=3) ∨ (i=3 ∧ j=0)))) :
    State H b (after R i j) := by
  have side := s.side
  have t := s.even
  refine ⟨play_valid (play_valid s.valid g) l,toMove_play_black (toMove_play_white s.turn i) j,
    fun h => nw (hasFour_play_other (by decide) h),?_,?_,?_,s.z.next i j,
    keep s.low ..,keep s.mark ..,s.either.imp (fun x => keep x ..) (fun x => keep x ..),
    fun y h => aim (s.right y h) i j (by omega),update s.spots g ?_⟩
  · unfold Twins at sel;rw [size,size];split_ifs <;> omega
  · rcases sel with ⟨rfl,_⟩|⟨tw,_⟩|⟨_,⟨rfl,rfl⟩|⟨rfl,rfl⟩⟩
    · exact twin_next s.mid (.inl rfl)
    · exact twin_next s.mid (.inr (.inl tw))
    all_goals simpa [Twinned,size] using s.mid
  · unfold Twins at sel;rw [size];split_ifs <;> omega
  · intro ne ht
    rcases sel with ⟨eq,_⟩|⟨_,cap⟩|⟨_,⟨rfl,rfl⟩|⟨rfl,rfl⟩⟩ <;> unfold Flag <;> omega

end Threat
end Phase5.Slope
