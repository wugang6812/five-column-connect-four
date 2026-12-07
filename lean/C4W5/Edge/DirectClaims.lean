import C4W5.Theory.ZoneL
import C4W5.Cert.ClaimBits
import C4W5.Cert.ZoneC

/- Five public zone roots by a direct root claim, with no strategy bank. -/
namespace Grand.Direct
open Connect4 (Player opponent)
open Connect4.NarrowBoards C4W5

def goodTrace (K : Nat) (ms : List (Fin 5)) : Bool :=
  match Pos.run K Pos.empty .black ms with
  | none => false
  | some p => p.total % 2 == 1 && p.discB K && ClaimBits.fast K p

theorem goodTrace_sound {K H : Nat} (he : H % 2 = 0) (hKH : K ≤ H)
    (ms : List (Fin 5)) (ok : goodTrace K ms = true) :
    Safe H (playList (emptyBoard 5) .black ms) := by
  unfold goodTrace at ok
  split at ok
  · cases ok
  next p hr =>
    simp only [Bool.and_eq_true, beq_iff_eq] at ok
    obtain ⟨⟨ho,hd⟩,hc⟩ := ok
    obtain ⟨eq, nw, nb, wf⟩ := root_of_run' hr
    rw [← eq]
    have hw := Pos.WF_mono wf hKH
    obtain ⟨hE,hT⟩ := Pos.discB_sound (H := H) wf hd
    obtain ⟨q,hq⟩ := claimB_sound (ClaimBits.fast_sound hc)
    have tr : trunc K p.toBoard = p.toBoard := by
      funext c
      exact List.take_of_length_le (by rw [Pos.height]; exact (wf c.val).2)
    have lower : ∀ col, HasFour H p.toBoard col → HasFour K p.toBoard col :=
      fun col h => (hasFourF_iff wf col).mp ((hasFourF_iff hw col).mpr h)
    apply zone_leaf_safe he hKH (q := q)
    · unfold toMove
      rw [Pos.totalStones_eq, if_neg (by omega)]
    · exact fun h => nw (lower _ h)
    · exact fun h => nb (lower _ h)
    · intro c; rw [Pos.height]; exact (hw c.val).2
    · exact hE
    · exact hT
    · rwa [tr]

def roots : Fin 5 → List (Fin 5)
  | 0 => [2,2,2,1,1,3,1]
  | 1 => [2,2,2,1,1,0,3]
  | 2 => [2,2,2,1,1,4,3]
  | 3 => [2,2,2,1,1,1,1,0,3]
  | _ => [2,2,2,1,1,1,1,4,3]

set_option maxRecDepth 100000 in
theorem checked : ∀ i, goodTrace 6 (roots i) = true := by decide +kernel

theorem five_roots {H : Nat} (he : H % 2 = 0) (hH : 6 ≤ H) (i : Fin 5) :
    Safe H (playList (emptyBoard 5) .black (roots i)) :=
  goodTrace_sound he hH _ (checked i)

#print axioms five_roots
end Grand.Direct

namespace C4W5.Edge.Direct
open Connect4.NarrowBoards
theorem Z8_G1.safe (H : Nat) (he : H % 2 = 0) (h : 8+2 ≤ H) :
    Safe H (playList (emptyBoard 5) .black [2,2,2,1,1,3,1]) :=
  Grand.Direct.five_roots he (by omega) 0
theorem Z8_side11.safe (H : Nat) (he : H % 2 = 0) (h : 8+2 ≤ H) :
    Safe H (playList (emptyBoard 5) .black [2,2,2,1,1,0,3]) :=
  Grand.Direct.five_roots he (by omega) 1
theorem Z8_side15.safe (H : Nat) (he : H % 2 = 0) (h : 8+2 ≤ H) :
    Safe H (playList (emptyBoard 5) .black [2,2,2,1,1,4,3]) :=
  Grand.Direct.five_roots he (by omega) 2
theorem Z8_side21.safe (H : Nat) (he : H % 2 = 0) (h : 8+2 ≤ H) :
    Safe H (playList (emptyBoard 5) .black [2,2,2,1,1,1,1,0,3]) :=
  Grand.Direct.five_roots he (by omega) 3
theorem Z8_side25.safe (H : Nat) (he : H % 2 = 0) (h : 8+2 ≤ H) :
    Safe H (playList (emptyBoard 5) .black [2,2,2,1,1,1,1,4,3]) :=
  Grand.Direct.five_roots he (by omega) 4
#print axioms Z8_G1.safe
#print axioms Z8_side25.safe
end C4W5.Edge.Direct
