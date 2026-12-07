import C4W5.Edge.ZeroCost

/- The geometry of this step follows C4W5.Theory.ZoneL.zone_step2 from
   five-column-connect-four v1.2.0 (MIT; see LICENSE.reference.txt).
   The successor relation is indexed by actual credit left on the real board. -/
namespace Grand.Credit
open C4W5 Connect4.NarrowBoards Grand.Switch
open Connect4 (Player)
set_option linter.deprecated false
set_option maxHeartbeats 2000000

def PaidCol (K b : Nat) (J : Nat → Board 5 → (Fin 5 → Lab) → Prop)
    (L : Board 5) (l : Fin 5 → Lab) (c : Fin 5) : Prop :=
  (l c=.low → (L c).length<K → ¬HasFour K (play L c .white) .white ∧
    (BlackWin K (play L c .white) l ∨ ∃ e, (e=c ∨ (L c).length+5≤K) ∧
      (if e=c then 0 else 1)≤b ∧ BlackOut K (J (b-(if e=c then 0 else 1))) (play L c .white) l e)) ∧
  (l c=.low → (L c).length=K → J b L (Function.update l c .dead)) ∧
  (l c=.odd → (∀ d, Function.update l c .dead d=.dead) ∨ BlackWin K L (Function.update l c .dead) ∨
    ∃ e, BlackOut K (J b) L (Function.update l c .dead) e)

theorem zoneStep {K H : Nat} (hK : K % 2 = 0) (hH : H % 2 = 0) (hKH : K + 2 ≤ H)
    {I : Board 5 → (Fin 5 → Lab) → Prop} {J : Nat → Board 5 → (Fin 5 → Lab) → Prop} {b : Nat}
    (hIJ : ∀ L ℓ, I L ℓ → J b L ℓ) (hI : ∀ L ℓ, I L ℓ → ∀ c, PaidCol K b J L ℓ c)
    {R : Board 5} (inv : ZInv K H I R) (c : Fin 5) (hc : Legal H R c) :
    ¬ HasFour H (play R c .white) .white ∧
    (BoardFull H (play R c .white) ∨ ∃ e, Legal H (play R c .white) e ∧
      (HasFour H (play (play R c .white) e .black) .black ∨
        charge H (play R c .white) c e≤b ∧ ZInv K H (J (b-charge H (play R c .white) c e)) (play (play R c .white) e .black))) := by
  have hcl : (R c).length < H := hc
  have hE1 : DiscE K (play R c .white) := discE_play_white inv.dE c (inv.dT c) hc
  have hnb1 : ¬ HasFour H (play R c .white) .black := fun hf => inv.nb (hasFour_play_other (by decide) hf)
  have hv1 : Valid H (play R c .white) := play_valid inv.valid hc
  have nwOf : ¬ HasFour K (trunc K (play R c .white)) .white → ¬ HasFour H (play R c .white) .white :=
    fun hnt hf => hnt (whiteFour_low (by omega) hE1 hnb1 hf)
  have hTne : ∀ d, d ≠ c → TCol K H (play R c .white) d := fun d hd => (tcol_play_ne .white hd).mpr (inv.dT d)
  have mk : ∀ e, ¬ HasFour H (play R c .white) .white → Legal H (play R c .white) e →
      (∀ d, d ≠ e → TCol K H (play R c .white) d) →
      charge H (play R c .white) c e≤b →
      (J (b-charge H (play R c .white) c e) (trunc K (play (play R c .white) e .black)) (labs H K (play (play R c .white) e .black)) ∨
        ∀ d : Fin 5, K < (play (play R c .white) e .black d).length) →
      HasFour H (play (play R c .white) e .black) .black ∨ charge H (play R c .white) c e≤b ∧ ZInv K H (J (b-charge H (play R c .white) c e)) (play (play R c .white) e .black) := by
    intro e hnw1 he hT fee habs
    by_cases hb : HasFour H (play (play R c .white) e .black) .black
    · exact Or.inl hb
    · right
      refine ⟨fee,?_⟩
      exact
        { tm := toMove_play_black (toMove_play_white inv.tm c) e
          nw := fun hf => hnw1 (hasFour_play_other (by decide) hf)
          nb := hb
          dE := discE_play_black hE1 e
          dT := fun d => by
            by_cases hd : d = e
            · subst hd; exact tcol_play_self_black K H _ d
            · exact (tcol_play_ne .black hd).mpr (hT d hd)
          valid := play_valid hv1 he
          abs := habs }
  have tail : (R c).length+1=H → ¬ HasFour H (play R c .white) .white → (∀ d, TCol K H (play R c .white) d) →
      (∀ d : Fin 5, K < (play R c .white d).length) →
      BoardFull H (play R c .white) ∨ ∃ e, Legal H (play R c .white) e ∧
        (HasFour H (play (play R c .white) e .black) .black ∨
          charge H (play R c .white) c e≤b ∧ ZInv K H (J (b-charge H (play R c .white) c e)) (play (play R c .white) e .black)) := by
    intro cap hnw1 hT hhigh
    by_cases hfull : BoardFull H (play R c .white)
    · exact Or.inl hfull
    · obtain ⟨d, hd⟩ := exists_legal hv1 hfull
      exact Or.inr ⟨d, hd, mk d hnw1 hd (fun d' _ => hT d') (by simp [charge,play_len_self,cap]) (Or.inr fun d' =>
        lt_of_lt_of_le (hhigh d') (play_len_ge _ _ _ _))⟩
  by_cases hlow : (R c).length < K
  · rcases inv.abs with hI0 | hhigh
    swap
    · have := hhigh c; omega
    have hlab : labs H K R c = .low := by simp only [labs, labOf]; rw [if_pos (by omega)]
    obtain ⟨hnf, hrest⟩ := (hI _ _ hI0 c).1 hlab (by rw [trunc_length]; omega)
    rw [← trunc_play_low _ hlow] at hnf hrest
    have hlabs1 : labs H K (play R c .white) = labs H K R := by
      rw [labs_play]
      have : labOf H K (R c ++ [.white]) = labs H K R c := by
        rw [hlab]; unfold labOf; rw [if_pos (by simp; omega)]
      rw [this, Function.update_eq_self]
    rw [← hlabs1] at hrest
    have hnw1 := nwOf hnf
    refine ⟨hnw1, Or.inr ?_⟩
    rcases hrest with hwin | ⟨e, hmust,paid,hout⟩
    · obtain ⟨e, he, hf⟩ := blackWin_real hKH hwin
      exact ⟨e, he, Or.inl hf⟩
    · have fee : charge H (play R c .white) c e = (if e=c then 0 else 1) := by
        have room : (play R c .white c).length < H := by rw [play_len_self]; omega
        simp [charge,room]
      rw [←fee] at paid hout
      obtain ⟨he, hI2⟩ := blackOut_real hK hH hKH hout
      refine ⟨e, he, mk e hnw1 he (fun d hd => ?_) paid (Or.inl hI2)⟩
      by_cases hdc : d = c
      · subst hdc
        have : (R d).length + 5 ≤ K := by
          rcases hmust with h | h
          · exact absurd h.symm hd
          · rw [trunc_length] at h; omega
        intro _ _; rw [play_len_self]; omega
      · exact hTne d hdc
  · have hnt : ¬ HasFour K (trunc K (play R c .white)) .white := by
      rw [trunc_play_high _ (by omega)]
      exact fun hf => inv.nw (hasFour_of_trunc (by omega) hf)
    have hnw1 := nwOf hnt
    refine ⟨hnw1, ?_⟩
    have htr1 : trunc K (play R c .white) = trunc K R := trunc_play_high _ (by omega)
    by_cases hcap : (R c).length + 1 = H
    · have hT1 : ∀ d, TCol K H (play R c .white) d := fun d => by
        by_cases hd : d = c
        · subst hd; intro hlt; rw [play_len_self] at hlt; omega
        · exact hTne d hd
      rcases inv.abs with hI0 | hhigh
      · have hlab : labs H K R c = .odd := by
          simp only [labs, labOf]; rw [if_neg (by omega), if_pos (by omega)]
        have hlabs1 : labs H K (play R c .white) = Function.update (labs H K R) c .dead := by
          rw [labs_play]
          have : labOf H K (R c ++ [.white]) = .dead := by
            unfold labOf; rw [if_neg (by simp; omega), if_neg (by simp; omega)]
          rw [this]
        have hcert := (hI _ _ hI0 c).2.2 hlab
        rw [← hlabs1, ← htr1] at hcert
        rcases hcert with hall | hwin | ⟨e, hout⟩
        · exact tail hcap hnw1 hT1 (fun d => labOf_dead (hall d))
        · obtain ⟨e, he, hf⟩ := blackWin_real hKH hwin
          exact Or.inr ⟨e, he, Or.inl hf⟩
        · obtain ⟨he, hI2⟩ := blackOut_real hK hH hKH hout
          exact Or.inr ⟨e, he, mk e hnw1 he (fun d _ => hT1 d) (by simp [charge,play_len_self,hcap])
            (Or.inl (by simpa [charge,play_len_self,hcap] using hI2))⟩
      · exact tail hcap hnw1 hT1 (fun d => lt_of_lt_of_le (hhigh d) (play_len_ge _ _ _ _))
    · have he : Legal H (play R c .white) c := by unfold Legal; rw [play_len_self]; omega
      refine Or.inr ⟨c, he, mk c hnw1 he (fun d hd => hTne d hd) (by simp [charge]) ?_⟩
      simp only [charge,eq_self,true_or,ite_true,Nat.sub_zero]
      rcases inv.abs with hI0 | hhigh
      · left
        have htr2 : trunc K (play (play R c .white) c .black) = trunc K R := by
          rw [trunc_play_high _ (by rw [play_len_self]; omega), htr1]
        have hlabs2 : labs H K (play (play R c .white) c .black) =
            Function.update (labs H K R) c (labOf H K (play R c .white c ++ [.black])) := by
          rw [labs_play, labs_play, Function.update_idem]
        rw [htr2, hlabs2]
        have hlen2 : (play R c .white c ++ [Player.black]).length = (R c).length + 2 := by
          rw [play_eq]; simp
        by_cases hKc : (R c).length = K
        · have hlab : labs H K R c = .low := by simp only [labs, labOf]; rw [if_pos (by omega)]
          have : labOf H K (play R c .white c ++ [.black]) = .dead := by
            unfold labOf; rw [hlen2, if_neg (by omega), if_neg (by omega)]
          rw [this]
          exact (hI _ _ hI0 c).2.1 hlab (by rw [trunc_length]; omega)
        · have : labOf H K (play R c .white c ++ [.black]) = labs H K R c := by
            have hpar : (H - ((R c).length + 2)) % 2 = (H - (R c).length) % 2 := by omega
            simp only [labs, labOf]
            rw [hlen2, if_neg (show ¬ (R c).length + 2 ≤ K by omega),
              if_neg (show ¬ (R c).length ≤ K by omega), hpar]
          rw [this, Function.update_eq_self]; exact hIJ _ _ hI0
      · exact Or.inr fun d => lt_of_lt_of_le (lt_of_lt_of_le (hhigh d) (play_len_ge _ _ _ _)) (play_len_ge _ _ _ _)

#print axioms zoneStep
end Grand.Credit
