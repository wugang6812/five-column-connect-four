import C4W5.Edge.ZeroCost

namespace Grand.Credit
open Connect4.NarrowBoards C4W5 Grand.Switch Grand.Kernel
set_option linter.deprecated false

theorem monotone {H b b' : Nat} {R : Board 5} (le : b≤b') (holds : CanWithCredit H b R) :
    CanWithCredit H b' R := by
  have grow (n : Nat) : ∀ R a z, a≤z → Holds H n a R → Holds H n z R := by
    induction n with
    | zero => intros; trivial
    | succ n ih =>
      rintro A a z less ⟨nw,win|full|playable⟩
      · exact ⟨nw,Or.inl win⟩
      · exact ⟨nw,Or.inr (Or.inl full)⟩
      · refine ⟨nw,Or.inr (Or.inr ?_)⟩
        intro c legal
        obtain ⟨safe,done|⟨e,le,won|⟨fee,cont⟩⟩⟩ := playable c legal
        · exact ⟨safe,Or.inl done⟩
        · exact ⟨safe,Or.inr ⟨e,le,Or.inl won⟩⟩
        · exact ⟨safe,Or.inr ⟨e,le,Or.inr ⟨by omega,ih _ _ _ (by omega) cont⟩⟩⟩
  exact fun n => grow n R b b' le (holds n)

theorem toSafe {H b : Nat} {R : Board 5} (tm : toMove R=.white) (holds : CanWithCredit H b R) : Safe H R := by
  have fromDepth (n : Nat) : ∀ A a d, n<d → toMove A=.white → Holds H d a A → SafeFor H .black n A := by
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro A a d depth turn atDepth
      cases d with
      | zero => omega
      | succ d =>
        obtain ⟨nw,win|full|replies⟩ := atDepth
        · exact safeFor_of_blackFour nw win n
        · cases n with
          | zero => exact nw
          | succ k => exact ⟨nw,Or.inr (Or.inl full)⟩
        · cases n with
          | zero => exact nw
          | succ k =>
            refine ⟨nw,Or.inr (Or.inr ?_)⟩
            have other : ¬toMove A=.black := by rw [turn]; decide
            rw [if_neg other,turn]
            intro c legal
            obtain ⟨white,rest⟩ := replies c legal
            cases k with
            | zero => exact white
            | succ k =>
              refine ⟨white,?_⟩
              rcases rest with done|⟨e,le,out⟩
              · exact Or.inr (Or.inl done)
              · refine Or.inr (Or.inr ?_)
                have black := toMove_play_white turn c
                rw [if_pos black,black]
                refine ⟨e,le,?_⟩
                rcases out with won|⟨_,cont⟩
                · exact safeFor_of_blackFour (fun hw => white (hasFour_play_other (by decide) hw)) won k
                · exact ih k (by omega) _ _ _ (by omega) (toMove_play_black black e) cont
  exact fun n => fromDepth n R b (n+1) (by omega) tm (holds (n+1))

theorem empty_of_credit {H b : Nat} (pos : 0<H) (c : Fin 5)
    (h : CanWithCredit H b (play (emptyBoard 5) c .black)) : CanAvoidLoss H .black (emptyBoard 5) := by
  apply first pos c (toSafe _ h)
  exact toMove_play_black (by decide +kernel) c

#print axioms monotone
#print axioms toSafe
#print axioms empty_of_credit
end Grand.Credit
