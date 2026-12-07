import C4W5.Edge.CreditValue
import C4W5.Edge.CreditReceipt
import C4W5.Edge.SwitchReceipt

namespace Grand.Optimal
open Connect4.NarrowBoards C4W5 Grand.Switch Grand.Credit

def Uniform (b : Nat) : Prop := ∀ m, 1≤m → ∃ c : Fin 5, CanWithCredit (2*m) b (play (emptyBoard 5) c .black)

theorem uniform_iff (b : Nat) : Uniform b ↔ 5≤b := by
  constructor
  · intro h
    obtain ⟨c,policy⟩ := h 4 (by decide)
    by_contra lt
    exact Grand.Switch.Data.four_insufficient c (monotone (by omega) policy)
  · intro le m hm
    exact ⟨_,monotone le (Grand.Credit.Data.five_suffice m hm)⟩

theorem black_nonloss_five_columns (m : Nat) (hm : 1≤m) : CanAvoidLoss (2*m) .black (emptyBoard 5) :=
  empty_of_credit (by omega) _ (Grand.Credit.Data.five_suffice m hm)

#print axioms uniform_iff
#print axioms black_nonloss_five_columns
end Grand.Optimal
