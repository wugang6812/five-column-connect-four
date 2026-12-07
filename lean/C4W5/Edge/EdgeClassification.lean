import C4W5.Edge.QuickChecked
import C4W5.Edge.B0H4Loss
import C4W5.Edge.OpeningKernel

namespace Grand.Quick
open Connect4.NarrowBoards C4W5

theorem safe_edge_iff {m : Nat} (hm : 1≤m) :
    CanAvoidLoss (2*m) .black (play (emptyBoard 5) 0 .black) ↔ m≠2 := by
  constructor
  · intro safe eq; subst m
    exact Grand.SmallLoss.loss_after_0 safe
  · exact edge_except_four hm

theorem draw_edge_iff {m : Nat} (hm : 1≤m) :
    IsDraw (2*m) (play (emptyBoard 5) 0 .black) ↔ m≠2 := by
  constructor
  · intro draw; exact (safe_edge_iff hm).mp draw.1
  · intro yes; exact ⟨(safe_edge_iff hm).mpr yes,Grand.Openings.white_after hm 0⟩

#print axioms safe_edge_iff
#print axioms draw_edge_iff
end Grand.Quick
