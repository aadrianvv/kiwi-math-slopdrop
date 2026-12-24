import FiniteReachabilityReplay

namespace KiwiLean.P3a
open Finset

section
variable {α : Type*} [Fintype α] [DecidableEq α]
    (R Z : α → α → Prop) [DecidableRel R] [DecidableRel Z]

/-- A saturating finite algorithm for reaching a state lying on a
nonempty cycle made only of designated zero-cost edges. -/
def reachableCycleB (s : α) : Bool :=
  decide (∃ t ∈ reachIter R s (Fintype.card α),
    ∃ u, Z t u ∧ t ∈ reachIter Z u (Fintype.card α))

theorem reachableCycleB_correct (s : α) :
    reachableCycleB R Z s = true ↔
      ∃ t, Relation.ReflTransGen R s t ∧ Relation.TransGen Z t t := by
  simp only [reachableCycleB, decide_eq_true_eq,
    mem_reachIter_iff, Relation.TransGen.head'_iff]

end

#print axioms reachableCycleB_correct
end KiwiLean.P3a
