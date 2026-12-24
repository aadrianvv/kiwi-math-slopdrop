import KiwiLean.R549.RigidityComponentIff
import KiwiLean.R549.RigidityExposure

/-!
# R549: exact equality for the fixed-size independent-set bound

The concrete coefficient assembly consumes the actual large-order
witness bounds and the actual exceptional degree-two bound. No
additional strictness, decomposition, or envelope premises remain.
-/

set_option autoImplicit false

namespace KiwiLean.R549

variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

private theorem exactRigidityStrictInputs {d : ℕ} (dPositive : 0 < d)
    (divisible : 2 * d ∣ Fintype.card V) (regular : G.IsRegularOfDegree d) :
    ConcreteRigidityStrictInputs G d where
  largeTriangle := fun large atLeast within witness =>
    triangleWitness_strict_largeOrder G dPositive regular divisible large atLeast within witness
  largePair := fun large atLeast within witness =>
    neighborhoodPairWitness_strict_largeOrder G dPositive regular divisible large atLeast within witness
  degreeTwoOrderEight := by
    intro two order noBlocks
    subst d
    exact strict_degree_four_of_two_regular_eight G regular order noBlocks

/-- Equality at each size up to half the order: automatic through degree
two, triangle-free at degree three, and precisely the balanced component
certificate from degree four onward. -/
theorem independentSetCount_eq_reference_iff {d t : ℕ}
    (dPositive : 0 < d) (divisible : 2 * d ∣ Fintype.card V) (regular : G.IsRegularOfDegree d)
    (within : t ≤ Fintype.card V / 2) :
    (independentSetCount G t : ℚ) = balancedReferenceCoeff (Fintype.card V) d t ↔
      t ≤ 2 ∨ (t = 3 ∧ ¬ TriangleWitness G) ∨ (4 ≤ t ∧ BalancedBipartiteBlocks G d) :=
  independentSetCount_eq_reference_iff_of_strictInputs G dPositive divisible regular
    (exactRigidityStrictInputs G dPositive divisible regular) within

/-- The nontrivial equality case, literally in terms of actual graph
isomorphisms of all induced connected components with `K_{d,d}`. -/
theorem independentSetCount_eq_reference_iff_componentIsos {d t : ℕ}
    (dPositive : 0 < d) (divisible : 2 * d ∣ Fintype.card V) (regular : G.IsRegularOfDegree d)
    (within : t ≤ Fintype.card V / 2) :
    (independentSetCount G t : ℚ) = balancedReferenceCoeff (Fintype.card V) d t ↔
      t ≤ 2 ∨ (t = 3 ∧ ¬ TriangleWitness G) ∨
      (4 ≤ t ∧ ∀ v, Nonempty (G.induce {w | G.Reachable v w} ≃g
        completeBipartiteGraph (Fin d) (Fin d))) :=
  independentSetCount_eq_reference_iff_componentIsos_of_strictInputs G dPositive divisible regular
    (exactRigidityStrictInputs G dPositive divisible regular) within

#print axioms independentSetCount_eq_reference_iff
#print axioms independentSetCount_eq_reference_iff_componentIsos

end KiwiLean.R549
