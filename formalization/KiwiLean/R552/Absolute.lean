import KiwiLean.R552.AbsoluteReduction
import KiwiLean.R552.GrowingTransfer

/-!
# An absolute order threshold for the Upper Matching Conjecture

The threshold is simultaneous in d, q and k. The graph on the right is
indexed by Fin q, with two copies of Fin d at each index; its matching
polynomial is the q-th power of the one-block matching polynomial.
-/

set_option autoImplicit false
noncomputable section
namespace KiwiLean.R552

theorem upper_matching :
    ∃ N : ℕ, ∀ {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
      {q d k : ℕ}, 0 < d → Fintype.card V = 2*q*d → N ≤ Fintype.card V →
      G.IsRegularOfDegree d → k ≤ q*d →
      matchingCount G k ≤ matchingCount (blockGraph q d) k ∧
        (k ≤ 2 → matchingCount G k = matchingCount (blockGraph q d) k) ∧
        (k = 3 → (matchingCount G k = matchingCount (blockGraph q d) k ↔
          ¬ KiwiLean.R549.TriangleWitness G)) ∧
        (4 ≤ k → (matchingCount G k = matchingCount (blockGraph q d) k ↔
          IsBlockUnion G q d)) :=
  upper_matching_of_growing_transfer growingTransfer

theorem upper_matching_polynomial :
    ∃ N : ℕ, ∀ {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
      {q d k : ℕ}, 0 < d → Fintype.card V = 2*q*d → N ≤ Fintype.card V →
      G.IsRegularOfDegree d → k ≤ q*d →
      matchingCount G k ≤ (blockPolynomial d ^ q).coeff k ∧
        (k ≤ 2 → matchingCount G k = (blockPolynomial d ^ q).coeff k) ∧
        (k = 3 → (matchingCount G k = (blockPolynomial d ^ q).coeff k ↔
          ¬ KiwiLean.R549.TriangleWitness G)) ∧
        (4 ≤ k → (matchingCount G k = (blockPolynomial d ^ q).coeff k ↔
          IsBlockUnion G q d)) := by
  simpa only [matchingCount_blockGraph] using upper_matching

#print axioms upper_matching
#print axioms upper_matching_polynomial
end KiwiLean.R552
