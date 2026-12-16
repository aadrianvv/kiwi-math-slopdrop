import KiwiLean.R549.EdgeBudgetCoreComparison
import KiwiLean.R549.EdgeBudgetCanonicalIso
import KiwiLean.R549.EdgeBudgetGlobalStrict
import KiwiLean.R549.EdgeBudgetLowDegrees

/-!
# R549 edge-budget companion: exact square-budget equality cases

At degree two exactly the edges matter. In higher degrees extra edges
or a positive-degree underfull vertex force strictness. Otherwise the
actual nonisolated regular core supplies the triangle and component
tests, and the isolate factor transports them.
-/

set_option autoImplicit false

open scoped Polynomial

namespace KiwiLean.R549

variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

omit [DecidableEq V] in
private lemma positiveDegree_forcesEdge (v : V) (positiveDegree : 0 < G.degree v) :
    0 < G.edgeFinset.card := by
  obtain ⟨w, adjacent⟩ := (G.degree_pos_iff_exists_adj v).mp positiveDegree
  rw [Finset.card_pos, SimpleGraph.edgeFinset_nonempty, SimpleGraph.ne_bot_iff_exists_adj]
  exact ⟨v, w, adjacent⟩

private lemma equality_forces_square_edges {k d t : ℕ} (dPositive : 0 < d)
    (maxDegree : G.maxDegree ≤ d) (edgeBudget : k * d ^ 2 ≤ G.edgeFinset.card)
    (atLeastTwo : 2 ≤ t) (within : t ≤ Fintype.card V - k * d)
    (equality : (independentSetCount G t : ℚ) =
      (u ^ (Fintype.card V - 2 * k * d) * block d ^ k).coeff t) :
    G.edgeFinset.card = k * d ^ 2 := by
  by_contra unlike
  have extra := lt_of_le_of_ne edgeBudget (fun same => unlike same.symm)
  exact (ne_of_lt (edge_budget_square_strict_of_extra_edges G dPositive maxDegree extra atLeastTwo within))
    equality

private lemma equality_forces_regular_support {k d t : ℕ} (dPositive : 0 < d)
    (maxDegree : G.maxDegree ≤ d) (edges : G.edgeFinset.card = k * d ^ 2)
    (atLeastThree : 3 ≤ t) (within : t ≤ Fintype.card V - k * d)
    (equality : (independentSetCount G t : ℚ) =
      (u ^ (Fintype.card V - 2 * k * d) * block d ^ k).coeff t) :
    ∀ v, 0 < G.degree v → G.degree v = d := by
  intro v positiveDegree
  have kPositive : 0 < k := by
    have ePositive := positiveDegree_forcesEdge G v positiveDegree
    by_contra! h
    have kZero : k = 0 := by omega
    rw [edges, kZero, zero_mul] at ePositive
    omega
  by_contra uneven
  have above := (G.degree_le_maxDegree v).trans maxDegree
  have underfull := lt_of_le_of_ne above uneven
  exact (ne_of_lt (edge_budget_square_strict_of_underfull G dPositive maxDegree kPositive edges
    ⟨v, positiveDegree, underfull⟩ atLeastThree within)) equality

/-- All four equality regimes in the square-budget comparison. The
nontrivial regime is stated using the exact supported block family. -/
theorem edge_budget_square_equality_cases_core {k d t : ℕ} (dPositive : 0 < d)
    (maxDegree : G.maxDegree ≤ d) (edgeBudget : k * d ^ 2 ≤ G.edgeFinset.card)
    (within : t ≤ Fintype.card V - k * d) :
    (independentSetCount G t : ℚ) = (u ^ (Fintype.card V - 2 * k * d) * block d ^ k).coeff t ↔
      t ≤ 1 ∨ (t = 2 ∧ G.edgeFinset.card = k * d ^ 2) ∨
      (t = 3 ∧ G.edgeFinset.card = k * d ^ 2 ∧
        (∀ v, 0 < G.degree v → G.degree v = d) ∧ ¬ TriangleWitness G) ∨
      (4 ≤ t ∧ G.edgeFinset.card = k * d ^ 2 ∧
        (∀ v, 0 < G.degree v → G.degree v = d) ∧ BalancedBipartiteBlocks (nonisolatedCore G) d) := by
  have budget : EdgeBudgetHypotheses G d (k * d) :=
    ⟨dPositive, maxDegree, by rw [show d * (k * d) = k * d ^ 2 by ring]; exact edgeBudget⟩
  have enough : 2 * k * d ≤ Fintype.card V := by
    simpa only [Nat.mul_assoc] using twice_budget_le_order G budget
  constructor
  · intro equality
    by_cases small : t ≤ 1
    · exact Or.inl small
    · have atLeastTwo : 2 ≤ t := by omega
      have edges := equality_forces_square_edges G dPositive maxDegree edgeBudget atLeastTwo within equality
      by_cases two : t = 2
      · exact Or.inr (Or.inl ⟨two, edges⟩)
      · have atLeastThree : 3 ≤ t := by omega
        have regular := equality_forces_regular_support G dPositive maxDegree edges atLeastThree within equality
        have noTriangle : ¬ TriangleWitness G := fun h =>
          (ne_of_lt (squareBudget_strict_of_triangle_regularCore G dPositive edges regular h atLeastThree within))
            equality
        by_cases three : t = 3
        · exact Or.inr (Or.inr (Or.inl ⟨three, edges, regular, noTriangle⟩))
        · have atLeastFour : 4 ≤ t := by omega
          have blocks : BalancedBipartiteBlocks (nonisolatedCore G) d := by
            by_contra notBalanced
            exact (ne_of_lt (squareBudget_strict_of_nonblock_triangleFree_core G dPositive edges regular
              noTriangle notBalanced atLeastFour within)) equality
          exact Or.inr (Or.inr (Or.inr ⟨atLeastFour, edges, regular, blocks⟩))
  · rintro (small | ⟨two, edges⟩ | ⟨three, edges, regular, noTriangle⟩ | ⟨_, edges, regular, blocks⟩)
    · exact squareBudget_low_degrees_eq_reference G dPositive enough small
    · subst t
      exact (squareBudget_two_eq_reference_iff_edges G dPositive enough).mpr edges
    · subst t
      exact squareBudget_cube_eq_of_triangleFree_regularCore G dPositive edges regular noTriangle
    · exact squareBudget_eq_of_balanced_core G dPositive edges regular blocks

/-- Equality in the square-edge-budget bound, with degree four onward
stated as literal graph isomorphism to \(k\) copies of `K_{d,d}` and the
prescribed number of isolates. This covers the allowed \(k=0\) edge
budget as well. -/
theorem edge_budget_square_equality_cases {k d t : ℕ} (dPositive : 0 < d)
    (maxDegree : G.maxDegree ≤ d) (edgeBudget : k * d ^ 2 ≤ G.edgeFinset.card)
    (within : t ≤ Fintype.card V - k * d) :
    (independentSetCount G t : ℚ) = (u ^ (Fintype.card V - 2 * k * d) * block d ^ k).coeff t ↔
      t ≤ 1 ∨ (t = 2 ∧ G.edgeFinset.card = k * d ^ 2) ∨
      (t = 3 ∧ G.edgeFinset.card = k * d ^ 2 ∧
        (∀ v, 0 < G.degree v → G.degree v = d) ∧ ¬ TriangleWitness G) ∨
      (4 ≤ t ∧ Nonempty (G ≃g squareBudgetGraph k d (Fintype.card V - 2 * k * d))) := by
  constructor
  · intro equality
    rcases (edge_budget_square_equality_cases_core G dPositive maxDegree edgeBudget within).mp equality with
      small | second | third | ⟨large, edges, regular, balanced⟩
    · exact Or.inl small
    · exact Or.inr (Or.inl second)
    · exact Or.inr (Or.inr (Or.inl third))
    · exact Or.inr (Or.inr (Or.inr ⟨large, squareBudget_iso_of_balanced_core G dPositive edges regular balanced⟩))
  · rintro (small | second | third | ⟨_, ⟨iso⟩⟩)
    · exact (edge_budget_square_equality_cases_core G dPositive maxDegree edgeBudget within).mpr (Or.inl small)
    · exact (edge_budget_square_equality_cases_core G dPositive maxDegree edgeBudget within).mpr (Or.inr (Or.inl second))
    · exact (edge_budget_square_equality_cases_core G dPositive maxDegree edgeBudget within).mpr
        (Or.inr (Or.inr (Or.inl third)))
    · simpa only [u, block] using squareBudget_eq_of_graphIso G dPositive iso

#print axioms edge_budget_square_equality_cases_core
#print axioms edge_budget_square_equality_cases

end KiwiLean.R549
