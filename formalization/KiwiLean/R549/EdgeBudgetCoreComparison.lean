import KiwiLean.R549.EdgeBudgetCoreDecomposition
import KiwiLean.R549.RigidityExact
import KiwiLean.R549.UpperBound

/-!
# R549 edge-budget companion: the regular-core comparison lifts to the full graph

Multiplying by the isolates' binomial polynomial preserves a strict
coefficient gap whenever a positive coefficient of that binomial
polynomial reaches it. The factorization uses the actual support core,
not a hypothetical regular completion of the original graph.
-/

set_option autoImplicit false

open scoped BigOperators Polynomial
open Finset Polynomial

namespace KiwiLean.R549

/-- A positive coefficient of a nonnegative factor transmits a strict
coefficient gap in a coefficientwise comparison. -/
theorem coeff_mul_strict_of_factor_pos {F p q : RatPoly} (factor : CoeffNonneg F)
    (comparison : CoeffLE p q) {i j : ℕ} (iPos : 0 < F.coeff i)
    (jStrict : p.coeff j < q.coeff j) :
    (F * p).coeff (i + j) < (F * q).coeff (i + j) := by
  rw [Polynomial.coeff_mul, Polynomial.coeff_mul]
  refine Finset.sum_lt_sum (fun ij _ => mul_le_mul_of_nonneg_left (comparison ij.2) (factor ij.1))
    ⟨(i, j), Finset.mem_antidiagonal.mpr rfl, mul_lt_mul_of_pos_left jStrict iPos⟩

variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

omit [DecidableEq V] in
/-- Removing isolated vertices does not remove a triangle. -/
theorem nonisolatedCore_triangle_iff :
    TriangleWitness (nonisolatedCore G) ↔ TriangleWitness G := by
  constructor
  · rintro ⟨v, a, b, va, vb, ab⟩
    exact ⟨v, a, b, va, vb, ab⟩
  · rintro ⟨v, a, b, va, vb, ab⟩
    have vIn := (mem_nonisolatedVertices G).mpr ((G.degree_pos_iff_exists_adj v).mpr ⟨a, va⟩)
    have aIn := (mem_nonisolatedVertices G).mpr ((G.degree_pos_iff_exists_adj a).mpr ⟨v, va.symm⟩)
    have bIn := (mem_nonisolatedVertices G).mpr ((G.degree_pos_iff_exists_adj b).mpr ⟨v, vb.symm⟩)
    exact ⟨⟨v, vIn⟩, ⟨a, aIn⟩, ⟨b, bIn⟩, va, vb, ab⟩

omit [DecidableEq V] in
private lemma coreOrder_of_squareBudget {k d : ℕ} (positive : 0 < d)
    (edges : G.edgeFinset.card = k * d ^ 2)
    (regularOrZero : ∀ v, 0 < G.degree v → G.degree v = d) :
    let n₀ := Fintype.card (nonisolatedVertices G : Set V)
    n₀ = 2 * k * d ∧ 2 * d ∣ n₀ ∧ n₀ / 2 = k * d ∧ n₀ / (2 * d) = k := by
  have order := nonisolatedCore_card_of_square_edges G positive edges regularOrZero
  have normalized : 2 * k * d = (2 * d) * k := by ring
  refine ⟨order, ⟨k, order.trans normalized⟩, ?_, ?_⟩
  · rw [order, Nat.mul_assoc, Nat.mul_div_cancel_left _ (by decide : 0 < 2)]
  · rw [order, normalized, Nat.mul_div_cancel_left _ (by positivity)]

private lemma corePolynomial_coeffLE {k d : ℕ} (positive : 0 < d)
    (edges : G.edgeFinset.card = k * d ^ 2)
    (regularOrZero : ∀ v, 0 < G.degree v → G.degree v = d) :
    CoeffLE (subsetIndependencePoly (nonisolatedCore G) univ) (block d ^ k) := by
  obtain ⟨_, divisible, _, copies⟩ := coreOrder_of_squareBudget G positive edges regularOrZero
  intro t
  rw [coeff_subsetIndependencePoly_univ]
  have bound := kahn_fixed_size_independent_sets (nonisolatedCore G) positive
    (nonisolatedCore_regular G regularOrZero) divisible t
  simpa only [copies, block, u] using bound

/-- A uniform strict cutoff in the core coefficient gives the same
cutoff in the original graph through its available-degree endpoint. -/
theorem squareBudget_strict_of_core_range {k d r t : ℕ} (positive : 0 < d)
    (edges : G.edgeFinset.card = k * d ^ 2)
    (regularOrZero : ∀ v, 0 < G.degree v → G.degree v = d)
    (rLeCore : r ≤ k * d) (rLeT : r ≤ t) (within : t ≤ Fintype.card V - k * d)
    (strictCore : ∀ j, r ≤ j → j ≤ k * d →
      (subsetIndependencePoly (nonisolatedCore G) univ).coeff j < (block d ^ k).coeff j) :
    (independentSetCount G t : ℚ) <
      (u ^ (Fintype.card V - 2 * k * d) * block d ^ k).coeff t := by
  let j := min t (k * d)
  let i := t - j
  let q := Fintype.card V - 2 * k * d
  have rj : r ≤ j := le_min rLeT rLeCore
  have jLeCore : j ≤ k * d := min_le_right _ _
  have jLeT : j ≤ t := min_le_left _ _
  have sum : i + j = t := Nat.sub_add_cancel jLeT
  have twice : 2 * k * d = 2 * (k * d) := Nat.mul_assoc _ _ _
  have enough : 2 * (k * d) ≤ Fintype.card V := by
    have actual := (squareBudget_core_factorization G positive edges regularOrZero).2.1
    have sub : Fintype.card (nonisolatedVertices G : Set V) ≤ Fintype.card V :=
      Fintype.card_le_of_injective Subtype.val Subtype.val_injective
    rwa [actual, twice] at sub
  have iLeQ : i ≤ q := by
    dsimp [i, j, q]
    rw [twice]
    omega
  have factor : CoeffNonneg (u ^ q) := fun j => by
    rw [coeff_u_pow]
    positivity
  have pos : 0 < (u ^ q).coeff i := by
    rw [coeff_u_pow]
    exact_mod_cast Nat.choose_pos iLeQ
  have strict := coeff_mul_strict_of_factor_pos factor
    (corePolynomial_coeffLE G positive edges regularOrZero) pos (strictCore j rj jLeCore)
  rw [sum] at strict
  have factorization := (squareBudget_core_factorization G positive edges regularOrZero).2.2
  rw [← coeff_subsetIndependencePoly_univ G, factorization]
  exact strict

/-- If the supported core is already a balanced block family, the full
graph actually attains the reference polynomial in every coefficient. -/
theorem squareBudget_eq_of_balanced_core {k d t : ℕ} (positive : 0 < d)
    (edges : G.edgeFinset.card = k * d ^ 2)
    (regularOrZero : ∀ v, 0 < G.degree v → G.degree v = d)
    (blocks : BalancedBipartiteBlocks (nonisolatedCore G) d) :
    (independentSetCount G t : ℚ) =
      (u ^ (Fintype.card V - 2 * k * d) * block d ^ k).coeff t := by
  obtain ⟨exactOrder, _, _, copies⟩ := coreOrder_of_squareBudget G positive edges regularOrZero
  have order : Fintype.card (nonisolatedVertices G : Set V) = 2 * (d * k) := by
    rw [exactOrder]
    ring
  have model := independencePoly_eq_reference_of_balancedBlocks (nonisolatedCore G) positive
    (dvd_mul_right d k) order blocks
  rw [copies] at model
  have factorization := (squareBudget_core_factorization G positive edges regularOrZero).2.2
  rw [← coeff_subsetIndependencePoly_univ G, factorization, model]
  rfl


/-- When the supported regular core is triangle-free, the cubic
coefficient of the disjoint sum agrees exactly with the reference. -/
theorem squareBudget_cube_eq_of_triangleFree_regularCore {k d : ℕ} (positive : 0 < d)
    (edges : G.edgeFinset.card = k * d ^ 2)
    (regularOrZero : ∀ v, 0 < G.degree v → G.degree v = d)
    (triangleFree : ¬ TriangleWitness G) :
    (independentSetCount G 3 : ℚ) =
      (u ^ (Fintype.card V - 2 * k * d) * block d ^ k).coeff 3 := by
  let C := nonisolatedCore G
  obtain ⟨order, _, _, copies⟩ := coreOrder_of_squareBudget G positive edges regularOrZero
  have halfOrder : Fintype.card (nonisolatedVertices G : Set V) = 2 * (d * k) := by
    rw [order]
    ring
  have regular := nonisolatedCore_regular G regularOrZero
  have allSmall (j : ℕ) (small : j ≤ 3) : (subsetIndependencePoly C univ).coeff j = (block d ^ k).coeff j := by
    rw [coeff_subsetIndependencePoly_univ]
    by_cases two : j ≤ 2
    · simpa only [copies, block, u] using
        independentSetCount_lowDegrees_eq_reference C positive (dvd_mul_right d k) regular halfOrder two
    · have three : j = 3 := by omega
      subst j
      have coreFree : ¬ TriangleWitness C := fun h => triangleFree ((nonisolatedCore_triangle_iff G).mp h)
      simpa only [copies, block, u] using
        (independentSetCount_three_eq_reference_iff_noTriangle C positive (dvd_mul_right d k) regular halfOrder).mpr coreFree
  have factorization := (squareBudget_core_factorization G positive edges regularOrZero).2.2
  rw [← coeff_subsetIndependencePoly_univ G, factorization, Polynomial.coeff_mul, Polynomial.coeff_mul]
  apply Finset.sum_congr rfl
  intro ij hij
  have pairSum := Finset.mem_antidiagonal.mp hij
  rw [show (1 + X : ℚ[X]) = u from rfl, allSmall ij.2 (by omega)]

private lemma core_triangle_needs_three_slots {k d : ℕ} (positive : 0 < d)
    (edges : G.edgeFinset.card = k * d ^ 2)
    (regularOrZero : ∀ v, 0 < G.degree v → G.degree v = d)
    (triangle : TriangleWitness (nonisolatedCore G)) :
    3 ≤ k * d := by
  let C := nonisolatedCore G
  obtain ⟨order, _, _, _⟩ := coreOrder_of_squareBudget G positive edges regularOrZero
  have regular := nonisolatedCore_regular G regularOrZero
  obtain ⟨u, v, w, uv, uw, vw⟩ := triangle
  have nPositive : 0 < Fintype.card (nonisolatedVertices G : Set V) := Fintype.card_pos_iff.mpr ⟨u⟩
  have kPositive : 0 < k := by
    by_contra! kn
    have zero : k = 0 := by omega
    have zeroCard : Fintype.card (nonisolatedVertices G : Set V) = 0 :=
      (congrArg (fun F => @Fintype.card (nonisolatedVertices G : Set V) F)
        (Subsingleton.elim _ _)).trans (order.trans (by simp [zero]))
    omega
  have degreeTwo : 2 ≤ d := by
    have many : 1 < (C.neighborFinset u).card := Finset.one_lt_card.mpr
      ⟨v, (C.mem_neighborFinset u v).mpr uv, w, (C.mem_neighborFinset u w).mpr uw, C.ne_of_adj vw⟩
    rw [C.card_neighborFinset_eq_degree, regular.degree_eq] at many
    omega
  by_contra! small
  have kOne : k = 1 := by
    by_contra neq
    have big : 2 ≤ k := by omega
    have prod := Nat.mul_le_mul big degreeTwo
    omega
  have dTwo : d = 2 := by rw [kOne, one_mul] at small; omega
  have twice : Fintype.card (nonisolatedVertices G : Set V) = 2 * d := by
    rw [order, kOne, Nat.mul_one]
  obtain ⟨a, edgeInBoundary⟩ := (triangleWitness_iff_boundary_singleton_edge C).mp ⟨u, v, w, uv, uw, vw⟩
  have adjacentResidual : 0 < internalEdgeCount C (residual C {a}) := by
    rwa [singleton_residual_edges_eq_boundary_of_twice_degree C regular twice]
  have supportCard : (boundary C {a}).card = d := by
    have same : boundary C {a} = C.neighborFinset a := by
      ext b
      simp [mem_boundary, C.mem_neighborFinset]
    rw [same, C.card_neighborFinset_eq_degree, regular.degree_eq]
  have singletonIndep : C.IsIndepSet (({a} : Finset (nonisolatedVertices G : Set V)) : Set _) := by
    simp [SimpleGraph.isIndepSet_iff]
  have partition := card_partition C {a} singletonIndep
  rw [Finset.card_singleton, supportCard, twice, dTwo] at partition
  obtain ⟨x, xIn, y, yIn, edge⟩ :=
    (internalEdgeCount_pos_iff_adj_in C _).mp adjacentResidual
  have tooMany := Finset.one_lt_card.mpr ⟨x, xIn, y, yIn, C.ne_of_adj edge⟩
  omega

/-- A triangle in a regular-or-isolated square-budget graph causes
strict loss from degree three onward. -/
theorem squareBudget_strict_of_triangle_regularCore {k d t : ℕ} (positive : 0 < d)
    (edges : G.edgeFinset.card = k * d ^ 2)
    (regularOrZero : ∀ v, 0 < G.degree v → G.degree v = d)
    (triangle : TriangleWitness G) (atLeastThree : 3 ≤ t) (within : t ≤ Fintype.card V - k * d) :
    (independentSetCount G t : ℚ) <
      (u ^ (Fintype.card V - 2 * k * d) * block d ^ k).coeff t := by
  let C := nonisolatedCore G
  have witness : TriangleWitness C := (nonisolatedCore_triangle_iff G).mpr triangle
  have threeSlots := core_triangle_needs_three_slots G positive edges regularOrZero witness
  obtain ⟨_, divisible, half, copies⟩ := coreOrder_of_squareBudget G positive edges regularOrZero
  have regular := nonisolatedCore_regular G regularOrZero
  refine squareBudget_strict_of_core_range G positive edges regularOrZero threeSlots atLeastThree within ?_
  intro j lower upper
  apply lt_of_le_of_ne (corePolynomial_coeffLE G positive edges regularOrZero j)
  intro equality
  have exactEquality : (independentSetCount C j : ℚ) =
      balancedReferenceCoeff (Fintype.card (nonisolatedVertices G : Set V)) d j := by
    simpa only [balancedReferenceCoeff, copies, block, u, coeff_subsetIndependencePoly_univ] using equality
  have upperCore : j ≤ Fintype.card (nonisolatedVertices G : Set V) / 2 := by rwa [half]
  rcases (independentSetCount_eq_reference_iff C positive divisible regular upperCore).mp exactEquality with
    atMostTwo | ⟨_, noTriangle⟩ | ⟨_, balanced⟩
  · omega
  · exact noTriangle witness
  · exact ((balancedBlocks_iff_noWitnesses (G := C) positive regular).mp balanced).1 witness

/-- If the supported core is triangle-free but not a balanced block
family, the square-budget deficit is strict from degree four onward. -/
theorem squareBudget_strict_of_nonblock_triangleFree_core {k d t : ℕ} (positive : 0 < d)
    (edges : G.edgeFinset.card = k * d ^ 2)
    (regularOrZero : ∀ v, 0 < G.degree v → G.degree v = d)
    (triangleFree : ¬ TriangleWitness G)
    (notBalanced : ¬ BalancedBipartiteBlocks (nonisolatedCore G) d)
    (atLeastFour : 4 ≤ t) (within : t ≤ Fintype.card V - k * d) :
    (independentSetCount G t : ℚ) <
      (u ^ (Fintype.card V - 2 * k * d) * block d ^ k).coeff t := by
  let C := nonisolatedCore G
  have noTriangle : ¬ TriangleWitness C := fun h => triangleFree ((nonisolatedCore_triangle_iff G).mp h)
  obtain ⟨order, divisible, half, copies⟩ := coreOrder_of_squareBudget G positive edges regularOrZero
  have regular := nonisolatedCore_regular G regularOrZero
  have twoK : 2 ≤ k := by
    by_contra! small
    have cases : k = 0 ∨ k = 1 := by omega
    rcases cases with zero | one
    · apply notBalanced
      intro v
      have hasVertex := Fintype.card_pos_iff.mpr (⟨v⟩ : Nonempty (nonisolatedVertices G : Set V))
      have zeroCard : Fintype.card (nonisolatedVertices G : Set V) = 0 :=
        (congrArg (fun F => @Fintype.card (nonisolatedVertices G : Set V) F)
          (Subsingleton.elim _ _)).trans (order.trans (by simp [zero]))
      omega
    · apply notBalanced
      have exactOrder : Fintype.card (nonisolatedVertices G : Set V) = 2 * d := by rw [order, one, Nat.mul_one]
      exact balancedBlocks_of_triangleFree_card_twice_degree regular exactOrder noTriangle
  have twoD : 2 ≤ d := by
    by_contra! small
    have one : d = 1 := by omega
    subst d
    exact notBalanced (balancedBlocks_of_degree_one regular)
  have fourSlots : 4 ≤ k * d := Nat.mul_le_mul twoK twoD
  refine squareBudget_strict_of_core_range G positive edges regularOrZero fourSlots atLeastFour within ?_
  intro j lower upper
  apply lt_of_le_of_ne (corePolynomial_coeffLE G positive edges regularOrZero j)
  intro equality
  have exactEquality : (independentSetCount C j : ℚ) =
      balancedReferenceCoeff (Fintype.card (nonisolatedVertices G : Set V)) d j := by
    simpa only [balancedReferenceCoeff, copies, block, u, coeff_subsetIndependencePoly_univ] using equality
  have upperCore : j ≤ Fintype.card (nonisolatedVertices G : Set V) / 2 := by rwa [half]
  rcases (independentSetCount_eq_reference_iff C positive divisible regular upperCore).mp exactEquality with
    atMostTwo | ⟨three, _⟩ | ⟨_, balanced⟩
  · omega
  · omega
  · exact notBalanced balanced

#print axioms squareBudget_cube_eq_of_triangleFree_regularCore
#print axioms squareBudget_strict_of_triangle_regularCore
#print axioms squareBudget_strict_of_nonblock_triangleFree_core

#print axioms coeff_mul_strict_of_factor_pos
#print axioms squareBudget_strict_of_core_range
#print axioms squareBudget_eq_of_balanced_core

end KiwiLean.R549
