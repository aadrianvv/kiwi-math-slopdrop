import KiwiLean.R549.EdgeBudgetGraph
import KiwiLean.R549.ResidualGeometryEnvelope

/-!
# The maximum-degree edge-budget bounds

The actual arbitrary budget bounds (B) and the exactly square-budget
coefficientwise bound (A). No equality or attainment statement is claimed here.
-/

open scoped Polynomial
open Finset Polynomial

namespace KiwiLean.R549

variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

/-- The nonregular graph ledger supplies every input to the abstract induction. -/
theorem edgeBudgetResidualGeometry {d a : ℕ} (budget : EdgeBudgetHypotheses G d a) :
    ResidualGeometry G d (budgetSlots a) (budgetSurplus G a) where
  state_bounds S independent := budget_state_bounds G S budget independent
  residual_size S independent := budget_residual_card_eq_slots_add_surplus G a S independent
  degree_lower S independent := budget_residual_degree_lower G S budget independent
  degree_le S v := budget_residualDegree_le G S budget v
  support_zero := by
    intro S independent t large
    exact budget_extensionCount_eq_zero_of_slots_lt G S budget independent large
  slot_insert := by
    intro S v new
    exact budget_slots_insert a S new
  surplus_insert := by
    intro S independent v available
    exact budget_surplus_insert G a S independent available

omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
private theorem empty_exposure_independent : G.IsIndepSet ((∅ : Finset V) : Set V) := by
  simp [SimpleGraph.isIndepSet_iff]

/-- The degree budget is feasible only when `2*a ≤ n`. This is the upper
surplus bound at the empty exposure. -/
theorem twice_budget_le_order {d a : ℕ} (budget : EdgeBudgetHypotheses G d a) :
    2 * a ≤ Fintype.card V := by
  have right := (budget_state_bounds G ∅ budget (empty_exposure_independent G)).2.2
  simp only [budgetSurplus, budgetSlots, boundary_empty, Finset.card_empty, Nat.cast_zero,
    sub_zero] at right
  omega

private theorem budget_root_slots {d a : ℕ} (budget : EdgeBudgetHypotheses G d a) :
    budgetSlots a (∅ : Finset V) = (↑(Fintype.card V - a : ℕ) : ℤ) := by
  have enough : a ≤ Fintype.card V := by
    have := twice_budget_le_order G budget
    omega
  simp only [budgetSlots, Finset.card_empty, Nat.cast_zero, sub_zero, Nat.cast_sub enough]

omit [DecidableEq V] in
@[simp] theorem budget_root_surplus (a : ℕ) : budgetSurplus G a ∅ = (a : ℤ) := by
  simp [budgetSurplus]

/-- Edge-budget (B): the actual hinge envelope at root slots `n-a` and surplus `a`. -/
theorem edge_budget_envelope_bound {d a : ℕ} (budget : EdgeBudgetHypotheses G d a)
    (enoughSlots : d ≤ Fintype.card V - a) (t : ℕ) :
    (independentSetCount G t : ℚ) ≤ (envelope d (Fintype.card V - a) (a : ℤ)).coeff t := by
  have leftDomain : -(d : ℤ) ≤ budgetSurplus G a ∅ := by
    rw [budget_root_surplus]
    exact (neg_nonpos.mpr (by positivity)).trans (by positivity)
  have bound := extensionCount_le_actual_envelope_of_geometry G (edgeBudgetResidualGeometry G budget)
    ∅ budget.degreePositive (empty_exposure_independent G) (budget_root_slots G budget)
    enoughSlots leftDomain t
  rwa [budget_root_surplus] at bound

/-- The companion to (B) when the positive number of slots is at most `d`. -/
theorem edge_budget_small_slot_bound {d a : ℕ} (budget : EdgeBudgetHypotheses G d a)
    (positiveSlots : 0 < Fintype.card V - a) (smallSlots : Fintype.card V - a ≤ d) (t : ℕ) :
    (independentSetCount G t : ℚ) ≤
      ((1 : RatPoly) + (((Fintype.card V : ℚ) / (↑(Fintype.card V - a : ℕ) : ℚ)) •
        (u ^ (Fintype.card V - a) - 1))).coeff t := by
  by_cases zero : t = 0
  · subst t
    simp [independentSetCount, Polynomial.coeff_add, Polynomial.coeff_smul, Polynomial.coeff_sub,
      coeff_u_pow]
  · have bound := base_range_ratio_of_geometry G (edgeBudgetResidualGeometry G budget) ∅
      (empty_exposure_independent G) (budget_root_slots G budget) positiveSlots smallSlots
      (Nat.pos_of_ne_zero zero)
    simpa only [independentSetCount, residual_empty, Finset.card_univ, Polynomial.coeff_add,
      Polynomial.coeff_smul, smul_eq_mul, Polynomial.coeff_sub, Polynomial.coeff_one,
      ite_eq_right zero, coeff_u_pow, sub_zero, zero_add] using bound

/-- The boundary case of zero slots (necessarily the graph on zero vertices). -/
theorem edge_budget_zero_slots {d a : ℕ} (budget : EdgeBudgetHypotheses G d a)
    (zeroSlots : Fintype.card V - a = 0) (t : ℕ) :
    (independentSetCount G t : ℚ) = (1 : RatPoly).coeff t := by
  rw [independentSetCount]
  by_cases zero : t = 0
  · simp [zero]
  · have tooLarge : budgetSlots a (∅ : Finset V) < (t : ℤ) := by
      rw [budget_root_slots G budget, zeroSlots]
      exact_mod_cast Nat.pos_of_ne_zero zero
    rw [budget_extensionCount_eq_zero_of_slots_lt G ∅ budget (empty_exposure_independent G) tooLarge]
    simp [Polynomial.coeff_one, zero]

/-- Edge-budget (A) at the lattice point `a=k*d`, allowing isolates and
the trivial constraint `k=0`. -/
theorem edge_budget_square_bound_of_hypotheses {d k : ℕ}
    (budget : EdgeBudgetHypotheses G d (k * d)) (t : ℕ) :
    (independentSetCount G t : ℚ) ≤ (u ^ (Fintype.card V - 2 * k * d) * block d ^ k).coeff t := by
  by_cases noBlocks : k = 0
  · subst k
    simp only [mul_zero, zero_mul, Nat.sub_zero, pow_zero, mul_one, coeff_u_pow]
    have bound := extensionCount_le_choose G ∅ t
    rw [residual_empty, Finset.card_univ] at bound
    exact_mod_cast bound
  · have feasible : 2 * (k * d) ≤ Fintype.card V := twice_budget_le_order G budget
    have lower : d ≤ k * d := by
      simpa using Nat.mul_le_mul_right d (Nat.pos_of_ne_zero noBlocks)
    have latticeAdmissible : k * d ≤ Fintype.card V - k * d := by omega
    have enoughSlots := lower.trans latticeAdmissible
    have bound := edge_budget_envelope_bound G budget enoughSlots t
    rw [envelope_lattice budget.degreePositive enoughSlots latticeAdmissible, lattice] at bound
    have isolates : Fintype.card V - k * d - k * d = Fintype.card V - 2 * k * d := by
      rw [Nat.mul_assoc]
      omega
    rwa [isolates] at bound

/-- The exact edge premise of (A), `k*d^2 ≤ e(G)`. -/
theorem edge_budget_square_bound {d k : ℕ} (positive : 0 < d) (maxDegree : G.maxDegree ≤ d)
    (edgeBudget : k * d ^ 2 ≤ G.edgeFinset.card) (t : ℕ) :
    (independentSetCount G t : ℚ) ≤ (u ^ (Fintype.card V - 2 * k * d) * block d ^ k).coeff t := by
  have budget : EdgeBudgetHypotheses G d (k * d) :=
    ⟨positive, maxDegree, by rw [show d * (k * d) = k * d ^ 2 by ring]; exact edgeBudget⟩
  exact edge_budget_square_bound_of_hypotheses G budget t

end KiwiLean.R549
