import KiwiLean.R549.EdgeBudgetBaseStrict

/-!
# Strict edge-budget coefficients above the base range

The exact graph incidence ledger supplies the extra chord mass. We keep
it through the actual envelope derivative comparison and combine with
the strict base to prove (D) for every slot count allowed there.
-/

open scoped BigOperators Polynomial
open Finset Polynomial

namespace KiwiLean.R549

variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

/-- The extra normalized residual degree mass from (C). -/
def budgetNormalizedExcess (d a : ℕ) (S : Finset V) : ℚ :=
  2 * (edgeBudgetExcess G d a S : ℚ) / d

theorem budget_residual_normalized_mass (S : Finset V) {d a : ℕ}
    (budget : EdgeBudgetHypotheses G d a) (independent : G.IsIndepSet (S : Set V)) :
    (∑ v ∈ residual G S, (residualDegree G S v : ℚ) / d) =
      2 * (budgetSurplus G a S : ℚ) + budgetNormalizedExcess G d a S := by
  have ledger : (∑ v ∈ residual G S, (residualDegree G S v : ℚ)) =
      2 * (d : ℚ) * (budgetSurplus G a S : ℚ) + 2 * (edgeBudgetExcess G d a S : ℚ) := by
    exact_mod_cast budget_residual_degree_identity G S d a independent
  have denominator : (d : ℚ) ≠ 0 := by exact_mod_cast budget.degreePositive.ne'
  rw [← Finset.sum_div, ledger, budgetNormalizedExcess, add_div]
  congr 1
  field_simp [denominator]

/-- A strictly positive excess rules out the right endpoint `x=m`. -/
theorem budget_surplus_lt_of_positive_excess (S : Finset V) {d a : ℕ}
    (budget : EdgeBudgetHypotheses G d a) (independent : G.IsIndepSet (S : Set V))
    (excessPositive : 0 < edgeBudgetExcess G d a S) :
    budgetSurplus G a S < budgetSlots a S := by
  have upper := (budget_state_bounds G S budget independent).2.2
  apply lt_of_le_of_ne upper
  intro endpoint
  have doubleSize : ((residual G S).card : ℤ) = 2 * budgetSurplus G a S := by
    have size := budget_residual_card_eq_slots_add_surplus G a S independent
    rw [← endpoint] at size
    omega
  have sumUpper : (∑ v ∈ residual G S, residualDegree G S v) ≤ d * (residual G S).card := by
    calc
      _ ≤ ∑ _v ∈ residual G S, d :=
        Finset.sum_le_sum fun v _ => budget_residualDegree_le G S budget v
      _ = _ := by simp [Nat.mul_comm]
  have upperZ : (↑(∑ v ∈ residual G S, residualDegree G S v) : ℤ) ≤
      (d : ℤ) * (residual G S).card := by exact_mod_cast sumUpper
  have upperProduct : (d : ℤ) * (residual G S).card = 2 * (d : ℤ) * budgetSurplus G a S := by
    rw [doubleSize]
    ring
  rw [upperProduct, budget_residual_degree_identity G S d a independent] at upperZ
  omega

private theorem weighted_budget_child_sum (S : Finset V) {d a m : ℕ}
    (budget : EdgeBudgetHypotheses G d a) (independent : G.IsIndepSet (S : Set V))
    (slotValue : budgetSlots a S = (m : ℤ)) (large : d < m)
    (nonnegative : 0 ≤ budgetSurplus G a S) (excessPositive : 0 < edgeBudgetExcess G d a S) :
    CoeffLE
      (∑ v ∈ residual G S, envelope d (m - 1) (budgetSurplus G a (insert v S)))
      (((m : ℚ) - (budgetSurplus G a S : ℚ) - budgetNormalizedExcess G d a S) •
          envelope d (m - 1) (budgetSurplus G a S) +
        (2 * (budgetSurplus G a S : ℚ) + budgetNormalizedExcess G d a S) •
          envelope d (m - 1) (budgetSurplus G a S - (d : ℤ))) := by
  intro t
  let R := residual G S
  let x := budgetSurplus G a S
  let e := budgetNormalizedExcess G d a S
  let lo := (envelope d (m - 1) (x - (d : ℤ))).coeff t
  let hi := (envelope d (m - 1) x).coeff t
  let value := fun v => (envelope d (m - 1) (budgetSurplus G a (insert v S))).coeff t
  let weight := fun v => (residualDegree G S v : ℚ) / d
  simp only [Polynomial.finsetSum_coeff, Polynomial.coeff_add, Polynomial.coeff_smul, smul_eq_mul]
  change (∑ v ∈ R, value v) ≤ ((m : ℚ) - (x : ℚ) - e) * hi + (2 * (x : ℚ) + e) * lo
  have sizeInt := budget_residual_card_eq_slots_add_surplus G a S independent
  rw [slotValue] at sizeInt
  have size : (R.card : ℚ) = m + (x : ℚ) := by exact_mod_cast sizeInt
  have mass : (∑ v ∈ R, weight v) = 2 * (x : ℚ) + e :=
    budget_residual_normalized_mass G S budget independent
  have strictX := budget_surplus_lt_of_positive_excess G S budget independent excessPositive
  rw [slotValue] at strictX
  have xInChild : x ≤ (↑(m - 1 : ℕ) : ℤ) := by
    change x < (m : ℤ) at strictX
    omega
  have childLarge : d ≤ m - 1 := by omega
  have endpointOrder : lo ≤ hi :=
    envelope_mono (a := x - (d : ℤ)) (b := x) budget.degreePositive childLarge (by omega) t
  have chordBounds : ∀ v ∈ R, value v ≤ (1 - weight v) * hi + weight v * lo := by
    intro v hv
    let ell := residualDegree G S v
    have ellLower : (0 : ℤ) ≤ ell := by positivity
    have ellUpper : (ell : ℤ) ≤ (d : ℤ) := by
      exact_mod_cast budget_residualDegree_le G S budget v
    have child : budgetSurplus G a (insert v S) = x - (ell : ℤ) :=
      budget_surplus_insert G a S independent hv
    have chord := (concreteEnvelopeFacts budget.degreePositive).chord_coeff childLarge x (ell : ℤ)
      nonnegative xInChild ellLower ellUpper t
    simpa only [value, weight, hi, lo, ell, child, Int.cast_natCast, Polynomial.coeff_add,
      Polynomial.coeff_smul, smul_eq_mul] using chord
  calc
    (∑ v ∈ R, value v) ≤ ((R.card : ℚ) - (2 * (x : ℚ) + e)) * hi + (2 * (x : ℚ) + e) * lo :=
      sum_chord_le_of_lower_mass R value weight lo hi _ endpointOrder chordBounds mass.ge
    _ = ((m : ℚ) - (x : ℚ) - e) * hi + (2 * (x : ℚ) + e) * lo := by
      rw [size]
      ring

/-- Above the base range the derivative deficit retains the exact excess. -/
theorem edge_budget_strict_above_base (S : Finset V) {d a m k : ℕ}
    (budget : EdgeBudgetHypotheses G d a) (independent : G.IsIndepSet (S : Set V))
    (slotValue : budgetSlots a S = (m : ℤ)) (large : d < m) (nonnegative : 0 ≤ budgetSurplus G a S)
    (excessPositive : 0 < edgeBudgetExcess G d a S) (positiveIndex : 0 < k) (within : k ≤ m - 1) :
    (extensionCount G S (k + 1) : ℚ) < (envelope d m (budgetSurplus G a S)).coeff (k + 1) := by
  have dPos : (0 : ℚ) < d := by exact_mod_cast budget.degreePositive
  have etaPos : (0 : ℚ) < edgeBudgetExcess G d a S := by exact_mod_cast excessPositive
  have ePos : 0 < budgetNormalizedExcess G d a S := by unfold budgetNormalizedExcess; positivity
  have right : budgetSurplus G a S ≤ (m : ℤ) :=
    (budget_state_bounds G S budget independent).2.2.trans_eq slotValue
  have weighted := weighted_budget_child_sum G S budget independent slotValue large nonnegative
    excessPositive
  have numeric := derivative_deficit_retain_excess (F := residualIndependencePolynomial G S)
    budget.degreePositive large nonnegative right ePos.le weighted
  let C := ∑ v ∈ residual G S, envelope d (m - 1) (budgetSurplus G a (insert v S))
  have childrenNonnegative : 0 ≤ (C - derivative (residualIndependencePolynomial G S)).coeff k := by
    simp only [C, derivative_residualIndependencePolynomial, Polynomial.coeff_sub,
      Polynomial.finsetSum_coeff, residualIndependencePolynomial_coeff]
    apply sub_nonneg.2
    apply Finset.sum_le_sum
    intro v hv
    have childIndependent := independent_insert_of_mem_residual G independent hv
    have childSlots : budgetSlots a (insert v S) = (↑(m - 1 : ℕ) : ℤ) := by
      rw [budget_slots_insert a S ((mem_residual G).1 hv).1, slotValue]
      omega
    have childDomain : -(d : ℤ) ≤ budgetSurplus G a (insert v S) := by
      have degreeCast : (residualDegree G S v : ℤ) ≤ (d : ℤ) := by
        exact_mod_cast budget_residualDegree_le G S budget v
      rw [budget_surplus_insert G a S independent hv]
      omega
    exact extensionCount_le_actual_envelope_of_geometry G (edgeBudgetResidualGeometry G budget)
      (insert v S) budget.degreePositive childIndependent childSlots (by omega) childDomain k
  have jumpPositive : 0 < (jump d (m - 1) 1).coeff k :=
    first_jump_coeff_pos budget.degreePositive (by omega) positiveIndex within
  have gainPositive : 0 < (budgetNormalizedExcess G d a S • jump d (m - 1) 1).coeff k := by
    rw [Polynomial.coeff_smul, smul_eq_mul]
    exact mul_pos ePos jumpPositive
  have strictDerivative : 0 <
      (derivative (envelope d m (budgetSurplus G a S) - residualIndependencePolynomial G S)).coeff k :=
    calc
      0 < (C - derivative (residualIndependencePolynomial G S)).coeff k +
          (budgetNormalizedExcess G d a S • jump d (m - 1) 1).coeff k :=
        add_pos_of_nonneg_of_pos childrenNonnegative gainPositive
      _ ≤ _ := by simpa only [Polynomial.coeff_add, C] using numeric k
  rw [Polynomial.coeff_derivative, Polynomial.coeff_sub,
    residualIndependencePolynomial_coeff] at strictDerivative
  exact sub_pos.1 (pos_of_mul_pos_left strictDerivative (by positivity))

/-- The exact local positive-excess strictness statement (D), including (m=d). -/
theorem edge_budget_strict_of_positive_excess (S : Finset V) {d a m t : ℕ}
    (budget : EdgeBudgetHypotheses G d a) (independent : G.IsIndepSet (S : Set V))
    (slotValue : budgetSlots a S = (m : ℤ)) (enoughSlots : d ≤ m)
    (nonnegative : 0 ≤ budgetSurplus G a S) (excessPositive : 0 < edgeBudgetExcess G d a S)
    (atLeastTwo : 2 ≤ t) (within : t ≤ m) :
    (extensionCount G S t : ℚ) < (envelope d m (budgetSurplus G a S)).coeff t := by
  by_cases base : m = d
  · subst m
    exact edge_budget_strict_at_base G S budget independent slotValue nonnegative excessPositive
      atLeastTwo within
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show t ≠ 0 by omega)
    exact edge_budget_strict_above_base G S budget independent slotValue (by omega) nonnegative
      excessPositive (by omega) (by omega)

end KiwiLean.R549
