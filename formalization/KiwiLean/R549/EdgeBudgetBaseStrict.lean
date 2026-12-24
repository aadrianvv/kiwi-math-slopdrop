import KiwiLean.R549.EdgeBudgetUpperBound
import KiwiLean.R549.EnvelopeStrict
import KiwiLean.R549.ResidualPolynomial

/-!
# Positive edge excess makes the envelope bound strict

This is (D) in EDGE-BUDGET.md. Above the base range the derivative keeps the
exact excess in the chord. At the base, the exact excess makes the average
child-size estimate strict, including when `r=m=d`.
-/

open scoped BigOperators Polynomial
open Finset Polynomial

namespace KiwiLean.R549

variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

/-- At nonnegative surplus, any strictly positive excess over the residual
degree lower bound makes the entire child cardinality budget strict.
The proof also covers zero surplus, rather than needing `r>m`. -/
theorem sum_child_residual_card_lt_of_strict_mass {d : ℕ} {slot x : Finset V → ℤ}
    (geometry : ResidualGeometry G d slot x) (S : Finset V) {m : ℕ}
    (independent : G.IsIndepSet (S : Set V)) (slotValue : slot S = (m : ℤ))
    (positiveSlots : 0 < m) (smallSlots : m ≤ d) (nonnegative : 0 ≤ x S)
    (strictMass : 2 * (d : ℤ) * x S < (↑(∑ v ∈ residual G S, residualDegree G S v) : ℤ)) :
    (∑ v ∈ residual G S, (residual G (insert v S)).card) <
      (residual G S).card * (m - 1) := by
  let R := residual G S
  change (∑ v ∈ R, (residual G (insert v S)).card) < R.card * (m - 1)
  have size := geometry.residual_size S independent
  rw [slotValue] at size
  change (R.card : ℤ) = (m : ℤ) + x S at size
  have right : x S ≤ (m : ℤ) := (geometry.state_bounds S independent).2.2.trans_eq slotValue
  have gap : x S = (↑(R.card - m : ℕ) : ℤ) := by omega
  have ceiling : (R.card : ℤ) ≤ 2 * (d : ℤ) := by omega
  have degreesGreaterZ : (R.card : ℤ) * (↑(R.card - m : ℕ) : ℤ) <
      (↑(∑ v ∈ R, residualDegree G S v) : ℤ) := by
    rw [← gap]
    exact (mul_le_mul_of_nonneg_right ceiling nonnegative).trans_lt strictMass
  have degreesGreater : R.card * (R.card - m) < ∑ v ∈ R, residualDegree G S v := by
    exact_mod_cast degreesGreaterZ
  have cardinalLedger :
      (∑ v ∈ R, (residual G (insert v S)).card) + (∑ v ∈ R, residualDegree G S v) =
        R.card * (R.card - 1) := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_const_nat
    intro v hv
    have child := residual_card_insert_add G S hv
    change (residual G (insert v S)).card + 1 + residualDegree G S v = R.card at child
    omega
  have expenditure : R.card - 1 = (m - 1) + (R.card - m) := by omega
  rw [expenditure, Nat.mul_add] at cardinalLedger
  omega

/-- The strict form of (5), cleared of its denominator, from actual child counts. -/
theorem base_range_scaled_strict_of_mass {d : ℕ} {slot x : Finset V → ℤ}
    (geometry : ResidualGeometry G d slot x) (S : Finset V) {m t : ℕ}
    (independent : G.IsIndepSet (S : Set V)) (slotValue : slot S = (m : ℤ))
    (smallSlots : m ≤ d) (nonnegative : 0 ≤ x S)
    (strictMass : 2 * (d : ℤ) * x S < (↑(∑ v ∈ residual G S, residualDegree G S v) : ℤ))
    (atLeastTwo : 2 ≤ t) (within : t ≤ m) :
    m * extensionCount G S t < (residual G S).card * m.choose t := by
  let R := residual G S
  have childBounds : ∀ v ∈ R,
      (m - 1) * extensionCount G (insert v S) (t - 1) ≤
        (residual G (insert v S)).card * (m - 1).choose (t - 1) := by
    intro v hv
    have childIndependent := independent_insert_of_mem_residual G independent hv
    have childSlots : slot (insert v S) = (↑(m - 1 : ℕ) : ℤ) := by
      rw [geometry.slot_insert S ((mem_residual G).1 hv).1, slotValue]
      omega
    exact base_range_scaled_of_geometry G geometry _ childIndependent childSlots
      (by omega) (by omega)
  have childSizeStrict : (∑ v ∈ R, (residual G (insert v S)).card) < R.card * (m - 1) :=
    sum_child_residual_card_lt_of_strict_mass G geometry S independent slotValue
      (by omega) smallSlots nonnegative strictMass
  have choosePositive : 0 < (m - 1).choose (t - 1) := Nat.choose_pos (by omega)
  have marked : t * extensionCount G S t = ∑ v ∈ R, extensionCount G (insert v S) (t - 1) := by
    have count := marked_extension_count G S (t - 1)
    rwa [Nat.sub_add_cancel (by omega : 1 ≤ t)] at count
  have derivativeScaled : (m - 1) * (t * extensionCount G S t) <
      (m - 1) * (R.card * (m - 1).choose (t - 1)) := by
    rw [marked, Finset.mul_sum]
    calc
      (∑ v ∈ R, (m - 1) * extensionCount G (insert v S) (t - 1)) ≤
          ∑ v ∈ R, (residual G (insert v S)).card * (m - 1).choose (t - 1) :=
        Finset.sum_le_sum childBounds
      _ = (∑ v ∈ R, (residual G (insert v S)).card) * (m - 1).choose (t - 1) :=
        by rw [Finset.sum_mul]
      _ < (R.card * (m - 1)) * (m - 1).choose (t - 1) :=
        mul_lt_mul_of_pos_right childSizeStrict choosePositive
      _ = (m - 1) * (R.card * (m - 1).choose (t - 1)) := by ac_rfl
  have derivativeStrict : t * extensionCount G S t < R.card * (m - 1).choose (t - 1) := by
    by_contra notStrict
    exact (not_le_of_gt derivativeScaled)
      (Nat.mul_le_mul_left _ (Nat.le_of_not_gt notStrict))
  have chooseIdentity : m * (m - 1).choose (t - 1) = t * m.choose t := by
    obtain ⟨m', hm⟩ := Nat.exists_eq_succ_of_ne_zero (show m ≠ 0 by omega)
    obtain ⟨t', ht⟩ := Nat.exists_eq_succ_of_ne_zero (show t ≠ 0 by omega)
    rw [hm, ht]
    simpa [Nat.succ_eq_add_one, Nat.mul_comm] using Nat.add_one_mul_choose_eq m' t'
  have scaled : t * (m * extensionCount G S t) < t * (R.card * m.choose t) :=
    calc
      t * (m * extensionCount G S t) = m * (t * extensionCount G S t) := by ac_rfl
      _ < m * (R.card * (m - 1).choose (t - 1)) :=
        mul_lt_mul_of_pos_left derivativeStrict (by omega)
      _ = R.card * (m * (m - 1).choose (t - 1)) := by ac_rfl
      _ = R.card * (t * m.choose t) := by rw [chooseIdentity]
      _ = t * (R.card * m.choose t) := by ac_rfl
  by_contra notStrict
  exact (not_le_of_gt scaled) (Nat.mul_le_mul_left _ (Nat.le_of_not_gt notStrict))

private theorem strict_budget_mass (S : Finset V) {d a : ℕ}
    (independent : G.IsIndepSet (S : Set V)) (excessPositive : 0 < edgeBudgetExcess G d a S) :
    2 * (d : ℤ) * budgetSurplus G a S <
      (↑(∑ v ∈ residual G S, residualDegree G S v) : ℤ) := by
  rw [budget_residual_degree_identity G S d a independent]
  exact lt_add_of_pos_right _ (by positivity)

/-- The base (m=d) of (D), encompassing both (r=m) and (r>m). -/
theorem edge_budget_strict_at_base (S : Finset V) {d a t : ℕ}
    (budget : EdgeBudgetHypotheses G d a) (independent : G.IsIndepSet (S : Set V))
    (slotValue : budgetSlots a S = (d : ℤ)) (nonnegative : 0 ≤ budgetSurplus G a S)
    (excessPositive : 0 < edgeBudgetExcess G d a S) (atLeastTwo : 2 ≤ t) (within : t ≤ d) :
    (extensionCount G S t : ℚ) < (envelope d d (budgetSurplus G a S)).coeff t := by
  have strictNat := base_range_scaled_strict_of_mass G (edgeBudgetResidualGeometry G budget)
    S independent slotValue le_rfl nonnegative (strict_budget_mass G S independent excessPositive)
    atLeastTwo within
  have strictQ : (d : ℚ) * (extensionCount G S t : ℚ) <
      ((residual G S).card : ℚ) * (d.choose t : ℚ) := by exact_mod_cast strictNat
  have dPos : (0 : ℚ) < d := by exact_mod_cast budget.degreePositive
  have sizeZ := budget_residual_card_eq_slots_add_surplus G a S independent
  rw [slotValue] at sizeZ
  have size : ((residual G S).card : ℚ) = (d : ℚ) + (budgetSurplus G a S : ℚ) := by
    exact_mod_cast sizeZ
  have xUpper : budgetSurplus G a S ≤ (d : ℤ) :=
    (budget_state_bounds G S budget independent).2.2.trans_eq slotValue
  rw [envelope_base_coeff budget.degreePositive (by omega : t ≠ 0) _ xUpper]
  calc
    (extensionCount G S t : ℚ) < ((residual G S).card : ℚ) * (d.choose t : ℚ) / d :=
      (lt_div_iff₀ dPos).2 (by simpa only [mul_comm] using strictQ)
    _ = _ := by
      rw [size]
      field_simp [dPos.ne']

end KiwiLean.R549
