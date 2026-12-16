import KiwiLean.R549.FiniteCounting
import Mathlib.Algebra.Order.Field.Rat

/-!
# Kahn's fixed-size bound: the concrete base range

The graph-counting induction in §3 of R549's `PROOF.md`. We first prove
(5) after clearing the denominator `m`, using the actual finite graph counts.
-/

open scoped BigOperators
open Finset

namespace KiwiLean.R549

/-- Count a marked element of a `t`-subset of an `m`-element set. -/
private theorem multiply_choose_by_size (m t : ℕ) (ht : 0 < t) :
    t * m.choose t = m * (m - 1).choose (t - 1) := by
  cases t with
  | zero => omega
  | succ k =>
      cases m with
      | zero => simp
      | succ m =>
          simpa [Nat.succ_eq_add_one, Nat.mul_comm] using (Nat.add_one_mul_choose_eq m k).symm

/-- At fixed positive subset size, the count per vertex increases with the size of the ground set. -/
private theorem weighted_choose_mono {r m t : ℕ} (hr : r ≤ m) (ht : 0 < t) :
    m * r.choose t ≤ r * m.choose t := by
  have reducedMonotone : (r - 1).choose (t - 1) ≤ (m - 1).choose (t - 1) :=
    Nat.choose_le_choose _ (Nat.sub_le_sub_right hr 1)
  apply Nat.le_of_mul_le_mul_left _ ht
  calc
    t * (m * r.choose t) = m * (t * r.choose t) := by ac_rfl
    _ = m * (r * (r - 1).choose (t - 1)) := by rw [multiply_choose_by_size r t ht]
    _ ≤ m * (r * (m - 1).choose (t - 1)) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ reducedMonotone)
    _ = r * (m * (m - 1).choose (t - 1)) := by ac_rfl
    _ = r * (t * m.choose t) := by rw [← multiply_choose_by_size m t ht]
    _ = t * (r * m.choose t) := by ac_rfl

variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

/-- In a base state with `r>m`, the total number of available vertices in the children
is at most `r(m-1)`. The incidence bound pays for the excess `r-m` at each vertex. -/
theorem sum_child_residual_card_le (S : Finset V) {d m : ℕ}
    (positive : 0 < d) (regular : G.IsRegularOfDegree d)
    (independent : G.IsIndepSet (S : Set V)) (evenOrder : 2 ∣ Fintype.card V)
    (slotValue : slots S = (m : ℤ)) (positiveSlots : 0 < m) (smallSlots : m ≤ d)
    (manyAvailable : m < (residual G S).card) :
    (∑ v ∈ residual G S, (residual G (insert v S)).card) ≤
      (residual G S).card * (m - 1) := by
  let R := residual G S
  change m < R.card at manyAvailable
  change (∑ v ∈ R, (residual G (insert v S)).card) ≤ R.card * (m - 1)
  have gap : surplus G S = (↑(R.card - m : ℕ) : ℤ) := by
    unfold surplus
    rw [slotValue]
    change (R.card : ℤ) - (m : ℤ) = ↑(R.card - m)
    omega
  have fewEnough : (R.card : ℤ) ≤ 2 * (d : ℤ) := by
    have rightBound := (state_bounds G S positive regular independent evenOrder).2.2
    unfold surplus at rightBound
    rw [slotValue] at rightBound
    change (R.card : ℤ) - (m : ℤ) ≤ (m : ℤ) at rightBound
    omega
  have incidenceLower :
      (R.card : ℤ) * (↑(R.card - m : ℕ) : ℤ) ≤
        (↑(∑ v ∈ R, residualDegree G S v) : ℤ) :=
    calc
      (R.card : ℤ) * (↑(R.card - m : ℕ) : ℤ) ≤
          (2 * (d : ℤ)) * (↑(R.card - m : ℕ) : ℤ) :=
        mul_le_mul_of_nonneg_right fewEnough (by positivity)
      _ ≤ _ := by
        rw [← gap]
        exact twice_surplus_le_residual_degree G S regular independent evenOrder
  have degreeBudget : R.card * (R.card - m) ≤ ∑ v ∈ R, residualDegree G S v := by
    exact_mod_cast incidenceLower
  have totalLedger :
      (∑ v ∈ R, (residual G (insert v S)).card) + (∑ v ∈ R, residualDegree G S v) =
        R.card * (R.card - 1) := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_const_nat
    intro v hv
    have child := residual_card_insert_add G S hv
    change (residual G (insert v S)).card + 1 + residualDegree G S v = R.card at child
    omega
  have splitBudget : R.card - 1 = (m - 1) + (R.card - m) := by omega
  rw [splitBudget, Nat.mul_add] at totalLedger
  omega

/-- The actual R549 base-range bound (5), cleared of its denominator.
It extends to `m=0` and every positive coefficient index. -/
theorem base_range_scaled (S : Finset V) {d m t : ℕ}
    (positive : 0 < d) (regular : G.IsRegularOfDegree d)
    (independent : G.IsIndepSet (S : Set V)) (evenOrder : 2 ∣ Fintype.card V)
    (slotValue : slots S = (m : ℤ)) (smallSlots : m ≤ d) (positiveSize : 0 < t) :
    m * extensionCount G S t ≤ (residual G S).card * m.choose t := by
  induction m using Nat.strong_induction_on generalizing S t with
  | h m inductionHypothesis =>
    by_cases tooLarge : m < t
    · have hLarge : slots S < (t : ℤ) := by rw [slotValue]; exact_mod_cast tooLarge
      rw [extensionCount_eq_zero_of_slots_lt G S positive regular independent hLarge, Nat.mul_zero]
      exact Nat.zero_le _
    let R := residual G S
    by_cases fewAvailable : R.card ≤ m
    · exact
        (Nat.mul_le_mul_left m (extensionCount_le_choose G S t)).trans
          (weighted_choose_mono fewAvailable positiveSize)
    by_cases singleton : t = 1
    · subst t
      rw [extensionCount_one, Nat.choose_one_right, Nat.mul_comm]
    have positiveSlots : 0 < m := by omega
    have childSlotsPositive : 0 < m - 1 := by omega
    have childBounds : ∀ v ∈ R,
        (m - 1) * extensionCount G (insert v S) (t - 1) ≤
          (residual G (insert v S)).card * (m - 1).choose (t - 1) := by
      intro v hv
      have childIndependent := independent_insert_of_mem_residual G independent hv
      have childSlotValue : slots (insert v S) = (↑(m - 1 : ℕ) : ℤ) := by
        rw [slots_insert S ((mem_residual G).1 hv).1, slotValue]
        omega
      exact inductionHypothesis (m - 1) (by omega) (insert v S) childIndependent
        childSlotValue (by omega) (by omega)
    have childSizes : (∑ v ∈ R, (residual G (insert v S)).card) ≤ R.card * (m - 1) :=
      sum_child_residual_card_le G S positive regular independent evenOrder slotValue
        positiveSlots smallSlots (Nat.lt_of_not_ge fewAvailable)
    have marked : t * extensionCount G S t = ∑ v ∈ R, extensionCount G (insert v S) (t - 1) := by
      have count := marked_extension_count G S (t - 1)
      rwa [Nat.sub_add_cancel positiveSize] at count
    have derivativeScaled : (m - 1) * (t * extensionCount G S t) ≤
        (m - 1) * (R.card * (m - 1).choose (t - 1)) := by
      rw [marked, Finset.mul_sum]
      calc
        (∑ v ∈ R, (m - 1) * extensionCount G (insert v S) (t - 1)) ≤
            ∑ v ∈ R, (residual G (insert v S)).card * (m - 1).choose (t - 1) :=
          Finset.sum_le_sum childBounds
        _ = (∑ v ∈ R, (residual G (insert v S)).card) * (m - 1).choose (t - 1) :=
          by rw [Finset.sum_mul]
        _ ≤ (R.card * (m - 1)) * (m - 1).choose (t - 1) :=
          Nat.mul_le_mul_right _ childSizes
        _ = (m - 1) * (R.card * (m - 1).choose (t - 1)) := by ac_rfl
    have derivativeBound : t * extensionCount G S t ≤ R.card * (m - 1).choose (t - 1) :=
      Nat.le_of_mul_le_mul_left derivativeScaled childSlotsPositive
    apply Nat.le_of_mul_le_mul_left _ positiveSize
    calc
      t * (m * extensionCount G S t) = m * (t * extensionCount G S t) := by ac_rfl
      _ ≤ m * (R.card * (m - 1).choose (t - 1)) := Nat.mul_le_mul_left m derivativeBound
      _ = R.card * (m * (m - 1).choose (t - 1)) := by ac_rfl
      _ = R.card * (t * m.choose t) := by rw [← multiply_choose_by_size m t positiveSize]
      _ = t * (R.card * m.choose t) := by ac_rfl

/-- The rational form of R549 (5), with the original factor `r/m`. -/
theorem base_range_ratio (S : Finset V) {d m t : ℕ}
    (positive : 0 < d) (regular : G.IsRegularOfDegree d)
    (independent : G.IsIndepSet (S : Set V)) (evenOrder : 2 ∣ Fintype.card V)
    (slotValue : slots S = (m : ℤ)) (positiveSlots : 0 < m) (smallSlots : m ≤ d)
    (positiveSize : 0 < t) :
    (extensionCount G S t : ℚ) ≤ ((residual G S).card : ℚ) / m * (m.choose t : ℚ) := by
  have scaled :
      (m : ℚ) * (extensionCount G S t : ℚ) ≤ ((residual G S).card : ℚ) * (m.choose t : ℚ) := by
    exact_mod_cast base_range_scaled G S positive regular independent evenOrder slotValue
      smallSlots positiveSize
  have denominatorPositive : (0 : ℚ) < m := by exact_mod_cast positiveSlots
  calc
    (extensionCount G S t : ℚ) ≤ ((residual G S).card : ℚ) * (m.choose t : ℚ) / m :=
      (le_div_iff₀ denominatorPositive).2 (by simpa [mul_comm] using scaled)
    _ = _ := by ring

end KiwiLean.R549
