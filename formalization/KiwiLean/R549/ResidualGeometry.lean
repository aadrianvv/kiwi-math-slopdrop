import KiwiLean.R549.FiniteCounting
import Mathlib.Algebra.Order.Field.Rat

/-!
# The finite residual geometry behind the Kahn induction

The exposure counts are the actual finite graph counts. Only the slots,
surplus and degree-accounting input are abstract, so the same induction
applies to regular graphs and the nonregular edge-budget specialization.
-/

open scoped BigOperators
open Finset

namespace KiwiLean.R549

variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

/-- The state facts used by the bound, with no regularity or even-order hypothesis. -/
structure ResidualGeometry (d : ℕ) (slot x : Finset V → ℤ) : Prop where
  state_bounds (S : Finset V) (independent : G.IsIndepSet (S : Set V)) :
    0 ≤ slot S ∧ -slot S ≤ x S ∧ x S ≤ slot S
  residual_size (S : Finset V) (independent : G.IsIndepSet (S : Set V)) :
    ((residual G S).card : ℤ) = slot S + x S
  degree_lower (S : Finset V) (independent : G.IsIndepSet (S : Set V)) :
    2 * (d : ℤ) * x S ≤ (↑(∑ v ∈ residual G S, residualDegree G S v) : ℤ)
  degree_le (S : Finset V) (v : V) : residualDegree G S v ≤ d
  support_zero (S : Finset V) (independent : G.IsIndepSet (S : Set V)) {t : ℕ}
      (large : slot S < (t : ℤ)) : extensionCount G S t = 0
  slot_insert (S : Finset V) {v : V} (new : v ∉ S) : slot (insert v S) = slot S - 1
  surplus_insert (S : Finset V) (independent : G.IsIndepSet (S : Set V)) {v : V}
      (available : v ∈ residual G S) :
    x (insert v S) = x S - residualDegree G S v

/-- The abstract slots and surplus recover exactly the earlier regular graph specialization. -/
theorem regularResidualGeometry {d : ℕ} (positive : 0 < d) (regular : G.IsRegularOfDegree d)
    (evenOrder : 2 ∣ Fintype.card V) : ResidualGeometry G d slots (surplus G) where
  state_bounds S independent := state_bounds G S positive regular independent evenOrder
  residual_size S _ := by unfold surplus; omega
  degree_lower S independent := twice_surplus_le_residual_degree G S regular independent evenOrder
  degree_le S v := residualDegree_le G S regular v
  support_zero := by
    intro S independent t large
    exact extensionCount_eq_zero_of_slots_lt G S positive regular independent large
  slot_insert := by
    intro S v new
    exact slots_insert S new
  surplus_insert := by
    intro S _ v available
    exact surplus_insert G S available

private theorem multiply_choose_by_size_general (m t : ℕ) (ht : 0 < t) :
    t * m.choose t = m * (m - 1).choose (t - 1) := by
  cases t with
  | zero => omega
  | succ k =>
      cases m with
      | zero => simp
      | succ m =>
          simpa [Nat.succ_eq_add_one, Nat.mul_comm] using (Nat.add_one_mul_choose_eq m k).symm

private theorem weighted_choose_mono_general {r m t : ℕ} (hr : r ≤ m) (ht : 0 < t) :
    m * r.choose t ≤ r * m.choose t := by
  have reducedMonotone : (r - 1).choose (t - 1) ≤ (m - 1).choose (t - 1) :=
    Nat.choose_le_choose _ (Nat.sub_le_sub_right hr 1)
  apply Nat.le_of_mul_le_mul_left _ ht
  calc
    t * (m * r.choose t) = m * (t * r.choose t) := by ac_rfl
    _ = m * (r * (r - 1).choose (t - 1)) := by rw [multiply_choose_by_size_general r t ht]
    _ ≤ m * (r * (m - 1).choose (t - 1)) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ reducedMonotone)
    _ = r * (m * (m - 1).choose (t - 1)) := by ac_rfl
    _ = r * (t * m.choose t) := by rw [← multiply_choose_by_size_general m t ht]
    _ = t * (r * m.choose t) := by ac_rfl

variable {d : ℕ} {slot x : Finset V → ℤ}

/-- The child-size average in the dense branch of the base range. -/
theorem sum_child_residual_card_le_of_geometry (geometry : ResidualGeometry G d slot x)
    (S : Finset V) {m : ℕ} (independent : G.IsIndepSet (S : Set V))
    (slotValue : slot S = (m : ℤ)) (positiveSlots : 0 < m) (smallSlots : m ≤ d)
    (manyAvailable : m < (residual G S).card) :
    (∑ v ∈ residual G S, (residual G (insert v S)).card) ≤
      (residual G S).card * (m - 1) := by
  let R := residual G S
  change m < R.card at manyAvailable
  change (∑ v ∈ R, (residual G (insert v S)).card) ≤ R.card * (m - 1)
  have size : (R.card : ℤ) = (m : ℤ) + x S := (geometry.residual_size S independent).trans
    (congrArg (fun z : ℤ => z + x S) slotValue)
  have gap : x S = (↑(R.card - m : ℕ) : ℤ) := by omega
  have rightBound : x S ≤ (m : ℤ) := (geometry.state_bounds S independent).2.2.trans_eq slotValue
  have fewEnough : (R.card : ℤ) ≤ 2 * (d : ℤ) := by omega
  have incidenceLower :
      (R.card : ℤ) * (↑(R.card - m : ℕ) : ℤ) ≤
        (↑(∑ v ∈ R, residualDegree G S v) : ℤ) :=
    calc
      (R.card : ℤ) * (↑(R.card - m : ℕ) : ℤ) ≤
          (2 * (d : ℤ)) * (↑(R.card - m : ℕ) : ℤ) :=
        mul_le_mul_of_nonneg_right fewEnough (by positivity)
      _ ≤ _ := by
        rw [← gap]
        exact geometry.degree_lower S independent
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

/-- General form of (5), cleared of its denominator. The graph need not be regular. -/
theorem base_range_scaled_of_geometry (geometry : ResidualGeometry G d slot x)
    (S : Finset V) {m t : ℕ} (independent : G.IsIndepSet (S : Set V))
    (slotValue : slot S = (m : ℤ)) (smallSlots : m ≤ d) (positiveSize : 0 < t) :
    m * extensionCount G S t ≤ (residual G S).card * m.choose t := by
  induction m using Nat.strong_induction_on generalizing S t with
  | h m inductionHypothesis =>
    by_cases tooLarge : m < t
    · have hLarge : slot S < (t : ℤ) := by rw [slotValue]; exact_mod_cast tooLarge
      rw [geometry.support_zero S independent hLarge, Nat.mul_zero]
      exact Nat.zero_le _
    let R := residual G S
    by_cases fewAvailable : R.card ≤ m
    · exact
        (Nat.mul_le_mul_left m (extensionCount_le_choose G S t)).trans
          (weighted_choose_mono_general fewAvailable positiveSize)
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
      have childSlotValue : slot (insert v S) = (↑(m - 1 : ℕ) : ℤ) := by
        rw [geometry.slot_insert S ((mem_residual G).1 hv).1, slotValue]
        omega
      exact inductionHypothesis (m - 1) (by omega) (insert v S) childIndependent
        childSlotValue (by omega) (by omega)
    have childSizes : (∑ v ∈ R, (residual G (insert v S)).card) ≤ R.card * (m - 1) :=
      sum_child_residual_card_le_of_geometry G geometry S independent slotValue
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
      _ = R.card * (t * m.choose t) := by rw [← multiply_choose_by_size_general m t positiveSize]
      _ = t * (R.card * m.choose t) := by ac_rfl

/-- The literal `r/m` bound for each positive coefficient through the base range. -/
theorem base_range_ratio_of_geometry (geometry : ResidualGeometry G d slot x)
    (S : Finset V) {m t : ℕ} (independent : G.IsIndepSet (S : Set V))
    (slotValue : slot S = (m : ℤ)) (positiveSlots : 0 < m) (smallSlots : m ≤ d)
    (positiveSize : 0 < t) :
    (extensionCount G S t : ℚ) ≤ ((residual G S).card : ℚ) / m * (m.choose t : ℚ) := by
  have scaled :
      (m : ℚ) * (extensionCount G S t : ℚ) ≤ ((residual G S).card : ℚ) * (m.choose t : ℚ) := by
    exact_mod_cast base_range_scaled_of_geometry G geometry S independent slotValue
      smallSlots positiveSize
  have denominatorPositive : (0 : ℚ) < m := by exact_mod_cast positiveSlots
  calc
    (extensionCount G S t : ℚ) ≤ ((residual G S).card : ℚ) * (m.choose t : ℚ) / m :=
      (le_div_iff₀ denominatorPositive).2 (by simpa [mul_comm] using scaled)
    _ = _ := by ring

end KiwiLean.R549
