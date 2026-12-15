import KiwiLean.R549.BaseRange
import KiwiLean.R549.EnvelopeBridge
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Algebra.BigOperators.Field

/-!
# Kahn's fixed-size bound: graph induction for the residual envelope

This module consumes an envelope through its exact coefficient properties.
The finite graph counting, base-range induction, and chord summation are genuine imports.
The analytic/algebraic facts about the particular envelope are explicit in `EnvelopeFacts`.
-/

open scoped BigOperators Polynomial
open Finset Polynomial

namespace KiwiLean.R549

/-- Required facts about the polynomial envelope for a fixed degree `d`.
The argument of the envelope indexed by `m` is the integer surplus. -/
structure EnvelopeFacts (d : ℕ) (H : ℕ → ℤ → ℚ[X]) : Prop where
  constant_coeff (m : ℕ) (x : ℤ) : (H m x).coeff 0 = 1
  base_coeff {t : ℕ} (ht : t ≠ 0) (x : ℤ) (hx : x ≤ (d : ℤ)) :
    (H d x).coeff t = (1 + (x : ℚ) / d) * (d.choose t : ℚ)
  negative_coeff {m : ℕ} (hm : d ≤ m) (x : ℤ) (hlo : -(d : ℤ) ≤ x) (hhi : x ≤ 0) (t : ℕ) :
    (((1 + X : ℚ[X]) ^ ((m : ℤ) + x).toNat).coeff t) ≤ (H m x).coeff t
  monotone_coeff {m : ℕ} (hm : d ≤ m) {a b : ℤ}
      (alo : -(d : ℤ) ≤ a) (ab : a ≤ b) (bhi : b ≤ (m : ℤ)) (t : ℕ) :
    (H m a).coeff t ≤ (H m b).coeff t
  chord_coeff {m : ℕ} (hm : d ≤ m) (x ell : ℤ) (hx : 0 ≤ x) (hxm : x ≤ (m : ℤ))
      (ell0 : 0 ≤ ell) (elld : ell ≤ (d : ℤ)) (t : ℕ) :
    (H m (x - ell)).coeff t ≤
      (((1 - (ell : ℚ) / d) • H m x) + (((ell : ℚ) / d) • H m (x - (d : ℤ)))).coeff t
  one_step_coeff {m : ℕ} (hm : d < m) {x : ℤ}
      (hx : 0 ≤ x) (hxm : x ≤ (m : ℤ)) (t : ℕ) :
    ((((m : ℚ) - (x : ℚ)) • H (m - 1) x) +
        ((2 * (x : ℚ)) • H (m - 1) (x - (d : ℤ)))).coeff t ≤
      (derivative (H m x)).coeff t
  lattice_endpoint (j : ℕ) :
    H (j * d) (↑(j * d : ℕ) : ℤ) = ((2 : ℚ[X]) * (1 + X) ^ d - 1) ^ j

variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

/-- Cast of the defining equation `r = m+x` into the coefficient field. -/
private theorem residual_card_cast (S : Finset V) {m : ℕ} (slotValue : slots S = (m : ℤ)) :
    ((residual G S).card : ℚ) = (m : ℚ) + (surplus G S : ℚ) := by
  have hz : ((residual G S).card : ℤ) = (m : ℤ) + surplus G S := by
    unfold surplus
    rw [slotValue]
    omega
  exact_mod_cast hz

/-- Count child coefficients using the chord, except at `x=m` where every
valid child already has the lower endpoint. This never needs an envelope
bound at a child coordinate beyond its domain. -/
theorem sum_child_counts_le_envelope_chord (S : Finset V) {d m t : ℕ}
    (positive : 0 < d) (regular : G.IsRegularOfDegree d)
    (independent : G.IsIndepSet (S : Set V)) (evenOrder : 2 ∣ Fintype.card V)
    (slotValue : slots S = (m : ℤ)) (largeSlots : d < m)
    (nonnegativeSurplus : 0 ≤ surplus G S)
    {H : ℕ → ℤ → ℚ[X]} (facts : EnvelopeFacts d H)
    (childBounds : ∀ v ∈ residual G S,
      (extensionCount G (insert v S) t : ℚ) ≤ (H (m - 1) (surplus G (insert v S))).coeff t) :
    (∑ v ∈ residual G S, (extensionCount G (insert v S) t : ℚ)) ≤
      ((m : ℚ) - (surplus G S : ℚ)) * (H (m - 1) (surplus G S)).coeff t +
        2 * (surplus G S : ℚ) * (H (m - 1) (surplus G S - (d : ℤ))).coeff t := by
  let R := residual G S
  let x := surplus G S
  let value := fun v => (extensionCount G (insert v S) t : ℚ)
  let lo := (H (m - 1) (x - (d : ℤ))).coeff t
  let hi := (H (m - 1) x).coeff t
  change (∑ v ∈ R, value v) ≤ ((m : ℚ) - (x : ℚ)) * hi + 2 * (x : ℚ) * lo
  change 0 ≤ x at nonnegativeSurplus
  have size := residual_card_cast G S slotValue
  change (R.card : ℚ) = (m : ℚ) + (x : ℚ) at size
  have xUpper : x ≤ (m : ℤ) := by
    have := (state_bounds G S positive regular independent evenOrder).2.2
    simpa [x, slotValue] using this
  by_cases endpoint : x = (m : ℤ)
  · have endpointQ : (x : ℚ) = m := by exact_mod_cast endpoint
    have allAtLower : ∀ v ∈ R, value v ≤ lo := by
      intro v hv
      have degree := residualDegree_eq_at_right_endpoint G S regular independent evenOrder
        (endpoint.trans slotValue.symm) hv
      have childCoordinate := surplus_insert G S hv
      rw [degree] at childCoordinate
      simpa only [value, lo, x, childCoordinate] using childBounds v hv
    calc
      (∑ v ∈ R, value v) ≤ ∑ _v ∈ R, lo := Finset.sum_le_sum allAtLower
      _ = (R.card : ℚ) * lo := by simp
      _ = ((m : ℚ) - (x : ℚ)) * hi + 2 * (x : ℚ) * lo := by
        rw [size, endpointQ]
        ring
  · have childLarge : d ≤ m - 1 := by omega
    have childXUpper : x ≤ (↑(m - 1 : ℕ) : ℤ) := by omega
    have endpointOrder : lo ≤ hi :=
      facts.monotone_coeff (a := x - (d : ℤ)) (b := x) childLarge
        (by omega) (by omega) childXUpper t
    let weight := fun v => (residualDegree G S v : ℚ) / d
    have chordForEachChild : ∀ v ∈ R, value v ≤ (1 - weight v) * hi + weight v * lo := by
      intro v hv
      let ell := residualDegree G S v
      have ellLower : (0 : ℤ) ≤ ell := by positivity
      have ellUpper : (ell : ℤ) ≤ (d : ℤ) := by
        exact_mod_cast residualDegree_le G S regular v
      have childCoordinate : surplus G (insert v S) = x - (ell : ℤ) :=
        surplus_insert G S hv
      have chord := facts.chord_coeff childLarge x (ell : ℤ) nonnegativeSurplus childXUpper
        ellLower ellUpper t
      have count := childBounds v hv
      rw [childCoordinate] at count
      exact count.trans (by
        simpa only [Polynomial.coeff_add, Polynomial.coeff_smul, smul_eq_mul,
          Int.cast_natCast, weight, ell, hi, lo] using chord)
    have incidenceBound : 2 * (d : ℚ) * (x : ℚ) ≤ ∑ v ∈ R, (residualDegree G S v : ℚ) := by
      exact_mod_cast twice_surplus_le_residual_degree G S regular independent evenOrder
    have lowerMass : 2 * (x : ℚ) ≤ ∑ v ∈ R, weight v := by
      have denominator : (0 : ℚ) < d := by exact_mod_cast positive
      change 2 * (x : ℚ) ≤ ∑ v ∈ R, (residualDegree G S v : ℚ) / d
      rw [← Finset.sum_div]
      apply (le_div_iff₀ denominator).2
      calc
        2 * (x : ℚ) * (d : ℚ) = 2 * (d : ℚ) * (x : ℚ) := by ring
        _ ≤ _ := incidenceBound
    calc
      (∑ v ∈ R, value v) ≤ ((R.card : ℚ) - 2 * (x : ℚ)) * hi + 2 * (x : ℚ) * lo :=
        sum_chord_le_of_lower_mass R value weight lo hi _ endpointOrder chordForEachChild lowerMass
      _ = ((m : ℚ) - (x : ℚ)) * hi + 2 * (x : ℚ) * lo := by
        rw [size]
        ring

/-- The induction for a genuine graph exposure state. Only the stated envelope
facts, rather than a concrete envelope, are assumed. -/
theorem extensionCount_le_envelope (S : Finset V) {d m : ℕ}
    (positive : 0 < d) (regular : G.IsRegularOfDegree d) (independent : G.IsIndepSet (S : Set V))
    (evenOrder : 2 ∣ Fintype.card V) (slotValue : slots S = (m : ℤ)) (enoughSlots : d ≤ m)
    (inDomain : -(d : ℤ) ≤ surplus G S)
    {H : ℕ → ℤ → ℚ[X]} (facts : EnvelopeFacts d H) (t : ℕ) :
    (extensionCount G S t : ℚ) ≤ (H m (surplus G S)).coeff t := by
  induction m using Nat.strong_induction_on generalizing S t with
  | h m inductionHypothesis =>
    have surplusUpper : surplus G S ≤ (m : ℤ) :=
      (state_bounds G S positive regular independent evenOrder).2.2.trans_eq slotValue
    by_cases zeroSize : t = 0
    · subst t
      rw [extensionCount_zero, facts.constant_coeff]
      norm_num
    by_cases base : m = d
    · subst m
      have ratio := base_range_ratio G S positive regular independent evenOrder slotValue
        positive le_rfl (Nat.pos_of_ne_zero zeroSize)
      rw [facts.base_coeff zeroSize _ surplusUpper]
      apply ratio.trans_eq
      rw [residual_card_cast G S slotValue]
      congr 1
      rw [add_div, div_self (by exact_mod_cast Nat.ne_of_gt positive)]
    by_cases negativeSurplus : surplus G S < 0
    · have rNat : ((m : ℤ) + surplus G S).toNat = (residual G S).card := by
        unfold surplus
        rw [slotValue]
        omega
      have negativeCase := facts.negative_coeff enoughSlots (surplus G S) inDomain
        negativeSurplus.le t
      rw [coeff_one_add_X_pow, rNat] at negativeCase
      exact (by exact_mod_cast extensionCount_le_choose G S t : _ ≤ _).trans negativeCase
    have large : d < m := lt_of_le_of_ne enoughSlots (Ne.symm base)
    have nonnegative : 0 ≤ surplus G S := le_of_not_gt negativeSurplus
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero zeroSize
    have childBounds : ∀ v ∈ residual G S,
        (extensionCount G (insert v S) k : ℚ) ≤ (H (m - 1) (surplus G (insert v S))).coeff k := by
      intro v hv
      have childIndependent := independent_insert_of_mem_residual G independent hv
      have childSlots : slots (insert v S) = (↑(m - 1 : ℕ) : ℤ) := by
        rw [slots_insert S ((mem_residual G).1 hv).1, slotValue]
        omega
      have childDomain : -(d : ℤ) ≤ surplus G (insert v S) := by
        have degreeBound : (residualDegree G S v : ℤ) ≤ (d : ℤ) := by
          exact_mod_cast residualDegree_le G S regular v
        rw [surplus_insert G S hv]
        omega
      exact inductionHypothesis (m - 1) (by omega) (insert v S) childIndependent
        childSlots (by omega) childDomain k
    have chordBound := sum_child_counts_le_envelope_chord G S positive regular independent
      evenOrder slotValue large nonnegative facts childBounds
    have step := facts.one_step_coeff large nonnegative surplusUpper k
    simp only [Polynomial.coeff_add, Polynomial.coeff_smul, smul_eq_mul,
      Polynomial.coeff_derivative] at step
    have marked : (extensionCount G S (k + 1) : ℚ) * ((k : ℚ) + 1) =
        ∑ v ∈ residual G S, (extensionCount G (insert v S) k : ℚ) := by
      exact_mod_cast ((Nat.mul_comm _ _).trans (marked_extension_count G S k))
    have derivativeBound := chordBound.trans step
    rw [← marked] at derivativeBound
    exact le_of_mul_le_mul_right derivativeBound (by positivity)

/-- The upper-bound clause for every order divisible by `2*d`, conditional only
on the envelope facts. The zero-order graph is covered separately. -/
theorem fixed_size_independent_sets_le_of_envelope {d : ℕ} (positive : 0 < d)
    (regular : G.IsRegularOfDegree d) (divisible : 2 * d ∣ Fintype.card V)
    {H : ℕ → ℤ → ℚ[X]} (facts : EnvelopeFacts d H) (t : ℕ) :
    (independentSetCount G t : ℚ) ≤
      (((2 : ℚ[X]) * (1 + X) ^ d - 1) ^ (Fintype.card V / (2 * d))).coeff t := by
  obtain ⟨j, order⟩ := divisible
  have evenOrder : 2 ∣ Fintype.card V := ⟨j * d, by rw [order]; ac_rfl⟩
  have halfOrder : Fintype.card V / 2 = j * d := by
    rw [order, show 2 * d * j = (j * d) * 2 by ac_rfl]
    exact Nat.mul_div_cancel _ (by decide)
  have blockCount : Fintype.card V / (2 * d) = j := by
    rw [order, Nat.mul_comm (2 * d) j]
    exact Nat.mul_div_cancel _ (by omega)
  have slotValue : slots (∅ : Finset V) = (↑(j * d : ℕ) : ℤ) := by
    simp [slots, halfOrder]
  have independent : G.IsIndepSet ((∅ : Finset V) : Set V) := by
    simp [SimpleGraph.isIndepSet_iff]
  rw [blockCount]
  by_cases noBlocks : j = 0
  · rw [noBlocks, pow_zero]
    have noSlots : slots (∅ : Finset V) = 0 := by simpa [noBlocks] using slotValue
    cases t with
    | zero => simp [independentSetCount]
    | succ k =>
        have tooLarge : slots (∅ : Finset V) < ((k + 1 : ℕ) : ℤ) := by simp [noSlots]
        rw [independentSetCount, extensionCount_eq_zero_of_slots_lt G ∅ positive regular
          independent tooLarge]
        simp [Polynomial.coeff_one]
  · have enoughSlots : d ≤ j * d := by simpa using Nat.mul_le_mul_right d (Nat.pos_of_ne_zero noBlocks)
    have rootCoordinate : surplus G ∅ = (↑(j * d : ℕ) : ℤ) :=
      (root_surplus G evenOrder).trans slotValue
    have rootDomain : -(d : ℤ) ≤ surplus G ∅ := by
      rw [rootCoordinate]
      exact (neg_nonpos.mpr (by positivity)).trans (by positivity)
    have rootBound := extensionCount_le_envelope G ∅ positive regular independent evenOrder
      slotValue enoughSlots rootDomain facts t
    rwa [rootCoordinate, facts.lattice_endpoint] at rootBound

end KiwiLean.R549
