import KiwiLean.R549.ResidualGeometry
import KiwiLean.R549.UpperBound

/-!
# Residual induction with no regularity assumption

Apply the actual rational envelope to any graph whose slot and surplus
functions obey the abstract residual-state contract.
-/

open scoped BigOperators Polynomial
open Finset Polynomial

namespace KiwiLean.R549

variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]
variable {d : ℕ} {slot coord : Finset V → ℤ}

private theorem residual_card_cast_of_geometry (geometry : ResidualGeometry G d slot coord)
    (S : Finset V) (independent : G.IsIndepSet (S : Set V)) {m : ℕ}
    (slotValue : slot S = (m : ℤ)) :
    ((residual G S).card : ℚ) = (m : ℚ) + (coord S : ℚ) := by
  have intSize := geometry.residual_size S independent
  rw [slotValue] at intSize
  exact_mod_cast intSize

/-- At the right endpoint, the lower mass saturates the degree ceiling.
No equality ledger or graph regularity is required. -/
theorem degree_at_right_of_geometry (geometry : ResidualGeometry G d slot coord)
    (S : Finset V) (independent : G.IsIndepSet (S : Set V)) {m : ℕ}
    (slotValue : slot S = (m : ℤ)) (atRight : coord S = (m : ℤ))
    {v : V} (hv : v ∈ residual G S) :
    residualDegree G S v = d := by
  have doubleSize : ((residual G S).card : ℤ) = 2 * (m : ℤ) := by
    have size := geometry.residual_size S independent
    rw [slotValue, atRight] at size
    omega
  have intLower :
      (d : ℤ) * (residual G S).card ≤ (↑(∑ w ∈ residual G S, residualDegree G S w) : ℤ) :=
    calc
      (d : ℤ) * (residual G S).card = 2 * (d : ℤ) * coord S := by
        rw [doubleSize, atRight]
        ring
      _ ≤ _ := geometry.degree_lower S independent
  have lower : d * (residual G S).card ≤ ∑ w ∈ residual G S, residualDegree G S w := by
    exact_mod_cast intLower
  have bounds : ∀ w ∈ residual G S, residualDegree G S w ≤ d :=
    fun w _ => geometry.degree_le S w
  have constantSum : (∑ _w ∈ residual G S, d) = d * (residual G S).card := by
    simp [Nat.mul_comm]
  have sumsEqual : (∑ w ∈ residual G S, residualDegree G S w) = ∑ _w ∈ residual G S, d :=
    le_antisymm (Finset.sum_le_sum bounds) (constantSum.symm ▸ lower)
  exact (Finset.sum_eq_sum_iff_of_le bounds).1 sumsEqual v hv

/-- Count child coefficients using the chord, except at `x=m` where every
valid child already has the lower endpoint. This never needs an envelope
bound at a child coordinate beyond its domain. -/
theorem sum_child_counts_le_chord_of_geometry (geometry : ResidualGeometry G d slot coord)
    (S : Finset V) {m t : ℕ}
    (positive : 0 < d) (independent : G.IsIndepSet (S : Set V))
    (slotValue : slot S = (m : ℤ)) (largeSlots : d < m)
    (nonnegativeSurplus : 0 ≤ coord S)
    {H : ℕ → ℤ → ℚ[X]} (facts : EnvelopeFacts d H)
    (childBounds : ∀ v ∈ residual G S,
      (extensionCount G (insert v S) t : ℚ) ≤ (H (m - 1) (coord (insert v S))).coeff t) :
    (∑ v ∈ residual G S, (extensionCount G (insert v S) t : ℚ)) ≤
      ((m : ℚ) - (coord S : ℚ)) * (H (m - 1) (coord S)).coeff t +
        2 * (coord S : ℚ) * (H (m - 1) (coord S - (d : ℤ))).coeff t := by
  let R := residual G S
  let x := coord S
  let value := fun v => (extensionCount G (insert v S) t : ℚ)
  let lo := (H (m - 1) (x - (d : ℤ))).coeff t
  let hi := (H (m - 1) x).coeff t
  change (∑ v ∈ R, value v) ≤ ((m : ℚ) - (x : ℚ)) * hi + 2 * (x : ℚ) * lo
  change 0 ≤ x at nonnegativeSurplus
  have size := residual_card_cast_of_geometry G geometry S independent slotValue
  change (R.card : ℚ) = (m : ℚ) + (x : ℚ) at size
  have xUpper : x ≤ (m : ℤ) := by
    have := (geometry.state_bounds S independent).2.2
    simpa [x, slotValue] using this
  by_cases endpoint : x = (m : ℤ)
  · have endpointQ : (x : ℚ) = m := by exact_mod_cast endpoint
    have allAtLower : ∀ v ∈ R, value v ≤ lo := by
      intro v hv
      have degree := degree_at_right_of_geometry G geometry S independent slotValue endpoint hv
      have childCoordinate := geometry.surplus_insert S independent hv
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
        exact_mod_cast geometry.degree_le S v
      have childCoordinate : coord (insert v S) = x - (ell : ℤ) :=
        geometry.surplus_insert S independent hv
      have chord := facts.chord_coeff childLarge x (ell : ℤ) nonnegativeSurplus childXUpper
        ellLower ellUpper t
      have count := childBounds v hv
      rw [childCoordinate] at count
      exact count.trans (by
        simpa only [Polynomial.coeff_add, Polynomial.coeff_smul, smul_eq_mul,
          Int.cast_natCast, weight, ell, hi, lo] using chord)
    have incidenceBound : 2 * (d : ℚ) * (x : ℚ) ≤ ∑ v ∈ R, (residualDegree G S v : ℚ) := by
      exact_mod_cast geometry.degree_lower S independent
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
theorem extensionCount_le_envelope_of_geometry (geometry : ResidualGeometry G d slot coord)
    (S : Finset V) {m : ℕ}
    (positive : 0 < d) (independent : G.IsIndepSet (S : Set V))
    (slotValue : slot S = (m : ℤ)) (enoughSlots : d ≤ m)
    (inDomain : -(d : ℤ) ≤ coord S)
    {H : ℕ → ℤ → ℚ[X]} (facts : EnvelopeFacts d H) (t : ℕ) :
    (extensionCount G S t : ℚ) ≤ (H m (coord S)).coeff t := by
  induction m using Nat.strong_induction_on generalizing S t with
  | h m inductionHypothesis =>
    have surplusUpper : coord S ≤ (m : ℤ) :=
      (geometry.state_bounds S independent).2.2.trans_eq slotValue
    by_cases zeroSize : t = 0
    · subst t
      rw [extensionCount_zero, facts.constant_coeff]
      norm_num
    by_cases base : m = d
    · subst m
      have ratio := base_range_ratio_of_geometry G geometry S independent slotValue
        positive le_rfl (Nat.pos_of_ne_zero zeroSize)
      rw [facts.base_coeff zeroSize _ surplusUpper]
      apply ratio.trans_eq
      rw [residual_card_cast_of_geometry G geometry S independent slotValue]
      congr 1
      rw [add_div, div_self (by exact_mod_cast Nat.ne_of_gt positive)]
    by_cases negativeSurplus : coord S < 0
    · have rNat : ((m : ℤ) + coord S).toNat = (residual G S).card := by
        have size := geometry.residual_size S independent
        rw [slotValue] at size
        omega
      have negativeCase := facts.negative_coeff enoughSlots (coord S) inDomain
        negativeSurplus.le t
      rw [coeff_one_add_X_pow, rNat] at negativeCase
      exact (by exact_mod_cast extensionCount_le_choose G S t : _ ≤ _).trans negativeCase
    have large : d < m := lt_of_le_of_ne enoughSlots (Ne.symm base)
    have nonnegative : 0 ≤ coord S := le_of_not_gt negativeSurplus
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero zeroSize
    have childBounds : ∀ v ∈ residual G S,
        (extensionCount G (insert v S) k : ℚ) ≤ (H (m - 1) (coord (insert v S))).coeff k := by
      intro v hv
      have childIndependent := independent_insert_of_mem_residual G independent hv
      have childSlots : slot (insert v S) = (↑(m - 1 : ℕ) : ℤ) := by
        rw [geometry.slot_insert S ((mem_residual G).1 hv).1, slotValue]
        omega
      have childDomain : -(d : ℤ) ≤ coord (insert v S) := by
        have degreeBound : (residualDegree G S v : ℤ) ≤ (d : ℤ) := by
          exact_mod_cast geometry.degree_le S v
        rw [geometry.surplus_insert S independent hv]
        omega
      exact inductionHypothesis (m - 1) (by omega) (insert v S) childIndependent
        childSlots (by omega) childDomain k
    have chordBound := sum_child_counts_le_chord_of_geometry G geometry S positive independent
      slotValue large nonnegative facts childBounds
    have step := facts.one_step_coeff large nonnegative surplusUpper k
    simp only [Polynomial.coeff_add, Polynomial.coeff_smul, smul_eq_mul,
      Polynomial.coeff_derivative] at step
    have marked : (extensionCount G S (k + 1) : ℚ) * ((k : ℚ) + 1) =
        ∑ v ∈ residual G S, (extensionCount G (insert v S) k : ℚ) := by
      exact_mod_cast ((Nat.mul_comm _ _).trans (marked_extension_count G S k))
    have derivativeBound := chordBound.trans step
    rw [← marked] at derivativeBound
    exact le_of_mul_le_mul_right derivativeBound (by positivity)

/-- The actual manuscript envelope, now for abstract residual-state data. -/
theorem extensionCount_le_actual_envelope_of_geometry (geometry : ResidualGeometry G d slot coord)
    (S : Finset V) {m : ℕ} (positive : 0 < d) (independent : G.IsIndepSet (S : Set V))
    (slotValue : slot S = (m : ℤ)) (enoughSlots : d ≤ m) (inDomain : -(d : ℤ) ≤ coord S)
    (t : ℕ) :
    (extensionCount G S t : ℚ) ≤ (envelope d m (coord S)).coeff t :=
  extensionCount_le_envelope_of_geometry G geometry S positive independent slotValue
    enoughSlots inDomain (concreteEnvelopeFacts positive) t

end KiwiLean.R549
