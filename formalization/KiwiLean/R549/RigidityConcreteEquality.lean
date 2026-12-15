import KiwiLean.R549.RigidityEquality
import KiwiLean.R549.RigidityLowDegrees
import KiwiLean.R549.RigiditySingleBlock

/-!
# R549: exact equality cases for the native polynomial coefficients

This module discharges the easy degrees, actual attainment, and the
single-block triangle branch with the proved count lemmas. Its only
remaining inputs are the two large-order strict deficits and the one
exceptional order-eight strict bound.
-/

set_option autoImplicit false

open scoped Polynomial
open Polynomial

namespace KiwiLean.R549

variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

/-- The coefficient of the concrete complete-block reference polynomial
at the original graph order \(n\). -/
noncomputable abbrev balancedReferenceCoeff (n d t : ℕ) : ℚ :=
  (((2 : ℚ[X]) * (1 + X) ^ d - 1) ^ (n / (2 * d))).coeff t

/-- All strict branches not established by the elementary low-degree,
attainment and single-block modules. The ordinary non-strict bound alone
does not supply these data. -/
structure ConcreteRigidityStrictInputs (d : ℕ) : Prop where
  largeTriangle : ∀ {t}, d + 3 ≤ Fintype.card V / 2 → 4 ≤ t → t ≤ Fintype.card V / 2 →
    TriangleWitness G → (independentSetCount G t : ℚ) < balancedReferenceCoeff (Fintype.card V) d t
  largePair : ∀ {t}, d + 3 ≤ Fintype.card V / 2 → 4 ≤ t → t ≤ Fintype.card V / 2 →
    NeighborhoodPairWitness G → (independentSetCount G t : ℚ) < balancedReferenceCoeff (Fintype.card V) d t
  degreeTwoOrderEight : d = 2 → Fintype.card V = 8 → ¬ BalancedBipartiteBlocks G d →
    (independentSetCount G 4 : ℚ) < balancedReferenceCoeff (Fintype.card V) d 4

omit [DecidableEq V] in
private lemma fullOrder_to_halfOrder {d : ℕ} (divisible : 2 * d ∣ Fintype.card V) :
    d ∣ Fintype.card V / 2 ∧ Fintype.card V = 2 * (Fintype.card V / 2) := by
  obtain ⟨j, indexed⟩ := divisible
  have half : Fintype.card V / 2 = d * j := by
    rw [indexed, Nat.mul_assoc, Nat.mul_div_cancel_left _ (by decide : 0 < 2)]
  exact ⟨⟨j, half⟩, by rw [half, ← Nat.mul_assoc, ← indexed]⟩

/-- A triangle at the single-block order has the exact strict reference
coefficient used by the final equality theorem. -/
theorem singleBlockTriangle_count_lt_reference {d t : ℕ}
    (dPositive : 0 < d) (regular : G.IsRegularOfDegree d) (order : Fintype.card V = 2 * d)
    (atLeastThree : 3 ≤ t) (within : t ≤ d) (triangle : TriangleWitness G) :
    (independentSetCount G t : ℚ) < balancedReferenceCoeff (Fintype.card V) d t := by
  have coeff : balancedReferenceCoeff (Fintype.card V) d t = (2 * d.choose t : ℚ) := by
    unfold balancedReferenceCoeff
    rw [order, Nat.div_self (by positivity), pow_one, Polynomial.coeff_sub,
      Polynomial.coeff_ofNat_mul, Polynomial.coeff_one_add_X_pow, Polynomial.coeff_one,
      ite_eq_right (by omega : t ≠ 0), sub_zero]
  rw [coeff]
  exact_mod_cast singleBlockTriangle_count_lt G regular order atLeastThree within triangle

private lemma nativeRigidity_inputs {d : ℕ} (dPositive : 0 < d)
    (divisible : 2 * d ∣ Fintype.card V) (regular : G.IsRegularOfDegree d)
    (strict : ConcreteRigidityStrictInputs G d) :
    CoefficientRigidityInputs G d (Fintype.card V / 2) (fun t => (independentSetCount G t : ℚ))
      (balancedReferenceCoeff (Fintype.card V) d) := by
  obtain ⟨halfDiv, halfOrder⟩ := fullOrder_to_halfOrder (V := V) divisible
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro t small _
    exact independentSetCount_lowDegrees_eq_reference G dPositive halfDiv regular halfOrder small
  · intro _
    exact independentSetCount_three_eq_reference_iff_noTriangle G dPositive halfDiv regular halfOrder
  · intro blocks t _
    exact independentSetCount_eq_reference_of_balancedBlocks G dPositive halfDiv halfOrder blocks t
  · intro large t atLeast within
    exact strict.largeTriangle large atLeast within
  · intro large t atLeast within
    exact strict.largePair large atLeast within
  · intro single t atLeast within triangle
    exact singleBlockTriangle_count_lt_reference G dPositive regular (by rw [halfOrder, single])
      (by omega) (by rwa [← single]) triangle
  · intro two four noBlocks
    exact strict.degreeTwoOrderEight two (by omega) noBlocks

/-- Equality in degree \(t\), throughout the original range
\(t≤n/2\): automatic for the first three coefficients, triangle-free
at degree three, and exactly balanced bipartite components thereafter. -/
theorem independentSetCount_eq_reference_iff_of_strictInputs {d t : ℕ} (dPositive : 0 < d)
    (divisible : 2 * d ∣ Fintype.card V) (regular : G.IsRegularOfDegree d)
    (strict : ConcreteRigidityStrictInputs G d) (within : t ≤ Fintype.card V / 2) :
    (independentSetCount G t : ℚ) = balancedReferenceCoeff (Fintype.card V) d t ↔
      t ≤ 2 ∨ (t = 3 ∧ ¬ TriangleWitness G) ∨ (4 ≤ t ∧ BalancedBipartiteBlocks G d) := by
  obtain ⟨halfDiv, halfOrder⟩ := fullOrder_to_halfOrder (V := V) divisible
  exact coefficientEqualityCases dPositive halfDiv regular halfOrder
    (nativeRigidity_inputs G dPositive divisible regular strict) within

/-- In a nontrivial equality degree, each actual induced connected
component is isomorphic to `K_{d,d}`. -/
theorem independentSetCount_eq_reference_forces_components_of_strictInputs {d t : ℕ} (dPositive : 0 < d)
    (divisible : 2 * d ∣ Fintype.card V) (regular : G.IsRegularOfDegree d)
    (strict : ConcreteRigidityStrictInputs G d) (atLeastFour : 4 ≤ t) (within : t ≤ Fintype.card V / 2)
    (equality : (independentSetCount G t : ℚ) = balancedReferenceCoeff (Fintype.card V) d t) (v : V) :
    Nonempty (G.induce {w | G.Reachable v w} ≃g completeBipartiteGraph (Fin d) (Fin d)) := by
  obtain ⟨halfDiv, halfOrder⟩ := fullOrder_to_halfOrder (V := V) divisible
  exact coefficientEqualityForcesBipartiteComponents dPositive halfDiv regular halfOrder
    (nativeRigidity_inputs G dPositive divisible regular strict) atLeastFour within equality v

#print axioms singleBlockTriangle_count_lt_reference
#print axioms independentSetCount_eq_reference_iff_of_strictInputs
#print axioms independentSetCount_eq_reference_forces_components_of_strictInputs

end KiwiLean.R549
