import KiwiLean.R001.CapInterpolation

/-! The two cap signs for the primitive-period projector, rather than only
for divisor-invariant target functions. -/

namespace KiwiLean.R001
open scoped BigOperators
open Finset Polynomial
open KiwiLean.Wave3_7
variable {N : ℕ} [NeZero N]
local notation "G" => (ZMod N)ˣ

/-- Value of the primitive-period projection at residue zero. -/
noncomputable def unitMass : (ZMod N → ℚ) →ₗ[ℚ] ℚ :=
  (LinearMap.proj 0).comp exactOrderLinear

@[simp] theorem unitMass_apply (f : ZMod N → ℚ) :
    unitMass f = exactOrder f 0 := by
  simp [unitMass]

theorem sum_primitiveDFT_eq_mass (f : ZMod N → ℚ) :
    (∑ u : G, primitiveDFT (fun x ↦ ((exactOrder f x : ℚ) : ℂ)) u) =
      (N : ℂ) * (unitMass f : ℂ) := by
  let F (x : ZMod N) : ℂ := ((exactOrder f x : ℚ) : ℂ)
  change (∑ u : G, ZMod.dft F (u : ZMod N)) = _
  rw [sum_units_eq (ZMod.dft F)]
  · have h := congrFun (ZMod.dft.symm_apply_apply F) (0 : ZMod N)
    rw [ZMod.invDFT_apply] at h
    simp only [mul_zero, AddChar.map_zero_eq_one, one_mul, smul_eq_mul] at h
    have hN : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
    rw [unitMass_apply]
    calc
      _ = (N : ℂ) * ((N : ℂ)⁻¹ * ∑ u : ZMod N, ZMod.dft F u) := by
        rw [← mul_assoc, mul_inv_cancel₀ hN, one_mul]
      _ = _ := by rw [h]
  · intro a ha
    change ZMod.dft (fun x ↦ ((exactOrder f x : ℚ) : ℂ)) a = 0
    simp only [dft_rational_exactOrder, ite_eq_right (fun h ↦ ha ((fullOrder_iff_unit a).mp h))]

/-- The quadratic Bernoulli sample is nonzero on the invariant primitive line. -/
theorem unitMass_bernoulli_two_ne_zero :
    unitMass (bernoulliSample 2 : ZMod N → ℚ) ≠ 0 := by
  have he : (1 : DirichletCharacter ℂ N).Even := by
    change (1 : DirichletCharacter ℂ N) (-1) = 1
    exact MulChar.one_apply (isUnit_one.neg)
  have h := bernoulliEven_moment_ne_zero (1 : DirichletCharacter ℂ N) he 1 (by decide)
  have ha (u : G) : charProfile (1 : DirichletCharacter ℂ N) u⁻¹ = 1 :=
    MulChar.one_apply (u⁻¹).isUnit
  simp only [orbitMoment, ha, one_mul, mul_one, sum_primitiveDFT_eq_mass] at h
  intro hz
  exact h (by rw [hz, Rat.cast_zero, mul_zero])

/-- Complementary cap residue, in the same normalization as the plus cap. -/
noncomputable def minusCapResidue (n U : ℕ) (a : ZMod N) : ℚ :=
  capResidueMinus n ((N : ℚ) * U) ((a.val : ℚ) / N)

private noncomputable def massWeight (j : ℕ) : ℚ :=
  unitMass (bernoulliSample (j+1) : ZMod N → ℚ) / (j+1:ℚ)

private theorem eval_weightedPrimitive_mass (n : ℕ) (P : ℚ) :
    (weightedPrimitivePoly n (massWeight (N := N))).eval P =
      unitMass (fun a : ZMod N ↦ primitiveValue n P ((a.val : ℚ) / N)) := by
  rw [show (fun a : ZMod N ↦ primitiveValue n P ((a.val : ℚ) / N)) =
      ∑ j ∈ range (n+1), ((preHilbertPoly ℚ n 0).coeff j * P^j / (j+1:ℚ)) •
        (bernoulliSample (j+1) : ZMod N → ℚ) from by
    funext a
    simp only [primitiveValue, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, bernoulliSample]]
  simp only [weightedPrimitivePoly, eval_finsetSum, eval_monomial, map_sum,
    map_smul, smul_eq_mul, massWeight]
  apply sum_congr rfl
  intro j _
  ring

/-- Both cap types, at one common positive integer scale, have opposite
nonzero invariant primitive components. -/
theorem capMass_opposite (n : ℕ) (hN : 2 ≤ N) :
    ∃ U : ℕ, 0 < U ∧
      unitMass (plusCapResidue n U : ZMod N → ℚ) *
      unitMass (minusCapResidue n U : ZMod N → ℚ) < 0 := by
  have hw : massWeight (N := N) 1 ≠ 0 :=
    div_ne_zero unitMass_bernoulli_two_ne_zero (by norm_num)
  obtain ⟨U, hU, h⟩ := weightedCaps_opposite n N massWeight hN hw
  refine ⟨U, hU, ?_⟩
  rw [weightedCapPlus, weightedCapMinus, eval_neg, eval_sub,
    eval_weightedPrimitive_mass, eval_weightedPrimitive_mass] at h
  rw [show (plusCapResidue n U : ZMod N → ℚ) = -(fun a : ZMod N ↦
      primitiveValue (n+1) (N*U) ((a.val : ℚ)/N)) from rfl,
    show (minusCapResidue n U : ZMod N → ℚ) = (fun a : ZMod N ↦
      primitiveValue (n+1) (N*U) ((a.val : ℚ)/N)) - (fun a : ZMod N ↦
      primitiveValue n (N*U) ((a.val : ℚ)/N)) from rfl, map_neg, map_sub]
  exact h

#print axioms capMass_opposite
end KiwiLean.R001
