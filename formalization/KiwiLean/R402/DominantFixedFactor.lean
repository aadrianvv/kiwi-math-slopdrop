module

public import KiwiLean.R402.FixedProjectiveEquation
public import KiwiLean.R402.MixedJetChartSubstitution
public import KiwiLean.R402.RationalFactorLocalization
public import KiwiLean.R402.LocalizedFormalChart

@[expose] public section

/-!
# R402 §4: the actual non-dominant surface subproduct

Homogenize only the fixed factors, with their original multiplicities.
The missing degree at infinity is an exact extra power of U₀, whose
affine read is 1. Over the rational function field their ambient
product is proportional to the entire fixed subproduct. Descend it
to the actual localization by reading its own leading coefficient,
then restrict to the real formal graph. No arbitrary specialization
of a rational function is used.
-/

set_option autoImplicit false

namespace KiwiLean.R402.DominantFixedFactor

open MvPolynomial Finset
open R401.ApolarTrace
open FixedProjectiveEquation FixedRootGraphDegree GenericChartRoot DominantRootDifferential
open MixedJetChartSubstitution LocalizedFormalChart RationalFactorLocalization
open GrassmannianSquareZero ApolarChartFamily
open scoped Polynomial BigOperators

noncomputable section

variable {K : Type*} [Field K] {ι : Type*} [Fintype ι]

/-- The true fixed surface subproduct, allowing the empty product and
any actual extra homogeneous multiplicity at infinity. -/
theorem exists_weighted_fixed_product (g : ι → (FunctionField K)[X]) (m : ι → ℕ) (atInfinity : ℕ)
    (monic : ∀ i, (g i).Monic)
    (nonDominant : ∀ i, ¬ Function.Injective (((value (g i)).comp toChart).comp (rename pointIndex))) :
    ∃ P : H ProjectiveVars K (atInfinity + ∑ i, m i * (g i).natDegree),
      P.val ≠ 0 ∧ ∃ c : FunctionField K, c ≠ 0 ∧
        fieldProjectiveRead P.val = Polynomial.C c * ∏ i, g i ^ m i := by
  classical
  choose Q c c_ne exactQ using fun i => exists_projective_factor (g i) (monic i).ne_zero (nonDominant i)
  let product : MvPolynomial ProjectiveVars K := ∏ i, (Q i).val ^ m i
  have productGrade : product.IsHomogeneous (∑ i, m i * (g i).natDegree) := by
    apply IsHomogeneous.prod
    intro i _
    simpa only [Nat.mul_comm] using
      ((show (Q i).val.IsHomogeneous (g i).natDegree from (Q i).property).pow (m i))
  let P : H ProjectiveVars K (atInfinity + ∑ i, m i * (g i).natDegree) :=
    ⟨MvPolynomial.X (Sum.inl 0) ^ atInfinity * product, by
      change (MvPolynomial.X (Sum.inl 0) ^ atInfinity * product).IsHomogeneous _
      simpa only [one_mul] using
        ((isHomogeneous_X K (Sum.inl 0 : ProjectiveVars)).pow atInfinity).mul productGrade⟩
  let scale : FunctionField K := ∏ i, c i ^ m i
  have scale_ne : scale ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun i _ => pow_ne_zero _ (c_ne i))
  have readUnit : fieldProjectiveRead (MvPolynomial.X (Sum.inl 0) : MvPolynomial ProjectiveVars K) = 1 := by
    change (projectiveRead (MvPolynomial.X (Sum.inl 0) : MvPolynomial ProjectiveVars K)).map _ = _
    rw [projectiveRead_homogenizer, Polynomial.map_one]
  have product_read : fieldProjectiveRead P.val = Polynomial.C scale * ∏ i, g i ^ m i := by
    change fieldProjectiveRead (MvPolynomial.X (Sum.inl 0) ^ atInfinity * product) = _
    simp only [product, map_mul, map_pow, readUnit, one_pow, one_mul, map_prod, exactQ, mul_pow,
      Finset.prod_mul_distrib]
    have scale_image : (∏ i, Polynomial.C (c i) ^ m i) = Polynomial.C scale := by
      dsimp only [scale]
      rw [map_prod]
      exact Finset.prod_congr rfl (fun _ _ => (map_pow Polynomial.C _ _).symm)
    rw [scale_image]
  have Q_ne : (∏ i, g i ^ m i) ≠ 0 :=
    (Polynomial.monic_prod_of_monic Finset.univ _ (fun i _ => (monic i).pow _)).ne_zero
  have P_ne : P.val ≠ 0 := by
    intro zero
    rw [zero, map_zero] at product_read
    exact mul_ne_zero (Polynomial.C_ne_zero.mpr scale_ne) Q_ne product_read.symm
  exact ⟨P, P_ne, scale, scale_ne, product_read⟩

/-- Descending the scalar to the chart uses the true leading coefficient
of the ambient read: every localized factor remains monic. -/
theorem fixed_product_descends {q : ChartCoeffs K} (q_ne : q ≠ 0)
    (g : ι → (FunctionField K)[X]) (m : ι → ℕ)
    (F : ι → (Localization.Away q)[X]) (recovers : ∀ i, (F i).map (awayToFraction q_ne) = g i)
    (monic : ∀ i, (g i).Monic) (P : MvPolynomial ProjectiveVars K)
    {scale : FunctionField K}
    (read : fieldProjectiveRead P = Polynomial.C scale * ∏ i, g i ^ m i) :
    (projectiveRead P).map (algebraMap (ChartCoeffs K) (Localization.Away q)) =
      Polynomial.C (algebraMap (ChartCoeffs K) (Localization.Away q) (projectiveRead P).leadingCoeff) *
        ∏ i, F i ^ m i := by
  let f := algebraMap (ChartCoeffs K) (FunctionField K)
  have liftedProduct : (∏ i, g i ^ m i).Monic :=
    Polynomial.monic_prod_of_monic Finset.univ _ (fun i _ => (monic i).pow _)
  have scalar : f (projectiveRead P).leadingCoeff = scale := by
    have lead := congrArg Polynomial.leadingCoeff read
    change ((projectiveRead P).map f).leadingCoeff =
      (Polynomial.C scale * ∏ i, g i ^ m i).leadingCoeff at lead
    rw [Polynomial.leadingCoeff_map_of_injective (IsFractionRing.injective _ _),
      liftedProduct.leadingCoeff_C_mul] at lead
    exact lead
  apply Polynomial.map_injective (awayToFraction q_ne) (awayToFraction_injective q_ne)
  have comp : (awayToFraction q_ne).comp (algebraMap (ChartCoeffs K) (Localization.Away q)) = f :=
    RingHom.ext (awayToFraction_on_base q_ne)
  rw [Polynomial.map_map, comp, Polynomial.map_mul, Polynomial.map_C, awayToFraction_on_base]
  change fieldProjectiveRead P = Polynomial.C (f (projectiveRead P).leadingCoeff) *
    Polynomial.mapRingHom (awayToFraction q_ne) (∏ i, F i ^ m i)
  rw [read, scalar]
  congr 1
  rw [map_prod]
  apply Finset.prod_congr rfl
  intro i _
  rw [map_pow]
  exact congrArg (fun f : (FunctionField K)[X] => f ^ m i) (recovers i).symm

/-- The literal formal restriction is the same polynomial graph read
as before, under the checked coefficient-ring formal line map. -/
theorem graphLine_projectiveRead (A₀ A : Chart → K) (P : MvPolynomial ProjectiveVars K) :
    graphLine A₀ A P = (projectiveRead P).map (chartFormalLine A₀ A).toRingHom := by
  let φ := Polynomial.mapAlgHom (chartFormalLine A₀ A)
  have eq : graphLine A₀ A = φ.comp (projectiveRead (K := K)) := by
    apply MvPolynomial.algHom_ext
    intro i
    cases i with
    | inl i =>
      fin_cases i <;> simp [φ, graphLine, graphLineVariables, binaryLineVariables, projectiveRead,
        projectiveCoordinate]
    | inr j =>
      have a0 : chartEntry 0 = (0, 0) := by decide
      have a1 : chartEntry 1 = (1, 0) := by decide
      have a2 : chartEntry 2 = (0, 1) := by decide
      have a3 : chartEntry 3 = (1, 1) := by decide
      fin_cases j
      · simp [φ, graphLine, graphLineVariables, binaryLineVariables, projectiveRead, projectiveCoordinate,
          graphCoordinate, Fin.sum_univ_two, chartFormalLine, a0, a2]; ring
      · simp [φ, graphLine, graphLineVariables, binaryLineVariables, projectiveRead, projectiveCoordinate,
          graphCoordinate, Fin.sum_univ_two, chartFormalLine, a1, a3]; ring
  exact DFunLike.congr_fun eq P

/-- The actual P₀ retains all fixed factor powers in every formal
direction on the very same localized chart. -/
theorem fixed_product_formal_line {q : ChartCoeffs K} (q_ne : q ≠ 0)
    (g : ι → (FunctionField K)[X]) (m : ι → ℕ)
    (F : ι → (Localization.Away q)[X]) (recovers : ∀ i, (F i).map (awayToFraction q_ne) = g i)
    (monic : ∀ i, (g i).Monic) (P : MvPolynomial ProjectiveVars K)
    {scale : FunctionField K}
    (read : fieldProjectiveRead P = Polynomial.C scale * ∏ i, g i ^ m i)
    (A₀ A : Chart → K) (opened : MvPolynomial.eval A₀ q ≠ 0) :
    graphLine A₀ A P =
      Polynomial.C (chartFormalLine A₀ A (projectiveRead P).leadingCoeff) *
        ∏ i, ((F i).map (formalAt A₀ A opened)) ^ m i := by
  have localized := fixed_product_descends q_ne g m F recovers monic P read
  have formal := congrArg (Polynomial.map (formalAt A₀ A opened)) localized
  simp only [Polynomial.map_mul, Polynomial.map_C, formalAt_on_polynomial, Polynomial.map_map] at formal
  have comp : (formalAt A₀ A opened).comp (algebraMap (ChartCoeffs K) (Localization.Away q)) =
      (chartFormalLine A₀ A).toRingHom := RingHom.ext (formalAt_on_polynomial A₀ A opened)
  rw [comp] at formal
  rw [graphLine_projectiveRead, formal]
  change Polynomial.C _ * Polynomial.mapRingHom (formalAt A₀ A opened) (∏ i, F i ^ m i) = _
  simp only [map_prod, map_pow]; rfl

end

end KiwiLean.R402.DominantFixedFactor
