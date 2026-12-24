module

public import KiwiLean.R402.MixedJetChartSubstitution

@[expose] public section

/-!
# R402: put the formal mixed tests into the actual polynomial jet layer

This isolates the needed geometric interface. In each chart direction
the actual trace on the homogeneous Eq.(8) test is represented by
formal Hermite terms. The surface terms have the required full factors.
Consequently the genuine multivariate n-th jet contains Eq.(9).
-/

set_option autoImplicit false

open MvPolynomial Finset
open scoped BigOperators

namespace KiwiLean.R402.MixedJetActualTrace

open R401.ApolarTrace R401.ApolarAlgebra
open GrassmannianSquareZero ApolarChartFamily GraphBinaryRestriction TransverseCoefficients ChartJetFiltration MultivariateChartJets
open MixedJetDifferential MixedJetProjection MixedJetLeadingTerm MixedJetChartSubstitution

noncomputable section

variable {K : Type*} [Field K]

/-- A formal representation of a family of Hermite weights and roots, before specifying
the identities they satisfy. Here m_j is the highest derivative index. -/
structure FormalHermiteFamily {s : ℕ} (m : Fin s → ℕ) where
  roots : (Chart → K) → Fin s → Series K
  weights : (Chart → K) → ∀ j, Fin (m j + 1) → Series K

/-- Frozen values and first-order motions for the dominant part. The required equalities
relate every directional formal model to the same root and linear form data. -/
structure DominantHermiteData {s : ℕ} (t : Fin s → K) (m : Fin s → ℕ)
    (forms : Fin s → Fin 2 × Fin 2 → K) extends FormalHermiteFamily (K := K) m where
  topWeights : Fin s → K
  centers : ∀ A j, (roots A j).constantCoeff = t j
  linearParts : ∀ A j, PowerSeries.coeff 1 (roots A j) = MvPolynomial.eval A (matrixLinear (forms j))
  frozenWeights : ∀ A j, (weights A j (Fin.last (m j))).constantCoeff = topWeights j

/-- The uniform frozen amplitudes that enter the genuine Eq.(9) polynomial. -/
def frozenAmplitudes {s : ℕ} {t : Fin s → K} {m : Fin s → ℕ}
    {forms : Fin s → Fin 2 × Fin 2 → K} (data : DominantHermiteData t m forms)
    (A₀ : Chart → K) (r : ℕ) (P : MvPolynomial Vars K) : Fin s → K :=
  fun j => rootAmplitude t m r j (data.topWeights j) (MvPolynomial.eval (frozenGraph A₀ (t j)) P)

theorem frozenAmplitudes_ne_zero [CharZero K] {s : ℕ} {t : Fin s → K} {m : Fin s → ℕ}
    {forms : Fin s → Fin 2 × Fin 2 → K} (data : DominantHermiteData t m forms)
    (A₀ : Chart → K) (r : ℕ) (P : MvPolynomial Vars K) (distinct : Function.Injective t)
    (top : ∀ j, data.topWeights j ≠ 0)
    (offSurface : ∀ j, MvPolynomial.eval (frozenGraph A₀ (t j)) P ≠ 0) :
    ∀ j, frozenAmplitudes data A₀ r P j ≠ 0 :=
  fun j => rootAmplitude_ne_zero distinct m r j (top j) (offSurface j)

/-- The literal Eq.(8) polynomial is a legitimate input to the actual homogeneous trace. -/
def mixedAmbientGradeTest {s k d l p : ℕ} (A₀ : Chart → K) (t : Fin s → K) (m : Fin s → ℕ)
    (r : ℕ) (P : H Vars K p) (grade : d + (l + r) + p + ∑ j, (r + m j) = k)
    (H₀ : Grade K d) (Q : Grade K (l + r)) : H Vars K k :=
  ⟨mixedAmbientTest A₀ t m r H₀ Q P, by
    rw [mem_homogeneousSubmodule, ← grade]
    exact mixedAmbientTest_homogeneous A₀ t m r H₀.property Q.property P.property⟩

/-- The supplied formal trace representation for the actual Eq.(8) inputs.

This asserts an equality of formal power series, including the whole surface part,
but does not assume the lower vanishing, the leading coefficient formula, or any
jet-space inclusion that will follow. -/
def MixedTraceRepresentation {s u k d l p : ℕ} (T : H Vars K k →ₗ[K] Parameters K)
    (A₀ : Chart → K) {t : Fin s → K} {m : Fin s → ℕ} {forms : Fin s → Fin 2 × Fin 2 → K}
    (data : DominantHermiteData t m forms) {mSurface : Fin u → ℕ}
    (surface : FormalHermiteFamily (K := K) mSurface)
    (r : ℕ) (P : H Vars K p) (grade : d + (l + r) + p + ∑ j, (r + m j) = k) : Prop :=
  ∀ (A : Chart → K) (H₀ : Grade K d) (Q : Grade K (l + r)),
    (↑(linePolynomial A₀ A (T (mixedAmbientGradeTest A₀ t m r P grade H₀ Q))) : Series K) =
      dominantHermiteChart A₀ A m (data.roots A) (data.weights A) (mixedAmbientTest A₀ t m r H₀ Q P) +
      dominantHermiteChart A₀ A mSurface (surface.roots A) (surface.weights A)
        (mixedAmbientTest A₀ t m r H₀ Q P)

/-- It is sufficient to exhibit the full moving-root factors in the chart restriction
of the ambient surface factor P; the same factors then divide every Eq.(8) test. -/
def SurfaceFactors {u p : ℕ} (A₀ : Chart → K) {mSurface : Fin u → ℕ}
    (surface : FormalHermiteFamily (K := K) mSurface) (P : H Vars K p) : Prop :=
  ∀ A j, (Polynomial.X - Polynomial.C (surface.roots A j)) ^ (mSurface j + 1) ∣ graphLine A₀ A P

private theorem surfaceSum_zero {s u p : ℕ} (A₀ A : Chart → K) (t : Fin s → K) (m : Fin s → ℕ)
    (r : ℕ) (H₀ Q : Binary K) (P : H Vars K p) {mSurface : Fin u → ℕ}
    (surface : FormalHermiteFamily (K := K) mSurface) (factors : SurfaceFactors A₀ surface P) :
    dominantHermiteChart A₀ A mSurface (surface.roots A) (surface.weights A)
      (mixedAmbientTest A₀ t m r H₀ Q P) = 0 := by
  rw [dominantHermiteChart]
  refine sum_eq_zero fun j _ =>
    formalHermiteChart_eq_zero_of_dvd A₀ A (surface.roots A j) (mSurface j) (surface.weights A j) _ ?_
  simp only [mixedAmbientTest, map_mul]
  exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (factors A j) _) _

/-- From the supplied formal trace equality, read its actual directional coefficients.
The frozen ordinary Hermite amplitudes are independent of the direction. -/
theorem actualMixedTest_coefficients {s u k d l p : ℕ} (T : H Vars K k →ₗ[K] Parameters K)
    (A₀ : Chart → K) {t : Fin s → K} {m : Fin s → ℕ} {forms : Fin s → Fin 2 × Fin 2 → K}
    (data : DominantHermiteData t m forms) {mSurface : Fin u → ℕ}
    (surface : FormalHermiteFamily (K := K) mSurface) (r : ℕ) (P : H Vars K p)
    (grade : d + (l + r) + p + ∑ j, (r + m j) = k)
    (factors : SurfaceFactors A₀ surface P)
    (representation : MixedTraceRepresentation T A₀ data surface r P grade)
    (H₀ : Grade K d) (Q : Grade K (l + r)) (A : Chart → K) :
    let J := linePolynomial A₀ A (T (mixedAmbientGradeTest A₀ t m r P grade H₀ Q))
    (∀ i < l + r + r, J.coeff i = 0) ∧
      J.coeff (l + r + r) =
        MvPolynomial.eval A (mixedJet t (frozenAmplitudes data A₀ r P) forms r H₀ Q) := by
  dsimp only
  have reads := representation A H₀ Q
  rw [surfaceSum_zero A₀ A t m r H₀ Q P surface factors, add_zero] at reads
  have leading := mixedAmbientTest_dominant_leading A₀ A t m r H₀ Q P
    (data.roots A) (data.centers A) (data.weights A) forms (data.linearParts A)
  have uniform : chartAmplitudes A₀ t m r (data.weights A) P = frozenAmplitudes data A₀ r P := by
    funext j
    rw [chartAmplitudes, frozenAmplitudes, data.frozenWeights]
  constructor
  · intro i lower
    have coefficient := congrArg (PowerSeries.coeff i) reads
    rw [Polynomial.coeff_coe] at coefficient
    exact coefficient.trans (leading.1 i lower)
  · have coefficient := congrArg (PowerSeries.coeff (l + r + r)) reads
    rw [Polynomial.coeff_coe] at coefficient
    exact coefficient.trans (uniform ▸ leading.2)

/-- The original multivariate jet layer contains the exact mixed polynomial span used in
Equation (10), from only the displayed formal trace and moving-factor premises. -/
theorem mixedJetSpan_le_actual_polynomialJetSpace [CharZero K] {s u k d l p : ℕ}
    (T : H Vars K k →ₗ[K] Parameters K) (A₀ : Chart → K) {t : Fin s → K} {m : Fin s → ℕ}
    {forms : Fin s → Fin 2 × Fin 2 → K} (data : DominantHermiteData t m forms)
    {mSurface : Fin u → ℕ} (surface : FormalHermiteFamily (K := K) mSurface) (r : ℕ)
    (P : H Vars K p) (grade : d + (l + r) + p + ∑ j, (r + m j) = k)
    (factors : SurfaceFactors A₀ surface P)
    (representation : MixedTraceRepresentation T A₀ data surface r P grade) :
    mixedJetSpan t (frozenAmplitudes data A₀ r P) forms d l r ≤
      polynomialJetSpace T A₀ (l + r + r) := by
  apply Submodule.span_le.mpr
  rintro _ ⟨H₀, Q, rfl⟩
  let F := mixedAmbientGradeTest A₀ t m r P grade H₀ Q
  have coefficients A := actualMixedTest_coefficients T A₀ data surface r P grade
    factors representation H₀ Q A
  refine ⟨F, ?_, ?_⟩
  · apply (mem_lowerTests T A₀).mpr
    exact fun i lower A => (coefficients A).1 i lower
  · apply chartEvaluation_injective
    funext A
    change MvPolynomial.eval A (polynomialJet T A₀ (l + r + r) F) = _
    rw [eval_polynomialJet]
    exact (coefficients A).2

end

end KiwiLean.R402.MixedJetActualTrace
