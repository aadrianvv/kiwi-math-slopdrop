import KiwiLean.R402.MixedJetActualTrace
import KiwiLean.R402.MixedStrataStack

/-!
# R402 §4: the formal mixed trace interface yields the rank contradiction

This is the exact algebraic consequence of the chart/Hermite representation.
It is not a construction of the geometric data. The trace is the original
ambient polynomial family, and the conditions are the printed proof's cutoff,
pure count, strict upper budget, and actual formal-root/trace inputs.
-/

set_option autoImplicit false

namespace KiwiLean.R402.DominantTraceContradiction

open MvPolynomial Finset Module
open scoped BigOperators
open R401.ApolarTrace R401.ApolarAlgebra
open GrassmannianSquareZero ApolarChartFamily GraphBinaryRestriction PolynomialOpenSpan
open ChartJetFiltration MultivariateChartJets BinaryApolarProfile
open MixedJetDifferential MixedJetProjection MixedJetLeadingTerm
open MixedJetActualTrace MixedJetChartSubstitution MixedJetRankArithmetic MixedStrataStack

noncomputable section

variable {K : Type*} [Field K] [CharZero K]

/-- Every roster member's exact Eq.(8) formal representation produces its true B_n
inclusion, using the ambient grade equality already checked for that member. -/
theorem all_mixed_inclusions_of_formal_trace {k b roots u : ℕ}
    (T : H Vars K k →ₗ[K] Parameters K) (A₀ : Chart → K)
    (positive : 0 < roots) {t : Fin roots → K} {m : Fin roots → ℕ}
    (total_le : (∑ j, (m j + 1)) ≤ b)
    {forms : Fin roots → Fin 2 × Fin 2 → K} (data : DominantHermiteData t m forms)
    {mSurface : Fin u → ℕ} (surface : FormalHermiteFamily (K := K) mSurface)
    (P₀ : H Vars K (b - ∑ j, (m j + 1))) (factors : SurfaceFactors A₀ surface P₀)
    (represents : ∀ (a : Stratum) (ha : a ∈ roster k b roots),
      MixedTraceRepresentation T A₀ data surface (order a) P₀
        (roster_ambient_grade positive ha m total_le)) :
    ∀ a ∈ roster k b roots,
      mixedJetSpan t (frozenAmplitudes data A₀ (order a) P₀) forms
          (formDegree k b roots a) a.1 (order a) ≤ polynomialJetSpace T A₀ (jetDegree a) := by
  intro a ha
  rw [show jetDegree a = a.1 + order a + order a by unfold jetDegree; omega]
  exact mixedJetSpan_le_actual_polynomialJetSpace T A₀ data surface (order a) P₀
    (roster_ambient_grade positive ha m total_le) factors (represents a ha)

/-- The genuine Eq.(4), Eq.(8), and Eq.(9) rank estimates rule out a positive number
of dominant roots whenever their displayed formal geometric data are available.
The only pure-rank arithmetic input here is the stated Eq.(5) equality;
the inequality Eq.(2) and small apolar degree Eq.(6) are also explicit. -/
theorem contradiction_of_formal_dominant_trace {D b roots u : ℕ} {ι : Type*} [Fintype ι]
    (top : H Vars K D →ₗ[K] K) (cut : ℕ) (e : Basis ι K (AlgebraOf top))
    (P : ι → MvPolynomial Chart K) (openPoly : MvPolynomial Chart K) (A₀ : Chart → K)
    (baseOnOpen : MvPolynomial.eval A₀ openPoly ≠ 0)
    (kills : ∀ x : Chart → K, MvPolynomial.eval x openPoly ≠ 0 →
      ∀ j, evaluatedVector e P x * chartForms top (annihilatorForm x j) = 0)
    (positive : 0 < roots) {t : Fin roots → K} (distinct : Function.Injective t)
    {m : Fin roots → ℕ} (total_le : (∑ j, (m j + 1)) ≤ b)
    {forms : Fin roots → Fin 2 × Fin 2 → K} (data : DominantHermiteData t m forms)
    (top_nonzero : ∀ j, data.topWeights j ≠ 0)
    (transverse : ∀ j, ¬ ∃ a c : K, matrixLinear (forms j) =
      C a * rowLinear (rootVector (t j)) 0 + C c * rowLinear (rootVector (t j)) 1)
    {mSurface : Fin u → ℕ} (surface : FormalHermiteFamily (K := K) mSurface)
    (P₀ : H Vars K (b - ∑ j, (m j + 1))) (factors : SurfaceFactors A₀ surface P₀)
    (offSurface : ∀ j, MvPolynomial.eval (frozenGraph A₀ (t j)) P₀ ≠ 0)
    (represents : ∀ (a : Stratum) (ha : a ∈ roster (D - cut) b roots),
      MixedTraceRepresentation (ambientTracePolynomial top cut e P) A₀ data surface (order a) P₀
        (roster_ambient_grade positive ha m total_le))
    (pureEq5 : (D - cut + 2) * b * (D - cut - b + 2) =
      2 * (∑ n ∈ range (D - cut + 1),
        (n + 1) * binaryHilbert (binaryInverseForm top cut (evaluatedVector e P A₀)) n))
    (smallEq6 : 4 * b < D - cut + 2)
    (strictEq2 : 2 * Module.finrank K (ambientTracePolynomial top cut e P).range <
      (D - cut + 3).choose 3) : False := by
  let T := ambientTracePolynomial top cut e P
  have root_bound : roots ≤ b := calc
    roots = ∑ j : Fin roots, 1 := by simp
    _ ≤ ∑ j, (m j + 1) := sum_le_sum fun j _ => Nat.le_add_left 1 (m j)
    _ ≤ b := total_le
  have mixedIn := all_mixed_inclusions_of_formal_trace T A₀ positive total_le data surface P₀ factors represents
  have directions j : transverseDirection (rootVector (t j)) (forms j) ≠ 0 :=
    transverseDirection_ne_zero (t j) (forms j) (transverse j)
  have charged := actual_pure_mixed_total_rank_lower top cut e P openPoly A₀ baseOnOpen kills
    positive root_bound t (fun a => frozenAmplitudes data A₀ (order a) P₀) (fun _ => forms)
    distinct mixedIn (fun a _ => frozenAmplitudes_ne_zero data A₀ (order a) P₀ distinct top_nonzero offSurface)
    (fun _ _ => directions)
  exact dominant_rank_contradiction positive root_bound smallEq6 (le_of_eq pureEq5) charged strictEq2

end

end KiwiLean.R402.DominantTraceContradiction
