import KiwiLean.R402.PureJetDeterminantKernel
import KiwiLean.R402.PureTransverseRank

/-!
# R402: charge the pure rank to the actual determinant-killed span

The independent pure witnesses are first counted as directional functions.
Their evaluation is the image of exactly the already-defined pure
polynomial span. Injectivity transfers their dimension back to that span,
not to an arbitrary larger ambient jet layer.
-/

set_option autoImplicit false

namespace KiwiLean.R402.PureMixedRankBridge

open Module MvPolynomial
open R401.ApolarTrace R401.ApolarAlgebra
open GrassmannianSquareZero ApolarChartFamily GraphBinaryRestriction PolynomialOpenSpan
open TransverseCoefficients ChartJetFiltration MultivariateChartJets
open MixedJetDifferential MixedJetProjection PureJetDeterminantKernel PureTransverseRank
open BinaryApolarProfile

noncomputable section

variable {K : Type*} [Field K] [CharZero K] {d : ℕ} {ι : Type*} [Fintype ι]

/-- Evaluate the exact pure polynomial span to obtain exactly the directional pure span. -/
theorem actualPureJetSpan_eval_image (top : H Vars K d →ₗ[K] K) (s : ℕ)
    (e : Basis ι K (AlgebraOf top)) (P : ι → MvPolynomial Chart K)
    (openPoly : MvPolynomial Chart K) (A₀ : Chart → K)
    (baseOnOpen : MvPolynomial.eval A₀ openPoly ≠ 0)
    (kills : ∀ x : Chart → K, MvPolynomial.eval x openPoly ≠ 0 →
      ∀ j, evaluatedVector e P x * chartForms top (annihilatorForm x j) = 0)
    {n : ℕ} (within : n ≤ d - s) :
    (actualPureJetSpan top s e P A₀ within).map chartEvaluation =
      pureDirectionalSpan (binaryInverseForm top s (evaluatedVector e P A₀)) within := by
  have image (h : Grade K (d - s - n)) (q : Grade K n) :
      chartEvaluation (polynomialJet (ambientTracePolynomial top s e P) A₀ n
        (ambientTest within A₀ h q)) =
          fun A => binaryInverseForm top s (evaluatedVector e P A₀) (binaryTest within A h q) := by
    funext A
    change MvPolynomial.eval A
      (polynomialJet (ambientTracePolynomial top s e P) A₀ n (ambientTest within A₀ h q)) = _
    rw [eval_polynomialJet]
    change (linePolynomial A₀ A (ambientTracePolynomial top s e P (ambientTest within A₀ h q))).coeff n = _
    rw [line_ambientTracePolynomial]
    exact (transverse_initial_coefficient top s e P openPoly A₀ A baseOnOpen kills within h q).2
  rw [actualPureJetSpan, Submodule.map_span, pureDirectionalSpan]
  congr 1
  ext f
  constructor
  · rintro ⟨_, ⟨h, q, rfl⟩, rfl⟩
    exact ⟨h, q, image h q⟩
  · rintro ⟨h, q, rfl⟩
    exact ⟨_, ⟨h, q, rfl⟩, image h q⟩

/-- The baseline lower bound belongs to the actual polynomial pure span annihilated by D,
rather than to the whole n-th jet layer. -/
theorem pure_polynomial_span_rank (top : H Vars K d →ₗ[K] K) (s : ℕ)
    (e : Basis ι K (AlgebraOf top)) (P : ι → MvPolynomial Chart K)
    (openPoly : MvPolynomial Chart K) (A₀ : Chart → K)
    (baseOnOpen : MvPolynomial.eval A₀ openPoly ≠ 0)
    (kills : ∀ x : Chart → K, MvPolynomial.eval x openPoly ≠ 0 →
      ∀ j, evaluatedVector e P x * chartForms top (annihilatorForm x j) = 0)
    {n : ℕ} (within : n ≤ d - s) :
    (n + 1) * binaryHilbert (binaryInverseForm top s (evaluatedVector e P A₀)) n ≤
      finrank K (actualPureJetSpan top s e P A₀ within) := by
  let S := actualPureJetSpan top s e P A₀ within
  let E := (chartEvaluation (K := K)).domRestrict S
  have range : E.range = pureDirectionalSpan (binaryInverseForm top s (evaluatedVector e P A₀)) within := by
    rw [show E = chartEvaluation.domRestrict S by rfl, LinearMap.range_domRestrict]
    exact actualPureJetSpan_eval_image top s e P openPoly A₀ baseOnOpen kills within
  have injective : Function.Injective E :=
    fun u v same => Subtype.ext (chartEvaluation_injective same)
  have finiteRank := LinearMap.finrank_range_of_inj injective
  rw [range] at finiteRank
  rw [← show finrank K (pureDirectionalSpan (binaryInverseForm top s (evaluatedVector e P A₀)) within)
    = finrank K (actualPureJetSpan top s e P A₀ within) from finiteRank]
  exact pure_transverse_span_rank top s e P openPoly A₀ baseOnOpen kills within
    (fun _ positive _ => Nat.cast_ne_zero.mpr (Nat.ne_of_gt positive))

/-- The pure rank and one supplied actual mixed stratum count add inside B_n.
The geometric input here is the displayed inclusion of the mixed test span in B_n;
nothing about that inclusion is inferred from numerical bounds. -/
theorem pure_add_one_mixed_rank (top : H Vars K d →ₗ[K] K) (s : ℕ)
    (e : Basis ι K (AlgebraOf top)) (P : ι → MvPolynomial Chart K)
    (openPoly : MvPolynomial Chart K) (A₀ : Chart → K)
    (baseOnOpen : MvPolynomial.eval A₀ openPoly ≠ 0)
    (kills : ∀ x : Chart → K, MvPolynomial.eval x openPoly ≠ 0 →
      ∀ j, evaluatedVector e P x * chartForms top (annihilatorForm x j) = 0)
    {n : ℕ} (within : n ≤ d - s) {roots width l r : ℕ} (positive : 0 < r)
    (t τ : Fin roots → K) (forms : Fin roots → Fin 2 × Fin 2 → K)
    (distinct : Function.Injective t) (h_l : roots ≤ l + 1)
    (τ_nonzero : ∀ i, τ i ≠ 0)
    (directions : ∀ i, transverseDirection (rootVector (t i)) (forms i) ≠ 0)
    (mixedIn : mixedJetSpan t τ forms width l r ≤
      polynomialJetSpace (ambientTracePolynomial top s e P) A₀ n) :
    (n + 1) * binaryHilbert (binaryInverseForm top s (evaluatedVector e P A₀)) n +
      (l + 1) * min roots (width + 1) ≤
        finrank K (polynomialJetSpace (ambientTracePolynomial top s e P) A₀ n) := by
  let pure := actualPureJetSpan top s e P A₀ within
  let _ : Module.Finite K pure := actualPureJetSpan_finite top s e P A₀ within
  let _ : Module.Finite K (H Vars K (d - s)) :=
    Module.Finite.iff_fg.mpr (MvPolynomial.homogeneousSubmodule_fg Vars K (d - s))
  let _ : Module.Finite K (polynomialJetSpace (ambientTracePolynomial top s e P) A₀ n) :=
    Module.Finite.map _ _
  have vanish : pure ≤ LinearMap.ker (determinantDifferential ^ r) :=
    actualPureJetSpan_le_ker_pow top s e P openPoly A₀ baseOnOpen kills within positive
  have increment := equation10_additive (d := width) t τ forms r pure vanish
    distinct h_l τ_nonzero directions
  have base : (n + 1) * binaryHilbert (binaryInverseForm top s (evaluatedVector e P A₀)) n ≤
      finrank K pure := pure_polynomial_span_rank top s e P openPoly A₀ baseOnOpen kills within
  have contains :=
    sup_le (actualPureJetSpan_le_polynomialJetSpace top s e P openPoly A₀ baseOnOpen kills within) mixedIn
  exact ((Nat.add_le_add_right base _).trans increment).trans (Submodule.finrank_mono contains)

end

end KiwiLean.R402.PureMixedRankBridge
