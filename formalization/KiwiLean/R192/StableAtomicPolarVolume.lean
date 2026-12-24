import KiwiLean.R192.AtomicPolarHomogeneity
import KiwiLean.R192.AtomicPolarIntegrand
import KiwiLean.R192.StablePolarGaussianIntegral

/-! # The atomic polar volume integral up to its exact Gamma scaling -/

namespace KiwiLean.R192.StableAtomicPolarVolume

open Matrix MeasureTheory Set
open KiwiLean.R192.AtomicGaugeDerivatives KiwiLean.R192.AtomicHessianMatrix
  KiwiLean.R192.AtomicExceptionalImage KiwiLean.R192.AtomicPolarChangeOfVariables
  KiwiLean.R192.AtomicGradientChangeOfVariables KiwiLean.R192.AtomicPolarHomogeneity
  KiwiLean.R192.AtomicPolarIntegrand KiwiLean.R192.StablePolarGaussianIntegral
  KiwiLean.R192.StableAtomicMatrix KiwiLean.R192.GaussianQuadraticIntegral
  KiwiLean.R192.GaussianLaplaceMixture KiwiLean.R192.AtomicDeterminantIntegration
  KiwiLean.R192.PositiveStableLaw
open scoped ENNReal InnerProductSpace BigOperators
noncomputable section
variable {n : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]

omit [Fintype ι] [DecidableEq ι] in
theorem coordinate_range_span (a : ι → Euclidean n)
    (span : Submodule.span ℝ (Set.range a) = ⊤) :
    Submodule.span ℝ (Set.range fun i => WithLp.ofLp (a i)) = ⊤ := by
  let Q := (WithLp.linearEquiv 2 ℝ (Fin n → ℝ)).toLinearMap
  have hr : Set.range (fun i => WithLp.ofLp (a i)) = Q '' Set.range a := by
    rw [← Set.range_comp]
    rfl
  rw [hr, ← Submodule.map_span, span, Submodule.map_top]
  exact LinearMap.range_eq_top.mpr (WithLp.linearEquiv 2 ℝ (Fin n → ℝ)).surjective

set_option maxHeartbeats 800000 in
theorem polar_integrand_lintegral (a : ι → Euclidean n) (x : Euclidean n)
    (regular : ∀ i, ⟪a i, x⟫_ℝ ≠ 0)
    (span : Submodule.span ℝ (Set.range a) = ⊤)
    {α : ℝ} (hα : 0 < α) (hα₁ : α < 1) (hp : 1 < 2 * α) :
    ENNReal.ofReal (hessianMatrix (2 * α) a x).det *
        ENNReal.ofReal (Real.exp (-(potential (2 * α) a x))) =
      ENNReal.ofReal (((2 * α) * ((2 * α) - 1) / α) ^ n) *
        ∫⁻ s : ι → ℝ, integrand a x s ∂Measure.pi (fun _ => stableLaw α) := by
  let μ := Measure.pi (fun _ : ι => stableLaw α)
  let p := 2 * α
  let C := (p * (p - 1) / α) ^ n
  let G (s : ι → ℝ) := (atomicMatrix a s).det * Real.exp (-(quadratic (atomicMatrix a s) x))
  have hC : 0 < C := by positivity
  have hd := (hessianMatrix_posDef hp a x regular (coordinate_range_span a span)).det_pos
  have hEq : Real.exp (-(potential p a x)) * (hessianMatrix p a x).det =
      C * ∫ s, G s ∂μ := by
    convert atomic_polar_integrand a x regular hα hα₁ using 2
    apply integral_congr_ae
    filter_upwards with s
    unfold G
    rw [atomicMatrix_quadratic, ← Real.exp_sum, ← Finset.sum_neg_distrib]
    simp only [atomicMatrix, mul_comm]
  have hInt : Integrable G μ := by
    by_contra h
    have hpos := mul_pos (Real.exp_pos (-(potential p a x))) hd
    rw [hEq, integral_undef h, mul_zero] at hpos
    exact (lt_irrefl _ hpos)
  have hnn : 0 ≤ᵐ[μ] G := by
    filter_upwards [stable_atomic_aepos (ι := ι) hα hα₁] with s hs
    exact mul_nonneg (atomicMatrix_posDef a s hs (coordinate_range_span a span)).det_pos.le
      (Real.exp_nonneg _)
  change ENNReal.ofReal (hessianMatrix p a x).det * ENNReal.ofReal (Real.exp (-(potential p a x))) =
    ENNReal.ofReal C * ∫⁻ s, ENNReal.ofReal (G s) ∂μ
  rw [← ENNReal.ofReal_mul hd.le, mul_comm, hEq, ENNReal.ofReal_mul hC.le,
    ofReal_integral_eq_lintegral_ofReal hInt hnn]

theorem polar_scaled_integral [Nonempty (Fin n)] [Nonempty ι] (a : ι → Euclidean n)
    (nonzero : ∀ i, a i ≠ 0) (span : Submodule.span ℝ (Set.range a) = ⊤)
    {α : ℝ} (hα : 0 < α) (hα₁ : α < 1) (hp : 1 < 2 * α) :
    let p := 2 * α
    (∫⁻ y : Euclidean n, ENNReal.ofReal
      (Real.exp (-(polarPotential p a y / p ^ (p / (p - 1)))))) =
    ENNReal.ofReal ((p * (p - 1) / α) ^ n) *
      ∫⁻ s : ι → ℝ, ENNReal.ofReal
        (Real.pi ^ ((n : ℝ) / 2) * Real.sqrt (atomicMatrix a s).det)
          ∂Measure.pi (fun _ => stableLaw α) := by
  intro p
  rw [polar_change_of_variables hp a nonzero span]
  rw [← stable_atomic_gaussian_det a hα hα₁ (coordinate_range_span a span),
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  apply lintegral_congr_ae
  filter_upwards [show ∀ᵐ x : Euclidean n ∂volume, x ∈ regularSet a from exceptional_null a nonzero]
    with x hx
  exact polar_integrand_lintegral a x hx span hα hα₁ hp

end
end KiwiLean.R192.StableAtomicPolarVolume
