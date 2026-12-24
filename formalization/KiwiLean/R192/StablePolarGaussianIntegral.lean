import KiwiLean.R192.StableAtomicMatrix
import KiwiLean.R192.GaussianLaplaceMixture

/-! # The second Gaussian integral: the positive half-determinant moment -/

namespace KiwiLean.R192.StablePolarGaussianIntegral

open Matrix MeasureTheory
open KiwiLean.R192.StableAtomicMatrix KiwiLean.R192.PositiveStableLaw
  KiwiLean.R192.GaussianQuadraticIntegral KiwiLean.R192.GaussianLaplaceMixture
open scoped ENNReal BigOperators
noncomputable section
variable {n : ℕ} {ι : Type*} [Fintype ι]

def integrand (a : ι → Euclidean n) (x : Euclidean n) (s : ι → ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal ((atomicMatrix a s).det * Real.exp (-(quadratic (atomicMatrix a s) x)))

theorem measurable_integrand (a : ι → Euclidean n) :
    Measurable (Function.uncurry (integrand a)) := by
  have hm : Measurable (fun w : Euclidean n × (ι → ℝ) => atomicMatrix a w.2) :=
    (measurable_atomicMatrix a).comp measurable_snd
  have mq : Measurable (fun w : Euclidean n × (ι → ℝ) => quadratic (atomicMatrix a w.2) w.1) :=
    measurable_quadratic_comp measurable_fst hm
  have hd : Measurable (fun w : Euclidean n × (ι → ℝ) => (atomicMatrix a w.2).det) :=
    continuous_id.matrix_det.measurable.comp hm
  exact ENNReal.measurable_ofReal.comp (hd.mul (Real.measurable_exp.comp mq.neg))

theorem stable_atomic_gaussian_det (a : ι → Euclidean n) {α : ℝ}
    (hα : 0 < α) (hα₁ : α < 1)
    (span : Submodule.span ℝ (Set.range fun i => WithLp.ofLp (a i)) = ⊤) :
    (∫⁻ x : Euclidean n, ∫⁻ s : ι → ℝ, integrand a x s ∂Measure.pi (fun _ => stableLaw α)) =
      ∫⁻ s : ι → ℝ,
        ENNReal.ofReal (Real.pi ^ ((n : ℝ) / 2) * Real.sqrt (atomicMatrix a s).det)
          ∂Measure.pi (fun _ => stableLaw α) := by
  classical
  rw [lintegral_lintegral_swap (measurable_integrand a).aemeasurable]
  apply lintegral_congr_ae
  filter_upwards [stable_atomic_aepos (ι := ι) hα hα₁] with s hs
  have h := atomicMatrix_posDef a s hs span
  have hd := h.det_pos
  have hm : Measurable (fun x => ENNReal.ofReal (Real.exp (-(quadratic (atomicMatrix a s) x)))) :=
    ENNReal.measurable_ofReal.comp
      (Real.measurable_exp.comp (measurable_quadratic_comp measurable_id measurable_const).neg)
  simp only [integrand, ENNReal.ofReal_mul hd.le]
  rw [lintegral_const_mul _ hm, lintegral_positive_quadratic _ h,
    ← ENNReal.ofReal_mul hd.le]
  congr 1
  have hsqrt : 0 < Real.sqrt (atomicMatrix a s).det := Real.sqrt_pos.2 hd
  calc
    _ = (Real.sqrt (atomicMatrix a s).det) ^ 2 *
        (Real.pi ^ ((n : ℝ) / 2) / Real.sqrt (atomicMatrix a s).det) := by
      rw [Real.sq_sqrt hd.le]
    _ = _ := by field_simp

end
end KiwiLean.R192.StablePolarGaussianIntegral
