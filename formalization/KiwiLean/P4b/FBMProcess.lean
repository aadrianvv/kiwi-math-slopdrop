import KiwiLean.P4b.FBMKernel
import KiwiLean.P4e.PathGaussian
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-! Standard fractional Brownian motion on the positive time axis.
The realization uses a continuous process on ℝ; only its nonnegative-time
covariance is prescribed. A process on [0,∞) may be extended constantly
to negative times. No path-integral Gaussianity or moment bound is assumed. -/
namespace KiwiLean.P4b
open MeasureTheory ProbabilityTheory Set Real
open scoped unitInterval
noncomputable section

universe u

structure FBM (h : ℝ) where
  Ω : Type u
  [space : MeasurableSpace Ω]
  μ : Measure Ω
  [prob : IsProbabilityMeasure μ]
  B : ℝ → Ω → ℝ
  measurable : ∀ t, Measurable (B t)
  paths : ∀ ω, Continuous (fun t ↦ B t ω)
  gaussian : IsGaussianProcess B μ
  centered : ∀ t, ∫ ω, B t ω ∂μ = 0
  second : ∀ x y, 0 ≤ x → 0 ≤ y →
    (∫ ω, B x ω * B y ω ∂μ) = fractionalCov h x y

attribute [instance] FBM.space FBM.prob

namespace FBM
variable {h : ℝ} (F : FBM h)

def area (ω : F.Ω) (t : ℝ) := ∫ u in (0:ℝ)..t, F.B u ω

theorem area_continuous (ω : F.Ω) : Continuous (F.area ω) :=
  intervalIntegral.continuous_primitive
    (fun a b ↦ (F.paths ω).intervalIntegrable a b) 0

@[simp] theorem area_zero (ω : F.Ω) : F.area ω 0 = 0 := by simp [area]

def block (M : ℝ) (ω : F.Ω) : C(I, ℝ) :=
  ⟨fun z ↦ F.B (M * z) ω, (F.paths ω).comp (continuous_const.mul continuous_subtype_val)⟩

theorem block_measurable (M : ℝ) : Measurable (F.block M) :=
  ContinuousMap.measurable_iff_eval.2 fun z ↦ F.measurable (M * z)

theorem block_law (M : ℝ) : HasGaussianLaw (F.block M) F.μ := by
  have hm := (F.block_measurable M).aemeasurable (μ := F.μ)
  exact ⟨hm, KiwiLean.P4e.path_gaussian hm
    (F.gaussian.comp_right (fun z : I ↦ M * z)) (fun z ↦ F.centered (M*z))⟩

def rescale (M t : ℝ) : I := projIcc 0 1 zero_le_one (t/M)

theorem rescale_continuous (M : ℝ) : Continuous (rescale M) :=
  continuous_projIcc.comp (continuous_id.div_const M)

theorem block_rescale {M t : ℝ} (hM : 0 < M) (ht : 0 ≤ t) (ht' : t ≤ M) (ω : F.Ω) :
    F.block M ω (rescale M t) = F.B t ω := by
  have hm : t / M ∈ Icc (0:ℝ) 1 :=
    ⟨div_nonneg ht hM.le, (div_le_one hM).2 ht'⟩
  change F.B (M * (projIcc 0 1 zero_le_one (t/M) : ℝ)) ω = F.B t ω
  rw [projIcc_of_mem _ hm]
  exact congrArg (fun u ↦ F.B u ω) (mul_div_cancel₀ _ hM.ne')

def areaCLM (M t : ℝ) : C(I, ℝ) →L[ℝ] ℝ :=
  LinearMap.mkContinuous
    { toFun := fun f ↦ ∫ u in (0:ℝ)..t, f (rescale M u)
      map_add' := fun f g ↦ intervalIntegral.integral_add
        ((f.continuous.comp (rescale_continuous M)).intervalIntegrable _ _)
        ((g.continuous.comp (rescale_continuous M)).intervalIntegrable _ _)
      map_smul' := fun c f ↦ intervalIntegral.integral_const_mul c _ }
    |t-0| (fun f ↦ by
      rw [mul_comm]
      exact intervalIntegral.norm_integral_le_of_norm_le_const
        fun u _ ↦ f.norm_coe_le_norm (rescale M u))

theorem areaCLM_block {M t : ℝ} (hM : 0 < M) (ht : 0 ≤ t) (ht' : t ≤ M) (ω : F.Ω) :
    areaCLM M t (F.block M ω) = F.area ω t := by
  apply intervalIntegral.integral_congr
  intro u hu
  rw [uIcc_of_le ht] at hu
  exact F.block_rescale hM hu.1 (hu.2.trans ht') ω

theorem area_measurable {t : ℝ} (ht : 0 < t) : Measurable (fun ω ↦ F.area ω t) := by
  have he : (fun ω ↦ F.area ω t) = (areaCLM t t) ∘ (F.block t) :=
    funext fun ω ↦ (F.areaCLM_block ht ht.le le_rfl ω).symm
  rw [he]
  exact (areaCLM t t).measurable.comp (F.block_measurable t)

#print axioms block_law
#print axioms areaCLM_block
end FBM
end
end KiwiLean.P4b
