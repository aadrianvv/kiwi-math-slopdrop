import KiwiLean.P4b.FBMIntegral
import KiwiLean.P4b.FBMScale
import KiwiLean.P4b.LampertiLaw

/-! The canonical stationary process obtained by integrating the given
fractional Brownian motion, with the normalization of equation (2). -/
namespace KiwiLean.P4b.FBM
open MeasureTheory ProbabilityTheory Filter Set Real
open scoped Topology
noncomputable section

universe u
variable {h : ℝ} (F : FBM.{u} h)

def transform (s : ℝ) (ω : F.Ω) := weight h s * F.area ω (exp s)

theorem transform_gaussian : IsGaussianProcess F.transform F.μ :=
  F.log_area_gaussian.smul (weight h)

theorem transform_centered (s : ℝ) : (∫ ω, F.transform s ω ∂F.μ) = 0 := by
  unfold transform
  rw [integral_const_mul,F.area_centered (exp_pos _),mul_zero]

theorem transform_covariance (hh : 0 < h) (s t : ℝ) :
    cov[F.transform s, F.transform t; F.μ] = R h |s-t| := by
  wlog hst : s ≤ t generalizing s t
  · rw [covariance_comm,abs_sub_comm]
    exact this t s (le_of_not_ge hst)
  rw [covariance,F.transform_centered,F.transform_centered,
    abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr hst)]
  simp only [sub_zero,transform]
  simp_rw [mul_mul_mul_comm (weight h s) _ (weight h t)]
  rw [integral_const_mul,F.area_second hh (exp_pos _) (exp_le_exp.mpr hst)]
  exact scaled_kernel hh hst

def toLamperti (hh : 0 < h) : LampertiLaw.{u} h where
  Ω := F.Ω
  μ := F.μ
  X := F.transform
  measurable s := measurable_const.mul (F.area_measurable (exp_pos s))
  paths := Eventually.of_forall fun ω ↦
    (show Continuous (weight h) by unfold weight; fun_prop).mul
      ((F.area_continuous ω).comp Real.continuous_exp)
  gaussian := F.transform_gaussian
  centered := F.transform_centered
  covariance := F.transform_covariance hh

/-- Definitionally the level-one transfer's Rescales predicate. -/
theorem rescales (hh : 0 < h) :
    ∀ᵐ ω ∂(F.toLamperti hh).μ, F.area ω 0 = 0 ∧
      Tendsto (F.area ω) (𝓝[>] (0:ℝ)) (𝓝 0) ∧
      ∀ s : ℝ, (F.toLamperti hh).X s ω =
        √(2+2*h) * exp (-(1+h)*s) * F.area ω (exp s) := by
  refine Eventually.of_forall fun ω ↦ ⟨F.area_zero ω,?_,fun _ ↦ rfl⟩
  have he := (F.area_continuous ω).continuousAt (x := 0)
  rw [ContinuousAt,F.area_zero] at he
  exact he.mono_left nhdsWithin_le_nhds

#print axioms transform_covariance
#print axioms toLamperti
#print axioms rescales
end
end KiwiLean.P4b.FBM
