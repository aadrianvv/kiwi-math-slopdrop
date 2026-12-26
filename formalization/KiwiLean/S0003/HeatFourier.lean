import KiwiLean.S0003.GaussianKernel
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic

/-! A Gaussian smoothing of a finite measure determines the measure.
Its characteristic function is obtained by dividing the transformed
smoothing by a nonvanishing Gaussian integral. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.S0003
open Set Filter Real MeasureTheory
open scoped Topology
open scoped RealInnerProductSpace
namespace Newton
open Arrangement
open scoped ENNReal

variable {d : ℕ}

def heatAverage (μ : Measure (Space d)) (c : ℝ) (z : Space d) :=
  ∫⁻ x, heat c (z,x) ∂μ

def wave (c : ℝ) (u x z : Space d) : ℂ :=
  (exp (-c * ‖z-x‖^2) : ℂ) * Complex.exp ((⟪z,u⟫:ℂ) * Complex.I)

lemma wave_norm (c : ℝ) (u x z : Space d) :
    ‖wave c u x z‖ = exp (-c * ‖z-x‖^2) := by
  rw [wave,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (exp_pos _),Complex.norm_exp]
  simp

lemma wave_integrable (μ : Measure (Space d)) [IsFiniteMeasure μ] {c : ℝ} (cp : 0 < c)
    (u : Space d) : Integrable (Function.uncurry (wave c u)) (μ.prod volume) := by
  have H (x : Space d) : (∫ z, ‖wave c u x z‖) = (π/c) ^ ((d:ℝ)/2) := by
    simp_rw [wave_norm]
    rw [integral_sub_right_eq_self (fun z : Space d => exp (-c * ‖z‖^2)),
      GaussianFourier.integral_rexp_neg_mul_sq_norm cp,finrank_euclideanSpace_fin]
  rw [integrable_prod_iff (by unfold Function.uncurry wave; fun_prop)]
  refine ⟨Eventually.of_forall fun x => ?_,?_⟩
  · have Q : Integrable (fun z => ‖wave c u x z‖) := by
      by_contra e
      exact (by positivity : 0 < (π/c)^((d:ℝ)/2)).ne (H x ▸ (integral_undef e).symm)
    exact (integrable_norm_iff (by unfold wave;fun_prop)).mp Q
  change Integrable (fun x => ∫ z, ‖wave c u x z‖) μ
  simp_rw [H]
  exact integrable_const _

def fourierCoeff (c : ℝ) (u : Space d) :=
  ∫ z : Space d, Complex.exp (-(c:ℂ)*‖z‖^2 + Complex.I * ⟪u,z⟫)

lemma fourier_ne {c : ℝ} (cp : 0 < c) (u : Space d) : fourierCoeff c u ≠ 0 := by
  unfold fourierCoeff
  rw [GaussianFourier.integral_cexp_neg_mul_sq_norm_add (show 0 < (c:ℂ).re from cp)]
  apply mul_ne_zero _ (Complex.exp_ne_zero _)
  exact (Complex.cpow_ne_zero_iff).mpr (Or.inl
    (div_ne_zero (Complex.ofReal_ne_zero.mpr pi_ne_zero) (Complex.ofReal_ne_zero.mpr cp.ne')))

lemma wave_transform (c : ℝ) (u x : Space d) :
    (∫ z, wave c u x z) =
      Complex.exp ((⟪x,u⟫:ℂ)*Complex.I) * fourierCoeff c u := by
  rw [← integral_add_right_eq_self (wave c u x) x,fourierCoeff,← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun z => ?_)
  dsimp only
  rw [wave,add_sub_cancel_right,inner_add_left,real_inner_comm z,Complex.ofReal_exp,
    ← Complex.exp_add,← Complex.exp_add]
  push_cast
  congr 1
  ring

lemma average_transform (μ : Measure (Space d)) [IsFiniteMeasure μ] {c : ℝ} (cp : 0 < c)
    (u : Space d) :
    (∫ z, ((heatAverage μ c z).toReal : ℂ) * Complex.exp ((⟪z,u⟫:ℂ)*Complex.I)) =
      charFun μ u * fourierCoeff c u := by
  rw [charFun,← integral_mul_const]
  simp_rw [← wave_transform]
  rw [integral_integral_swap (wave_integrable μ cp u)]
  refine integral_congr_ae (Eventually.of_forall fun z => ?_)
  have I : Integrable (fun x => exp (-c * ‖z-x‖^2)) μ := by
    refine Integrable.mono' (integrable_const (1:ℝ)) (by fun_prop) (Eventually.of_forall fun x => ?_)
    rw [Real.norm_eq_abs,abs_of_pos (exp_pos _)]
    exact exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (by linarith) (sq_nonneg _))
  have N : 0 ≤ᵐ[μ] (fun x => exp (-c * ‖z-x‖^2)) := Eventually.of_forall fun x => (exp_pos _).le
  dsimp only [heatAverage,heat,wave]
  rw [← ofReal_integral_eq_lintegral_ofReal I N,ENNReal.toReal_ofReal (integral_nonneg_of_ae N),
    integral_mul_const,integral_complex_ofReal]

theorem heat_ext (μ ν : Measure (Space d)) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    {c : ℝ} (cp : 0 < c) (e : heatAverage μ c =ᵐ[volume] heatAverage ν c) : μ = ν := by
  apply Measure.ext_of_charFun
  ext1 u
  apply mul_right_cancel₀ (fourier_ne cp u)
  rw [← average_transform μ cp,← average_transform ν cp]
  exact integral_congr_ae (e.mono fun z ez => by simp only [ez])

end Newton
end KiwiLean.S0003
