import KiwiLean.S0003.PositiveKernel
import KiwiLean.S0003.AngularLaw
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform

/-! The Euclidean Gaussian is positive definite, by its realization
as an integral of nonnegative rank-one kernels. -/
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

def heat (c : ℝ) (p : Space d × Space d) :=
  ENNReal.ofReal (exp (-c * ‖p.1-p.2‖^2))

def normalizer (d : ℕ) (c : ℝ) := (π / (4*c)) ^ ((d:ℝ)/2)

lemma heat_atom (c : ℝ) (x y z : Space d) :
    exp (-(2*c)*‖z-x‖^2) * exp (-(2*c)*‖z-y‖^2) =
    exp (-c*‖x-y‖^2) * exp (-(4*c)*‖z-(1/2:ℝ) • (x+y)‖^2) := by
  have B := parallelogram_law_with_norm ℝ (z-x) (z-y)
  rw [show z-x+(z-y) = (2:ℝ) • (z-(1/2:ℝ) • (x+y)) by module,
    show z-x-(z-y) = -(x-y) by abel,norm_smul,Real.norm_eq_abs,abs_of_pos (by norm_num),
    mul_pow,norm_neg] at B
  rw [← exp_add,← exp_add]
  exact congrArg exp (by linarith [congrArg (fun q => c*q) B])

lemma heat_inner {c : ℝ} (cp : 0 < c) (x y : Space d) :
    (∫⁻ z : Space d, heat (2*c) (z,x) * heat (2*c) (z,y)) =
      ENNReal.ofReal (normalizer d c) * heat c (x,y) := by
  let f := fun z : Space d => exp (-(2*c)*‖z-x‖^2) * exp (-(2*c)*‖z-y‖^2)
  have E : (∫ z, f z) = normalizer d c * exp (-c*‖x-y‖^2) := by
    unfold f
    simp_rw [heat_atom]
    rw [integral_const_mul,integral_sub_right_eq_self (fun z : Space d => exp (-(4*c)*‖z‖^2)),
      GaussianFourier.integral_rexp_neg_mul_sq_norm (by positivity),finrank_euclideanSpace_fin,
      mul_comm]
    rfl
  have Z : 0 < normalizer d c := by unfold normalizer; positivity
  have I : Integrable f := by
    by_contra e
    rw [integral_undef e] at E
    exact (mul_pos Z (exp_pos _)).ne E
  have H := ofReal_integral_eq_lintegral_ofReal I
    (Eventually.of_forall fun z => mul_nonneg (exp_pos _).le (exp_pos _).le)
  rw [E,ENNReal.ofReal_mul Z.le] at H
  refine Eq.trans ?_ H.symm
  refine lintegral_congr_ae (Eventually.of_forall fun z => ?_)
  exact (ENNReal.ofReal_mul (exp_pos _).le).symm

lemma heat_meas (c : ℝ) : Measurable (heat (d := d) c) := by
  unfold heat
  fun_prop

theorem heat_positive (μ ν : Measure (Space d)) [SFinite μ] [SFinite ν]
    {c : ℝ} (cp : 0 < c) : Positive μ ν (heat c) := by
  have Z : 0 < normalizer d c := by unfold normalizer; positivity
  apply positive_cancel μ ν (heat_meas _) (ENNReal.ofReal_pos.mpr Z).ne' ENNReal.ofReal_ne_top
  let K := fun (z : Space d) (p : Space d × Space d) =>
    heat (2*c) (z,p.1) * heat (2*c) (z,p.2)
  have T : (fun p : Space d × Space d => ENNReal.ofReal (normalizer d c) * heat c p) =
      fun p => ∫⁻ z, K z p := funext fun p => (heat_inner cp p.1 p.2).symm
  rw [T]
  apply positive_integral μ ν
  · unfold K heat Function.uncurry
    fun_prop
  exact Eventually.of_forall fun z => positive_outer μ ν
    (f := fun x => heat (2*c) (z,x)) ((heat_meas _).comp (measurable_const.prodMk measurable_id))

end Newton
end KiwiLean.S0003
