import KiwiLean.R398.PeelScenePower
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import Mathlib.RingTheory.Norm.Transitivity
import Mathlib.RingTheory.Complex
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Analytic area controls energy on vertical slices

Work in log-polar coordinates. The ordinary two-dimensional
change-of-variables formula applies to the holomorphic composition;
its real Jacobian is the squared speed. Only the part whose image
lies in the physical ball is charged.
-/

namespace KiwiLean.R398.Arm.Transform.Stop.Peel

open KiwiLean.R404.Triangular Set Filter Metric Real Cardy Boundary
open scoped Topology
noncomputable section

namespace Crosscut
open MeasureTheory

def energy (F : ℂ → ℂ) (S : Set ℂ) := S.indicator (fun z => ‖deriv F z‖ ^ 2)

theorem energy_nonneg (F : ℂ → ℂ) (S : Set ℂ) (w : ℂ) : 0 ≤ energy F S w :=
  indicator_nonneg (fun _ _ => sq_nonneg _) _

theorem area {F : ℂ → ℂ} {S : Set ℂ} (op : IsOpen S) (diff : DifferentiableOn ℂ F S)
    (inj : InjOn F S) {z : ℂ} {R : ℝ} (rp : 0 < R) (cap : MapsTo F S (ball z R)) :
    Integrable (energy F S) volume ∧ (∫ w : ℂ, energy F S w) ≤ 4*R^2 := by
  let L := fun w => (ContinuousLinearMap.toSpanSingleton ℂ (deriv F w)).restrictScalars ℝ
  have df : ∀ w ∈ S, HasFDerivWithinAt F (L w) S w := fun w hw =>
    ((diff.differentiableAt (op.mem_nhds hw)).hasDerivAt.hasFDerivAt.restrictScalars
      ℝ).hasFDerivWithinAt
  have jac : (fun w => |(L w).det| • (1:ℝ)) = fun w => ‖deriv F w‖^2 := by
    funext w
    simp [L,ContinuousLinearMap.det,LinearMap.det_restrictScalars,Algebra.norm_complex_eq,
      Complex.normSq_eq_norm_sq]
  have finite : volume (F '' S) ≠ ⊤ :=
    ((measure_mono cap.image_subset).trans_lt measure_ball_lt_top).ne
  have i := integrableOn_image_iff_integrableOn_abs_det_fderiv_smul volume op.measurableSet
    df inj (fun _ => (1:ℝ))
  have eq := integral_image_eq_integral_abs_det_fderiv_smul volume op.measurableSet
    df inj (fun _ => (1:ℝ))
  rw [jac] at i eq
  refine ⟨(i.mp (integrableOn_const finite)).integrable_indicator op.measurableSet,?_⟩
  rw [energy,integral_indicator op.measurableSet,← eq,setIntegral_const,smul_eq_mul,mul_one]
  refine (measureReal_mono cap.image_subset measure_ball_lt_top.ne).trans ?_
  rw [Measure.real,Complex.volume_ball,ENNReal.toReal_mul,ENNReal.toReal_pow,
    ENNReal.toReal_ofReal rp.le,ENNReal.coe_toReal,NNReal.coe_real_pi,mul_comm]
  exact mul_le_mul_of_nonneg_right pi_le_four (sq_nonneg _)

def point (x y : ℝ) : ℂ := ⟨x,y⟩

theorem point_eq (x y : ℝ) : point x y = (x:ℂ) + y*Complex.I :=
  (Complex.re_add_im (point x y)).symm

theorem slice {f : ℂ → ℝ} (int : Integrable f volume) (pos : ∀ w, 0 ≤ f w)
    {A B e : ℝ} (lt : A < B) (small : (∫ w : ℂ, f w) < (B-A)*e) :
    ∃ x ∈ Ioo A B, Integrable (fun y => f (point x y)) volume ∧
      (∫ y : ℝ, f (point x y)) ≤ e := by
  let g := f ∘ Complex.measurableEquivRealProd.symm
  have mp := Complex.volume_preserving_equiv_real_prod.symm _
  have gi : Integrable g (volume.prod volume) := by
    rw [← Measure.volume_eq_prod]
    exact (mp.integrable_comp int.aestronglyMeasurable).mpr int
  have eq : (∫ x : ℝ, ∫ y : ℝ, g (x,y)) = ∫ w : ℂ, f w := by
    rw [← integral_prod g gi,← Measure.volume_eq_prod]
    exact mp.integral_comp Complex.measurableEquivRealProd.symm.measurableEmbedding f
  by_contra! no
  have le : (∫ _ : ℝ in Ioo A B, e) ≤ ∫ x : ℝ in Ioo A B, ∫ y : ℝ, g (x,y) := by
    apply setIntegral_mono_ae_restrict (integrableOn_const (by rw [Real.volume_Ioo];exact ENNReal.ofReal_ne_top)) gi.integral_prod_left.integrableOn
    filter_upwards [ae_restrict_mem measurableSet_Ioo,ae_restrict_of_ae gi.prod_right_ae]
      with x hx i
    exact (no x hx i).le
  have ge : 0 ≤ᵐ[volume] fun x : ℝ => ∫ y : ℝ, g (x,y) :=
    Eventually.of_forall fun x => integral_nonneg (fun _ => pos _)
  have cmp := le.trans (setIntegral_le_integral gi.integral_prod_left ge)
  rw [eq,setIntegral_const,Real.volume_real_Ioo,max_eq_left (sub_nonneg.mpr lt.le),
    smul_eq_mul] at cmp
  exact small.not_ge cmp


end Crosscut
end
end KiwiLean.R398.Arm.Transform.Stop.Peel
