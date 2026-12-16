import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.Pow.Integral
import Mathlib.Analysis.SpecialFunctions.Gamma.BohrMollerup
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.Tactic

/-! The Cauchy area potential used in CARDY §5. Its singularity
is integrable in two real dimensions, and the potential of
an integrable density is holomorphic away from its support. -/

namespace KiwiLean.R398.Arm.Transform.Stop.Peel

open Set Metric Complex MeasureTheory Filter
open scoped ENNReal ComplexConjugate Topology
noncomputable section

private theorem area_unit_ball : (volume : Measure ℂ).real (ball 0 1) = Real.pi := by
  rw [MeasureTheory.measureReal_def,InnerProductSpace.volume_ball,Complex.finrank_real_complex]
  norm_num [Real.sq_sqrt Real.pi_pos.le,Real.Gamma_two,ENNReal.toReal_ofReal Real.pi_pos.le]

private theorem inv_norm_origin_integrable (R : ℝ) :
    IntegrableOn (fun w : ℂ => ‖w‖⁻¹) (ball 0 R) := by
  rw [integrableOn_fun_norm_addHaar (μ := (volume : Measure ℂ)),Complex.finrank_real_complex]
  apply (integrableOn_const (s := Ioo (0:ℝ) R) (C := (1:ℝ))
    (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_ne_top)).congr_fun _ measurableSet_Ioo
  intro r hr
  have hp := hr.1
  norm_num [smul_eq_mul,hp.ne']

private theorem integral_inv_norm_origin {R : ℝ} (Rp : 0 < R) :
    ∫ w : ℂ in ball 0 R, ‖w‖⁻¹ = 2*Real.pi*R := by
  rw [← integral_indicator measurableSet_ball]
  have eq : (ball (0:ℂ) R).indicator (fun w : ℂ => ‖w‖⁻¹) =
      fun w => (Iio R).indicator (fun r : ℝ => r⁻¹) ‖w‖ := by
    funext w
    simp [indicator]
  rw [eq,integral_fun_norm_addHaar (volume : Measure ℂ),Complex.finrank_real_complex,area_unit_ball]
  have rint :
      (∫ y in Ioi (0 : ℝ), y ^ (2 - 1 : ℕ) • (Iio R).indicator (fun r : ℝ => r⁻¹) y) = R := by
    calc
      _ = ∫ y in Ioi (0 : ℝ), (Iio R).indicator (fun _ : ℝ => (1:ℝ)) y := by
        apply setIntegral_congr_fun measurableSet_Ioi
        intro y hy
        have hn : y ≠ 0 := (show 0 < y from hy).ne'
        by_cases yr : y < R <;> simp [indicator,yr,smul_eq_mul,hn]
      _ = ∫ y in Ioo (0 : ℝ) R, (1:ℝ) := by
        rw [integral_indicator measurableSet_Iio,Measure.restrict_restrict measurableSet_Iio]
        rw [show Iio R ∩ Ioi (0:ℝ) = Ioo 0 R by ext y; exact and_comm]
      _ = _ := by
        rw [setIntegral_const,smul_eq_mul,mul_one,MeasureTheory.measureReal_def,Real.volume_Ioo,
          sub_zero,ENNReal.toReal_ofReal Rp.le]
  rw [rint]
  simp [nsmul_eq_mul,smul_eq_mul]
  ring

private theorem translate_mp (z : ℂ) : MeasurePreserving (fun w : ℂ => w-z) volume volume :=
  ⟨measurable_id.sub_const z,by simpa only [sub_eq_add_neg] using
    (map_add_right_eq_self (volume : Measure ℂ) (-z))⟩

private theorem translate_ball_ind (z : ℂ) (R : ℝ) :
    ((ball z R).indicator (fun w : ℂ => (dist w z)⁻¹)) =
      (ball (0:ℂ) R).indicator (fun w : ℂ => ‖w‖⁻¹) ∘ (fun w : ℂ => w-z) := by
  funext w
  simp [indicator,mem_ball,dist_eq_norm]

theorem integrable_inv_dist_ball (z : ℂ) (R : ℝ) :
    IntegrableOn (fun w : ℂ => (dist w z)⁻¹) (ball z R) := by
  rw [← integrable_indicator_iff measurableSet_ball,translate_ball_ind]
  exact (translate_mp z).integrable_comp_of_integrable ((integrable_indicator_iff measurableSet_ball).2 (inv_norm_origin_integrable R))

theorem integral_inv_dist_ball (z : ℂ) {R : ℝ} (Rp : 0 < R) :
    ∫ w : ℂ in ball z R, (dist w z)⁻¹ = 2*Real.pi*R := by
  rw [← integral_indicator measurableSet_ball,translate_ball_ind]
  have em : MeasurableEmbedding (fun w : ℂ => w-z) :=
    (Homeomorph.addRight (-z)).measurableEmbedding
  calc
    _ = ∫ w : ℂ, (ball (0:ℂ) R).indicator (fun z : ℂ => ‖z‖⁻¹) w :=
      (translate_mp z).integral_comp em _
    _ = _ := by rw [integral_indicator measurableSet_ball]; exact integral_inv_norm_origin Rp

def cauchyPotential (g : ℂ → ℂ) (z : ℂ) : ℂ :=
  (Real.pi:ℂ)⁻¹ * ∫ w : ℂ, (z-w)⁻¹*g w

theorem cauchyPotential_bound {g : ℂ → ℂ} (gm : Measurable g) {z : ℂ} {R ε : ℝ}
    (Rp : 0 < R) (bound : ∀ w, ‖g w‖ ≤ ε)
    (support : ∀ w ∉ ball z R, g w = 0) :
    Integrable (fun w : ℂ => (z-w)⁻¹*g w) ∧ ‖cauchyPotential g z‖ ≤ 2*R*ε := by
  let major := fun w : ℂ => ε * (ball z R).indicator (fun v => (dist v z)⁻¹) w
  have imajor : Integrable major :=
    ((integrable_indicator_iff measurableSet_ball).2 (integrable_inv_dist_ball z R)).const_mul ε
  have dom (w : ℂ) : ‖(z-w)⁻¹*g w‖ ≤ major w := by
    by_cases hw : w ∈ ball z R
    · change _ ≤ ε * (ball z R).indicator _ w
      rw [indicator_of_mem hw,norm_mul,norm_inv,← dist_eq_norm,dist_comm z w,mul_comm ε]
      exact mul_le_mul_of_nonneg_left (bound w) (inv_nonneg.mpr dist_nonneg)
    · simp [major,indicator_of_notMem hw,support w hw]
  have ig : Integrable (fun w : ℂ => (z-w)⁻¹*g w) :=
    imajor.mono' (((measurable_const.sub measurable_id).inv.mul gm).aestronglyMeasurable)
      (Eventually.of_forall dom)
  have size := (norm_integral_le_integral_norm (fun w : ℂ => (z-w)⁻¹*g w)).trans
    (integral_mono ig.norm imajor dom)
  have major_size : (∫ w,major w) = ε*(2*Real.pi*R) := by
    change (∫ w : ℂ, ε * (ball z R).indicator (fun v => (dist v z)⁻¹) w) = _
    rw [integral_const_mul,integral_indicator measurableSet_ball,integral_inv_dist_ball z Rp]
  refine ⟨ig,?_⟩
  rw [major_size] at size
  rw [cauchyPotential,norm_mul,norm_inv,Complex.norm_real,Real.norm_eq_abs,abs_of_pos Real.pi_pos]
  exact (mul_le_mul_of_nonneg_left size (inv_nonneg.mpr Real.pi_pos.le)).trans_eq (by field_simp)

theorem cauchyPotential_differentiableAt {g : ℂ → ℂ} (gm : Measurable g) (gi : Integrable g)
    {z : ℂ} {a : ℝ} (ap : 0 < a) (off : ∀ w ∈ ball z (2*a), g w = 0) :
    DifferentiableAt ℂ (cauchyPotential g) z := by
  let K := fun (x w : ℂ) => (x-w)⁻¹*g w
  let S := fun (x w : ℂ) => (-((x-w)^2)⁻¹)*g w
  have gmK (x : ℂ) : Measurable (K x) := (measurable_const.sub measurable_id).inv.mul gm
  have gmS (x : ℂ) : Measurable (S x) :=
    ((((measurable_const.sub measurable_id).pow_const 2).inv).neg).mul gm
  have far (w : ℂ) (hn : g w ≠ 0) : 2*a ≤ dist w z := le_of_not_gt (fun h => hn (off w h))
  have small (x w : ℂ) (hx : x ∈ ball z a) (hn : g w ≠ 0) : a ≤ ‖x-w‖ := by
    have H := dist_triangle w x z
    rw [dist_comm w x,dist_eq_norm x w] at H
    change dist x z < a at hx
    linarith only [H,hx,far w hn]
  have gz : Integrable (K z) := ((gi.norm).const_mul a⁻¹).mono'
    (gmK z).aestronglyMeasurable (Eventually.of_forall fun w => by
      by_cases null : g w = 0
      · simp [K,null]
      · change ‖(z-w)⁻¹*g w‖ ≤ a⁻¹*‖g w‖
        rw [norm_mul,norm_inv]
        exact mul_le_mul_of_nonneg_right
          (inv_anti₀ ap (small z w (mem_ball_self ap) null)) (norm_nonneg _))
  have diff (w : ℂ) (x : ℂ) (hx : x ∈ ball z a) : HasDerivAt (K · w) (S x w) x := by
    by_cases null : g w = 0
    · simpa only [K,S,null,mul_zero] using (hasDerivAt_const x (0:ℂ))
    · have hnot : x-w ≠ 0 := norm_ne_zero_iff.mp ((lt_of_lt_of_le ap (small x w hx null)).ne')
      have hd : HasDerivAt (fun y : ℂ => y-w) 1 x := (hasDerivAt_id x).sub_const w
      simpa only [K,S,Pi.inv_apply,neg_div,one_div,neg_mul] using
        ((hd.inv hnot).mul_const (g w))
  have estimate (w : ℂ) (x : ℂ) (hx : x ∈ ball z a) : ‖S x w‖ ≤ (a^2)⁻¹*‖g w‖ := by
    by_cases null : g w = 0
    · simp [S,null]
    · change ‖(-((x-w)^2)⁻¹)*g w‖ ≤ (a^2)⁻¹*‖g w‖
      rw [norm_mul,norm_neg,norm_inv,norm_pow]
      exact mul_le_mul_of_nonneg_right (inv_anti₀ (sq_pos_of_pos ap)
        (pow_le_pow_left₀ ap.le (small x w hx null) _)) (norm_nonneg _)
  obtain ⟨_,H⟩ := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (s := ball z a) (F := K) (F' := S) (bound := fun w => (a^2)⁻¹*‖g w‖)
    (ball_mem_nhds z ap) (Eventually.of_forall fun x => (gmK x).aestronglyMeasurable)
    gz (gmS z).aestronglyMeasurable (Eventually.of_forall estimate) (gi.norm.const_mul _)
    (Eventually.of_forall diff)
  exact (H.const_mul (Real.pi:ℂ)⁻¹).differentiableAt

#print axioms integral_inv_dist_ball
#print axioms cauchyPotential_bound
#print axioms cauchyPotential_differentiableAt

end
end KiwiLean.R398.Arm.Transform.Stop.Peel

