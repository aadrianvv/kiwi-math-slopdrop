import KiwiLean.R405.ConeDensityLocal
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.Ring

namespace KiwiLean.R405
open MeasureTheory Set Filter Function intervalIntegral
open scoped Topology
noncomputable section

/-- Literal length of a straight radial path in one genuine coordinate. Its
velocity is the constant w and the density is evaluated at the actual point. -/
def coneRadialLength (ρ:ℂ→ℝ) (v w:ℂ) : ℝ :=
  ∫ t in (0:ℝ)..1, ρ (v+t • w)*‖w‖

/-- Local integrable finite-order cone singularities have vanishing radial
length with an explicit exponent, including a marked endpoint. -/
theorem cone_radial_length_bound {ρ:ℂ→ℝ} (hm:Measurable ρ)
    {v w:ℂ} {B r p:ℝ} (hB:0≤B) (hp:-1<p)
    (hw:‖w‖<r)
    (hlocal:∀ z:ℂ,z≠v→‖z-v‖<r→‖ρ z‖≤B*‖z-v‖^p) :
    |coneRadialLength ρ v w|≤(B*‖w‖^(p+1))/(p+1) := by
  by_cases hz:w=0
  · subst w
    simp [coneRadialLength,Real.zero_rpow (by linarith : p+1≠0)]
  have wn : 0<‖w‖ := norm_pos_iff.mpr hz
  let C := B*‖w‖^(p+1)
  have Cn : 0≤C := by positivity
  have E (t:ℝ) : ‖v+t • w-v‖= |t| * ‖w‖ := by
    rw [add_sub_cancel_left,norm_smul,Real.norm_eq_abs]
  have hbound : ∀ᵐ t ∂volume.restrict (Ioc (0:ℝ) 1),
      ‖ρ (v+t • w)*‖w‖‖≤C * |t|^p := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    have H := hlocal (v+t • w) (by
      intro h
      have h0:t • w=0 := add_eq_left.mp h
      exact hz ((smul_eq_zero.mp h0).resolve_left ht.1.ne')) (by
      rw [E,abs_of_pos ht.1]
      exact lt_of_le_of_lt (by nlinarith [ht.2,wn]) hw)
    rw [norm_mul,Real.norm_eq_abs ‖w‖,abs_of_nonneg (norm_nonneg w)]
    calc
      _ ≤ (B*(|t| * ‖w‖)^p)*‖w‖ := mul_le_mul_of_nonneg_right (by rwa [E] at H) wn.le
      _ = C * |t|^p := by
        rw [Real.mul_rpow (abs_nonneg _) wn.le]
        unfold C
        rw [Real.rpow_add_one wn.ne']
        ring
  have I : IntervalIntegrable (fun t:ℝ=>C * |t|^p) volume 0 1 :=
    by simpa only [sub_zero] using (cone_power_integrable (a:=0) (b:=1) (c:=0) hp).const_mul C
  have If : IntervalIntegrable (fun t:ℝ=>ρ (v+t • w)*‖w‖) volume 0 1 := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one]
    exact Integrable.mono' ((intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp I)
      ((hm.comp (continuous_const.add (continuous_id.smul continuous_const)).measurable).mul_const _).aestronglyMeasurable hbound
  have hI : (∫ t in (0:ℝ)..1, C * |t|^p)=C/(p+1) := by
    rw [intervalIntegral.integral_const_mul]
    have K : (∫ t in (0:ℝ)..1, |t|^p) = 1/(p+1) := by
      calc
        _ = ∫ t in (0:ℝ)..1, t^p := by
          apply intervalIntegral.integral_congr_ae_restrict
          rw [uIoc_of_le zero_le_one]
          filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
          rw [abs_of_pos ht.1]
        _ = _ := by
          rw [integral_rpow]
          · simp [Real.zero_rpow (by linarith : p+1≠0)]
          · exact Or.inl hp
    rw [K]
    ring
  unfold coneRadialLength
  rw [←hI,←Real.norm_eq_abs]
  have hcc : ∀ᵐ t ∂volume.restrict (Icc (0:ℝ) 1), ‖ρ (v+t • w)*‖w‖‖≤C * |t|^p := by
    rw [←restrict_Ioc_eq_restrict_Icc]
    exact hbound
  exact (intervalIntegral.norm_integral_le_integral_norm zero_le_one).trans
    (intervalIntegral.integral_mono_ae_restrict zero_le_one If.norm I hcc)

#print axioms cone_radial_length_bound
end
end KiwiLean.R405
