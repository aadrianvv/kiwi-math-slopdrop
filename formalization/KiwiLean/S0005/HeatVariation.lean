import KiwiLean.S0005.HeatLines
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

/-! S0005. Integrate along a ray, including rays through the origin.
The extra two powers of the radius in the lifted mode make its first
derivative zero at the origin. -/
noncomputable section
namespace KiwiLean.S0005.Heat
open ProbabilityTheory MeasureTheory Filter Set Complex Topology
set_option autoImplicit false

theorem ray_deriv (i : Mode) (z : ℂ) (p : Pair) (r : ℝ) :
    HasDerivAt (fun t => i.up.H (ray z t p)) (slope i (ξ p) (ray z r p)) r := by
  by_cases e : ray z r p = 0
  · have eq (t : ℝ) : ray z (r+t) p = (t:ℂ)*ξ p := by
      unfold ray at e ⊢
      rw [ofReal_add,add_mul,← add_assoc,e,zero_add]
    have zero : i.up.H 0 = 0 := by simp [Mode.H,Mode.up,harmonic]
    rw [e,show slope i (ξ p) 0 = 0 by simp [slope,grad,harmonic],
      hasDerivAt_iff_tendsto_slope_zero,tendsto_zero_iff_norm_tendsto_zero]
    have bound : Tendsto (fun t : ℝ => ‖t‖^(2*i.p+1) * ‖ξ p‖^(2*i.p+2))
        (𝓝[≠] 0) (𝓝 0) := by
      have h := ((tendsto_nhdsWithin_of_tendsto_nhds (s := {0}ᶜ)
        (tendsto_id (x := 𝓝 (0:ℝ)))).norm.pow (2*i.p+1)).mul_const (‖ξ p‖^(2*i.p+2))
      simpa using h
    apply squeeze_zero' (Eventually.of_forall (fun _ => norm_nonneg _)) _ bound
    filter_upwards [self_mem_nhdsWithin] with t ht
    have ne : ‖t‖ ≠ 0 := norm_ne_zero_iff.mpr ht
    rw [e,zero,sub_zero,eq,norm_smul,norm_inv]
    apply (mul_le_mul_of_nonneg_left (norm_harmonic_le (2*i.up.p) i.up.k _) (by positivity)).trans
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,← Real.norm_eq_abs,mul_pow,Mode.up]
    simp only [Nat.mul_add,Nat.mul_one]
    rw [pow_succ ‖t‖ (2*i.p+1)]
    exact le_of_eq (by field_simp)
  refine slope_deriv (f := fun t => ray z t p) i ?_ e
  simpa [ray] using! (((hasDerivAt_id' r).ofReal_comp.mul_const (ξ p)).const_add z)

theorem variation (i : Mode) (z : ℂ) {R : ℝ} (hR : 0 ≤ R) :
    (∫ p, i.up.H (ray z R p) ∂normalPair) - i.up.H z =
      ∫ r in (0:ℝ)..R, (2*r:ℂ) * (i.lap:ℂ) * ∫ p, i.H (ray z r p) ∂normalPair := by
  have int := (growVelocity z i).joint hR
  have a : ∀ᵐ p ∂normalPair,
      (∫ r in Icc (0:ℝ) R, slope i (ξ p) (ray z r p)) = i.up.H (ray z R p) - i.up.H z := by
    filter_upwards [int.prod_left_ae] with p hp
    rw [integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le hR]
    have h := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun t => i.up.H (ray z t p)) (f' := fun t => slope i (ξ p) (ray z t p))
      (fun r _ => ray_deriv i z p r) ((intervalIntegrable_iff_integrableOn_Icc_of_le hR).mpr hp)
    simpa [ray] using h
  have eq := integral_congr_ae a
  rw [integral_sub ((growH z i.up).integrable hR) (integrable_const _),
    integral_const,probReal_univ,one_smul,← integral_integral_swap int] at eq
  rw [← eq,intervalIntegral.integral_of_le hR,integral_Icc_eq_integral_Ioc]
  exact setIntegral_congr_fun measurableSet_Ioc fun r hr => gaussian_trace i z hr.1

#print axioms variation
end KiwiLean.S0005.Heat
