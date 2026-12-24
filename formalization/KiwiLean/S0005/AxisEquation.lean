import KiwiLean.S0005.AxisVelocity
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

/-! # The Euclidean heat identity for a scalar angular wave -/
noncomputable section
namespace KiwiLean.S0005.Axis.Polar
open MeasureTheory ProbabilityTheory Filter Set Topology Real
set_option autoImplicit false

variable {d : ℕ}

theorem ray_deriv (i : Mode) (e z v : Space d) (r : ℝ) :
    HasDerivAt (fun t => val e i.up (ray z t v)) (first e i v (ray z r v)) r := by
  by_cases a : ray z r v = 0
  · have eq (t : ℝ) : ray z (r+t) v = t • v := by
      unfold ray at a ⊢
      rw [add_smul,← add_assoc,a,zero_add]
    have zero : val e i.up 0 = 0 := by simp [val,Mode.up]
    rw [a,show first e i v 0 = 0 by simp [first],
      hasDerivAt_iff_tendsto_slope_zero,tendsto_zero_iff_norm_tendsto_zero]
    have bound : Tendsto (fun t : ℝ => ‖t‖^(2*i.p+1) * ‖v‖^(2*i.p+2))
        (𝓝[≠] 0) (𝓝 0) := by
      have h := ((tendsto_nhdsWithin_of_tendsto_nhds (s := {0}ᶜ)
        (tendsto_id (x := 𝓝 (0:ℝ)))).norm.pow (2*i.p+1)).mul_const (‖v‖^(2*i.p+2))
      simpa using h
    apply squeeze_zero' (Eventually.of_forall (fun _ => norm_nonneg _)) _ bound
    filter_upwards [self_mem_nhdsWithin] with t ht
    have ne : ‖t‖ ≠ 0 := norm_ne_zero_iff.mpr ht
    rw [a,zero,sub_zero,eq,norm_smul,norm_inv,val,norm_mul,wave_norm,mul_one,norm_pow,
      Complex.norm_real,Real.norm_of_nonneg (norm_nonneg _),norm_smul,mul_pow,Mode.up]
    simp only [Nat.mul_add,Nat.mul_one]
    rw [pow_succ ‖t‖ (2*i.p+1)]
    exact le_of_eq (by field_simp)
  refine first_deriv e i (f := fun t => ray z t v) ?_ a
  simpa [ray] using ((hasDerivAt_id' r).smul_const v).const_add z

theorem variation_eq (hd : 2 ≤ d) {e : Space d} (he : ‖e‖ = 1) (i : Mode) (z : Space d)
    {R : ℝ} (hR : 0 ≤ R) :
    (∫ v, val e i.up (ray z R v) ∂normal d) - val e i.up z =
      ∫ r in (0:ℝ)..R, (2*r:ℂ) * ∫ v, drift e i (ray z r v) ∂normal d := by
  have int := (grow_velocity z e i).joint hR
  have a : ∀ᵐ v ∂normal d,
      (∫ r in Icc (0:ℝ) R, first e i v (ray z r v)) = val e i.up (ray z R v) - val e i.up z := by
    filter_upwards [int.prod_left_ae] with v hv
    rw [integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le hR]
    have h := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun t => val e i.up (ray z t v)) (f' := fun t => first e i v (ray z t v))
      (fun r _ => ray_deriv i e z v r) ((intervalIntegrable_iff_integrableOn_Icc_of_le hR).mpr hv)
    simpa [ray] using h
  have eq := integral_congr_ae a
  rw [integral_sub ((grow_val z e i.up).integrable hR) (integrable_const _),
    integral_const,probReal_univ,one_smul,← integral_integral_swap int] at eq
  rw [← eq,intervalIntegral.integral_of_le hR,integral_Icc_eq_integral_Ioc]
  exact setIntegral_congr_fun measurableSet_Ioc fun r hr => mean_derivative hd he z i hr.1

theorem equation (hd : 2 ≤ d) {e : Space d} (he : ‖e‖ = 1) (i : Mode) (z : Space d)
    {s : ℝ} (hs : 0 < s) :
    (∫ v, val e i.up (ray z (√s) v) ∂normal d) - val e i.up z =
      ∫ t in Icc (0:ℝ) s, ∫ v, drift e i (ray z (√t) v) ∂normal d := by
  let g (t : ℝ) := ∫ v, drift e i (ray z (√t) v) ∂normal d
  have P := sqrt_nonneg s
  have a := intervalIntegral.integral_deriv_smul_comp_of_deriv_nonneg
    (a := 0) (b := √s) (f := fun x : ℝ => x^2) (f' := fun x => 2*x) (g := g)
    (by fun_prop) (fun x _ => by simpa using! (hasDerivAt_id' x).pow 2)
    (fun x hx => mul_nonneg (by norm_num) ((min_eq_left P).symm.le.trans hx.1.le))
  simp only [zero_pow (by decide : 2 ≠ 0),sq_sqrt hs.le,Function.comp_apply] at a
  rw [variation_eq hd he _ _ P,integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le hs.le,
    ← a]
  apply intervalIntegral.integral_congr
  intro r hr
  rw [uIcc_of_le P] at hr
  dsimp only [g]
  rw [sqrt_sq hr.1,Complex.real_smul,Complex.ofReal_mul,Complex.ofReal_ofNat]

#print axioms equation
end KiwiLean.S0005.Axis.Polar
