import BoundedCesaroShift
import Mathlib.Analysis.SpecialFunctions.Exp
namespace KiwiLean.P3a
open Filter
open scoped Topology BigOperators

noncomputable def radialParameter (x : ℝ) : ℝ := Real.exp (-Real.exp (-x))

theorem radialParameter_pos (x : ℝ) : 0<radialParameter x := Real.exp_pos _
theorem radialParameter_lt_one (x : ℝ) : radialParameter x<1 := by
  rw [radialParameter,← Real.exp_zero]
  exact Real.exp_lt_exp.mpr (neg_lt_zero.mpr (Real.exp_pos _))

theorem radialParameter_continuous : Continuous radialParameter :=
  (continuous_id.neg.rexp.neg.rexp : Continuous (fun x : ℝ => Real.exp (-Real.exp (-x))))

theorem radialParameter_tendsto_one : Tendsto radialParameter atTop (𝓝 1) := by
  unfold radialParameter
  simpa only [Real.exp_zero,neg_zero] using Real.tendsto_exp_neg_atTop_nhds_zero.neg.rexp

theorem radialParameter_pow (x : ℝ) {k : ℕ} (hk : k ≠ 0) :
    radialParameter x ^ k = radialParameter (x-Real.log (k:ℝ)) := by
  have K : 0 < (k:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hk
  unfold radialParameter
  rw [← Real.exp_nat_mul,neg_sub,Real.exp_sub,Real.exp_log K,Real.exp_neg x,div_eq_mul_inv]
  congr 1
  ring

theorem radial_gap_comparable {x : ℝ} (hx : 0≤x) :
    Real.exp (-x)/2 ≤ 1-radialParameter x ∧ 1-radialParameter x ≤ Real.exp (-x) := by
  let u := Real.exp (-x)
  have hu : 0 < u := Real.exp_pos _
  have hu1 : u ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  change u/2≤1-Real.exp (-u) ∧ 1-Real.exp (-u)≤u
  refine ⟨?_,by linarith [Real.add_one_le_exp (-u)]⟩
  have h : Real.exp (-u) ≤ (u+1)⁻¹ := by
    rw [Real.exp_neg]
    exact inv_anti₀ (by linarith) (Real.add_one_le_exp u)
  have h' : (u+1)⁻¹ ≤ 1-u/2 := by
    rw [inv_eq_one_div,div_le_iff₀ (by linarith : 0<u+1)]
    nlinarith [mul_nonneg hu.le (sub_nonneg.mpr hu1)]
  linarith [h.trans h']

theorem radial_log_gap_bounds (x : ℝ) (hx : 0≤x) :
    -x-Real.log 2 ≤ Real.log (1-radialParameter x) ∧
      Real.log (1-radialParameter x) ≤ -x := by
  have H := radial_gap_comparable hx
  have hL := Real.log_le_log (div_pos (Real.exp_pos _) (by norm_num : (0:ℝ)<2)) H.1
  have hU := Real.log_le_log (sub_pos.mpr (radialParameter_lt_one x)) H.2
  rw [Real.log_div (Real.exp_ne_zero _) (by norm_num : (2:ℝ)≠0),Real.log_exp] at hL
  simpa only [Real.log_exp] using And.intro hL hU

theorem radial_log_gap_slope :
    Tendsto (fun x : ℝ => Real.log (1-radialParameter x)/x) atTop (𝓝 (-1)) := by
  have htop : Tendsto (fun x : ℝ => -1 - Real.log 2/x) atTop (𝓝 (-1)) := by
    simpa only [sub_zero] using
      tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop tendsto_id :
        Tendsto (fun x : ℝ => Real.log 2/x) atTop (𝓝 0))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' htop tendsto_const_nhds ?_ ?_
  · filter_upwards [eventually_ge_atTop (1:ℝ)] with x hx
    have H := (radial_log_gap_bounds x (by linarith)).1
    have hpos : 0<x := by linarith
    have hh := div_le_div_of_nonneg_right H hpos.le
    rwa [sub_div,neg_div,div_self hpos.ne'] at hh
  · filter_upwards [eventually_ge_atTop (1:ℝ)] with x hx
    have H := (radial_log_gap_bounds x (by linarith)).2
    have hpos : 0<x := by linarith
    have hh := div_le_div_of_nonneg_right H hpos.le
    rwa [neg_div,div_self hpos.ne'] at hh

#print axioms radial_log_gap_slope
end KiwiLean.P3a
