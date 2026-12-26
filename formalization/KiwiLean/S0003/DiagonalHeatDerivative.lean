import KiwiLean.S0003.DiagonalHeatRateBound
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

namespace KiwiLean.S0003
open Set Filter
open scoped NNReal ENNReal Topology
noncomputable section
variable {ι : Type*} {E : ι→Type*}
    [∀ i, NormedAddCommGroup (E i)] [∀ i, NormedSpace ℝ (E i)]

/-- Strong differentiability of the diagonal heat action at every positive
time follows by dominated convergence over the actual Hilbert sum, without
a uniform bound on the rates. The extension to negative time is harmless. -/
theorem diagonalHeat_hasDerivAt (rate : ι→ℝ) (hr : ∀ i,0≤rate i) (x : lp E 2)
    {t : ℝ} (ht : 0<t) :
    HasDerivAt (fun s : ℝ=>diagonalHeat rate hr (Real.toNNReal s) x)
      (diagonalHeatVelocity rate hr t ht x) t := by
  let F : ℝ → lp E 2 := fun s=>diagonalHeat rate hr (Real.toNNReal s) x
  let V := diagonalHeatVelocity rate hr t ht x
  let D := fun (s : ℝ) (i : ι) => ‖(slope F t s-V) i‖^2
  have P : ∀ᶠ s in 𝓝[≠] t, t/2<s ∧ s≠t := by
    have H : ∀ᶠ s in 𝓝 t, t/2<s := Ioi_mem_nhds (half_lt_self ht)
    filter_upwards [H.filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin] with s h hs
    exact ⟨h,by simpa using hs⟩
  have coord (s : ℝ) (hs : 0≤s) (i : ι) : F s i=Real.exp (-(rate i)*s) • x i := by
    change Real.exp (-(rate i)*(Real.toNNReal s:ℝ)) • x i = _
    rw [Real.coe_toNNReal _ hs]
  have vel (i : ι) : V i=((-rate i)*Real.exp (-rate i*t)) • x i := rfl
  have hcoord (i : ι) : Tendsto (fun s=> (slope F t s) i) (𝓝[≠] t) (𝓝 (V i)) := by
    let f : ℝ→E i := fun s=>Real.exp (-rate i*s) • x i
    have hd : HasDerivAt f (V i) t := by
      rw [vel i]
      exact ((((hasDerivAt_id' t).const_mul (-rate i)).exp).smul_const (x i)).congr_deriv (by simp [mul_comm])
    apply hd.tendsto_slope.congr'
    filter_upwards [P] with s hs
    rw [slope_def_module,slope_def_module]
    change (s-t)⁻¹ • (f s-f t) = (s-t)⁻¹ • (F s i-F t i)
    rw [coord s (by linarith [hs.1]) i,coord t ht.le i]
  have hlim (i : ι) : Tendsto (fun s=>D s i) (𝓝[≠] t) (𝓝 (0:ℝ)) := by
    have HC : Tendsto (fun _ : ℝ => V i) (𝓝[≠] t) (𝓝 (V i)) := tendsto_const_nhds
    have H := ((hcoord i).sub HC).norm.pow 2
    simpa [D] using H
  let K := 1/(t/2)+1/t
  have kn : 0≤K := by dsimp [K]; positivity
  have hn : Summable (fun i=>‖x i‖^2) := by
    have H := (lp.memℓp x).summable (by norm_num : 0<(2:ℝ≥0∞).toReal)
    norm_num [Real.rpow_two] at H
    exact H
  have bound : Summable (fun i=>K^2*‖x i‖^2) := hn.mul_left _
  have hb : ∀ᶠ s in 𝓝[≠] t, ∀ i, ‖D s i‖≤K^2*‖x i‖^2 := by
    filter_upwards [P] with s hs i
    have hp : 0<s := by linarith [hs.1]
    have hn0 : 0 < |s-t| := abs_pos.mpr (sub_ne_zero.mpr hs.2)
    have hL := heat_factor_lipschitz (hr i) (half_pos ht) hs.1.le (by linarith : t/2≤t)
    have U : ‖(slope F t s) i‖≤(1/(t/2))*‖x i‖ := by
      rw [slope_def_module]
      change ‖(s-t)⁻¹ • (F s i-F t i)‖≤_
      rw [coord s hp.le i,coord t ht.le i,←sub_smul,norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,abs_inv]
      calc
        _ ≤ |s-t|⁻¹ * ((1/(t/2)) * |s-t| * ‖x i‖) := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hL (norm_nonneg _)) (by positivity)
        _ = _ := by field_simp [hn0.ne']
    have W : ‖V i‖≤(1/t)*‖x i‖ := by
      rw [vel,norm_smul,Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_right (heat_rate_bound (hr i) ht) (norm_nonneg _)
    have H : ‖(slope F t s-V) i‖≤K*‖x i‖ := by
      change ‖(slope F t s) i-V i‖≤_
      calc
        _ ≤ _ := norm_sub_le _ _
        _ ≤ _ := add_le_add U W
        _ = _ := by unfold K; ring
    change ‖‖(slope F t s-V) i‖^2‖≤_
    rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
    simpa [mul_pow] using pow_le_pow_left₀ (norm_nonneg _) H 2
  have L := tendsto_tsum_of_dominated_convergence bound hlim hb
  have Eq (s : ℝ) : ‖slope F t s-V‖^2=∑' i,D s i := by
    have H := lp.norm_rpow_eq_tsum (by norm_num : 0<(2:ℝ≥0∞).toReal) (slope F t s-V)
    norm_num [Real.rpow_two] at H
    exact H
  have Z : Tendsto (fun s=>‖slope F t s-V‖^2) (𝓝[≠] t) (𝓝 (0:ℝ)) := by
    simpa only [←Eq,tsum_zero] using L
  apply hasDerivAt_iff_tendsto_slope.mpr
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  have H := (Real.continuous_sqrt.continuousAt (x:=0)).tendsto.comp Z
  simpa only [Function.comp_def,Real.sqrt_sq (norm_nonneg _),Real.sqrt_zero] using H

#print axioms diagonalHeat_hasDerivAt
end
end KiwiLean.S0003
