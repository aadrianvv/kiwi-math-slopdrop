import KiwiLean.R404.HistogramTests
import KiwiLean.R404.TentKernel

/-! The reference weights in the exact marked atom identification are
ordinary lattice Lebesgue weights.  A compact tent's normalization
is independent of the microscopic sequence and strictly positive. -/
noncomputable section
namespace KiwiLean.R404.Shape
open Set Filter MeasureTheory Finset Metric
open scoped Topology BigOperators Real

theorem leb_grid_tent {v r U : ℝ} (rp:0<r) (low:0≤v-r) (high:v+r≤U) :
    Tendsto (fun M:ℝ => ∑k∈Finset.range (⌊U*M⌋₊+1), M⁻¹*tent v r ((k:ℝ)/M)) atTop (𝓝 (r^2)) := by
  have up : 0≤U:=by linarith
  have est : ∀ᶠ M:ℝ in atTop,
      |(∑ k∈Finset.range (⌊U*M⌋₊+1), M⁻¹*tent v r ((k:ℝ)/M))-r^2|≤(U+1)*M⁻¹ := by
    filter_upwards [eventually_ge_atTop (1:ℝ)] with M M1
    have mp:0<M:=zero_lt_one.trans_le M1
    let N:=⌊U*M⌋₊+1
    let x (k:ℕ):=(k:ℝ)/M
    have top:U≤x N:=by
      apply (le_div_iff₀ mp).mpr
      simpa only [N,Nat.cast_succ] using (Nat.lt_floor_add_one (U*M)).le
    have N0 : 0≤x N:=up.trans top
    have s : (∑k∈Finset.range N, ∫ t in x k..x (k+1),tent v r t)=r^2:=by
      rw [intervalIntegral.sum_integral_adjacent_intervals (fun k _=>(tent_lipschitz v r).continuous.intervalIntegrable (x k) (x (k+1)))]
      have zero : x 0=0:=by simp [x]
      rw [zero,intervalIntegral.integral_of_le N0,←integral_Icc_eq_integral_Ioc,←tent_integral v rp]
      apply setIntegral_eq_integral_of_forall_compl_eq_zero
      intro t ht
      apply tent_eq_zero_of_far
      rw [Real.dist_eq]
      by_contra! h
      exact ht ⟨by linarith only [low,neg_lt_of_abs_lt h],by linarith only [top,high,lt_of_abs_lt h]⟩
    have H:=histogram_window_test mp (Finset.range N) (fun _=>M⁻¹) (fun _ _=>inv_nonneg.mpr mp.le) (tent_lipschitz v r)
    simp only [mul_inv_cancel₀ mp.ne',one_mul,NNReal.coe_one,mul_one] at H
    have t : (∑k∈Finset.range N, ∫ z in (k:ℝ)/M..((k:ℝ)+1)/M, tent v r z)=r^2 := by
      simpa only [x,Nat.cast_succ] using s
    rw [t,abs_sub_comm] at H
    have L : (N:ℝ)≤(U+1)*M := by
      dsimp only [N]; rw [Nat.cast_succ]
      nlinarith only [Nat.floor_le (mul_nonneg up mp.le),M1]
    have w : (∑ _k∈Finset.range N,M⁻¹)≤U+1 := by
      rw [Finset.sum_const,Finset.card_range,nsmul_eq_mul,←div_eq_mul_inv]
      exact (div_le_iff₀ mp).mpr L
    exact H.trans (by rw [←div_eq_mul_inv];exact div_le_div_of_nonneg_right w mp.le)
  have Z:= (tendsto_inv_atTop_zero (𝕜:=ℝ)).const_mul (U+1)
  apply (tendsto_iff_norm_sub_tendsto_zero.mpr ?_)
  rw [mul_zero] at Z
  exact squeeze_zero' (Eventually.of_forall (fun _=>norm_nonneg _))
    (est.mono (fun _ h=>by simpa only [Real.norm_eq_abs] using h)) Z

#print axioms leb_grid_tent
end KiwiLean.R404.Shape
end
