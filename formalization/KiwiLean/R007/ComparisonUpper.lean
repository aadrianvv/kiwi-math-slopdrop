import KiwiLean.R007.TwinCuts

/-! # Stretched-log upper bound for comparison of independent partitions -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007
open Filter Real SideCLT Switch
open scoped Topology ENNReal

theorem comparable_le_twice (n : ℕ) :
    (comparableProbability n).toReal ≤ 2 * (orderedProbability n).toReal := by
  have he : comparableProbability n ≤ 2 * orderedProbability n :=
    (le_add_of_nonneg_right bot_le).trans_eq (comparison_tie_correction n)
  have ht : orderedProbability n ≠ ∞ := MeasureTheory.measure_ne_top _ _
  simpa only [ENNReal.toReal_mul,ENNReal.toReal_ofNat] using
    ENNReal.toReal_mono (ENNReal.mul_ne_top (by simp) ht) he

theorem comparison_stretched_upper :
    ∃ c A : ℝ, 0 < c ∧ 0 < A ∧ ∀ᶠ n : ℕ in atTop,
      (orderedProbability n).toReal ≤ A * exp (-c*√(log n)) ∧
      (comparableProbability n).toReal ≤ 2 * (A * exp (-c*√(log n))) := by
  obtain ⟨C,hc,h⟩ := partition_price
  let a := -log (23/24)
  have hp : 0 < a := neg_pos.mpr (Real.log_neg (by norm_num) (by norm_num))
  have hs := Twin.cost_pos hc
  refine ⟨a/10,Twin.cost C*exp a,by positivity,by positivity,?_⟩
  filter_upwards [h,eventually_ge_atTop 1,
    tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (exp 100)),
    tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop ((continuumArea b)^2))]
    with n hn hn' h1 h2
  have hu : 100 ≤ log n := (Real.le_log_iff_exp_le (by positivity)).mpr h1
  let m := ⌊√(log n)/10⌋₊
  have hm : 0 < m := Nat.floor_pos.mpr (by
    have : 10 ≤ √(log n) := Real.le_sqrt_of_sq_le (by linarith)
    linarith)
  have hm' : (m:ℝ) ≤ √(log n)/10 := Nat.floor_le (by positivity)
  obtain ⟨hd,ht⟩ := scale_budget hn' (Real.le_sqrt_of_sq_le h2) hm hm'
  suffices hh : (orderedProbability n).toReal ≤
      Twin.cost C*exp a*exp (-(a/10)*√(log n)) from ⟨hh,(comparable_le_twice _).trans (mul_le_mul_of_nonneg_left hh (by norm_num))⟩
  apply (Twin.sparse_geometric hc hn m hd ht).trans
  rw [mul_assoc,← Real.exp_add]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have he : (23/24:ℝ)^m = exp ((m:ℝ)*(-a)) := by
    unfold a
    rw [neg_neg,Real.exp_nat_mul,Real.exp_log (by norm_num : (0:ℝ)<23/24)]
  rw [he,Real.exp_le_exp]
  have hv : √(log n)/10 < (m:ℝ)+1 := Nat.lt_floor_add_one _
  nlinarith only [mul_le_mul_of_nonneg_left hv.le hp.le]

theorem comparison_vanishes :
    Tendsto (fun n => (orderedProbability n).toReal) atTop (𝓝 0) ∧
    Tendsto (fun n => (comparableProbability n).toReal) atTop (𝓝 0) := by
  obtain ⟨c,A,hc,_,h⟩ := comparison_stretched_upper
  have t : Tendsto (fun n : ℕ => A * exp (-c*√(log n))) atTop (𝓝 0) := by
    have hu : Tendsto (fun n : ℕ => √(log n)) atTop atTop :=
      Real.tendsto_sqrt_atTop.comp (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
    simpa only [mul_zero,Function.comp_def] using
      (Real.tendsto_exp_atBot.comp (hu.const_mul_atTop_of_neg (neg_neg_of_pos hc))).const_mul A
  have t2 : Tendsto (fun n : ℕ => 2 * (A * exp (-c*√(log n)))) atTop (𝓝 0) := by
    simpa only [mul_zero] using t.const_mul 2
  exact ⟨squeeze_zero' (Eventually.of_forall (fun _ => ENNReal.toReal_nonneg)) (h.mono fun _ => And.left) t,
    squeeze_zero' (Eventually.of_forall (fun _ => ENNReal.toReal_nonneg)) (h.mono fun _ => And.right) t2⟩

#print axioms comparison_stretched_upper
#print axioms comparison_vanishes
end KiwiLean.R007
