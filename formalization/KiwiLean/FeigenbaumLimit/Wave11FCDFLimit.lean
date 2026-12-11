import KiwiLean.FeigenbaumLimit.Wave11FCDFStep
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.MetricSpace.Cauchy

namespace KiwiLean.Wave11F
open Matrix KiwiLean.Feigenbaum Filter
open scoped Topology
noncomputable section

def cdfRate (n : ℕ) : ℝ := (5:ℝ) * ((1:ℝ)/2) ^ n

theorem cdfRate_zero : Tendsto cdfRate atTop (𝓝 0) := by
  unfold cdfRate
  simpa only [mul_zero] using
    (tendsto_const_nhds (x:=(5:ℝ))).mul
      (tendsto_pow_atTop_nhds_zero_of_lt_one (show (0:ℝ)≤1/2 by norm_num) (by norm_num))

theorem cdf_step_rate (n : ℕ) (t : ℝ) :
    |cdf (n+1) t-cdf n t|≤cdfRate n-cdfRate (n+1) := by
  have H := cdf_step n t
  refine H.trans ?_
  have hP : 0<(2:ℝ)^(n+1) := by positivity
  have hE : cdfRate n-cdfRate (n+1)=5/(2:ℝ)^(n+1) := by
    unfold cdfRate
    simp only [div_pow,one_pow,pow_succ (2:ℝ) n]
    field_simp
    norm_num
  rw [hE]
  exact div_le_div_of_nonneg_left (by norm_num) hP (by linarith)

theorem cdf_cauchy_bound (t : ℝ) {n m : ℕ} (h : n≤m) :
    |cdf m t-cdf n t|≤cdfRate n-cdfRate m := by
  induction m,h using Nat.le_induction with
  | base => simp
  | succ m hm ih =>
    have he : cdf (m+1) t-cdf n t=(cdf (m+1) t-cdf m t)+(cdf m t-cdf n t) := by ring
    rw [he]
    exact (abs_add_le ..).trans (by linarith [cdf_step_rate m t])

theorem cdf_cauchy (t : ℝ) : CauchySeq (fun n => cdf n t) := by
  rw [Metric.cauchySeq_iff]
  intro ε hε
  obtain ⟨N,hN⟩ := eventually_atTop.mp (cdfRate_zero.eventually_lt_const hε)
  refine ⟨N,?_⟩
  intro m hm n hn
  rw [Real.dist_eq]
  rcases le_total m n with h|h
  · rw [abs_sub_comm]
    have H := cdf_cauchy_bound t h
    have HN := hN m hm
    have hn' : 0≤cdfRate n := by unfold cdfRate; positivity
    linarith
  · have H := cdf_cauchy_bound t h
    have HN := hN n hn
    have hm' : 0≤cdfRate m := by unfold cdfRate; positivity
    linarith

def limitCDF (t : ℝ) : ℝ := (cauchySeq_tendsto_of_complete (cdf_cauchy t)).choose

theorem cdf_tendsto (t : ℝ) : Tendsto (fun n => cdf n t) atTop (𝓝 (limitCDF t)) :=
  (cauchySeq_tendsto_of_complete (cdf_cauchy t)).choose_spec

theorem cdf_limit_uniform_bound (n : ℕ) (t : ℝ) :
    |limitCDF t-cdf n t|≤cdfRate n := by
  have H : Tendsto (fun m => |cdf m t-cdf n t|) atTop (𝓝 |limitCDF t-cdf n t|) :=
    ((cdf_tendsto t).sub tendsto_const_nhds).abs
  apply le_of_tendsto H
  filter_upwards [eventually_ge_atTop n] with m hm
  have H := cdf_cauchy_bound t hm
  have Hpos : 0≤cdfRate m := by unfold cdfRate; positivity
  linarith

#print axioms cdf_limit_uniform_bound
end
end KiwiLean.Wave11F
