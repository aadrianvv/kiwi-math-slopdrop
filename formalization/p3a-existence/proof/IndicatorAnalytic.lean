import SeriesEvaluation
import Mathlib.Analysis.Analytic.OfScalars
import Mathlib.Analysis.Analytic.ChangeOrigin
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Normed.Module.Convex
namespace KiwiLean.P3a
open scoped BigOperators

noncomputable def indicatorScalar (A : Set ℕ) (n : ℕ) : ℂ :=
  ((PowerSeries.coeff n (characteristicSeries A) : ℤ) : ℂ)

theorem indicatorScalar_norm_le (A : Set ℕ) (n : ℕ) : ‖indicatorScalar A n‖≤1 := by
  classical
  unfold indicatorScalar characteristicSeries
  rw [PowerSeries.coeff_mk]
  split <;> norm_num

theorem characteristic_analytic_on_disk (A : Set ℕ) :
    AnalyticOnNhd ℂ (evalAbsSeries (characteristicSeries A)) (Metric.ball 0 1) := by
  let p := FormalMultilinearSeries.ofScalars ℂ (indicatorScalar A)
  have hr : (1:ENNReal)≤p.radius := by
    refine p.le_radius_of_bound (r:=1) 1 ?_
    intro n
    simpa [p,FormalMultilinearSeries.ofScalars_norm] using indicatorScalar_norm_le A n
  have E : p.sum=evalAbsSeries (characteristicSeries A) := by
    ext z
    unfold evalAbsSeries
    change FormalMultilinearSeries.ofScalarsSum (indicatorScalar A) z = _
    rw [FormalMultilinearSeries.ofScalars_sum_eq]
    exact tsum_congr fun n=>by simp [evalTerm,indicatorScalar,smul_eq_mul]
  have H := (p.hasFPowerSeriesOnBall (zero_lt_one.trans_le hr)).analyticOnNhd
  rw [E] at H
  apply H.mono
  intro z hz
  have e : z∈Metric.eball (0:ℂ) ((1:NNReal):ENNReal) := by
    rw [Metric.eball_coe,NNReal.coe_one]
    exact hz
  exact Metric.eball_subset_eball hr (by simpa only [ENNReal.coe_one] using e)

theorem characteristic_eval_zero_of_normalized (A : Set ℕ) (h : 0∈A) :
    evalAbsSeries (characteristicSeries A) 0=1 := by
  classical
  unfold evalAbsSeries
  rw [tsum_eq_single 0]
  · simp [evalTerm,characteristicSeries,h]
  · intro n hn
    simp [evalTerm,zero_pow hn]

theorem characteristic_locally_has_unique_order (A : Set ℕ) (h0 : 0∈A)
    (a : ℂ) (ha : a∈Metric.ball 0 1) :
    ∃! n : ℕ, ∃ g : ℂ→ℂ, AnalyticAt ℂ g a ∧ g a≠0 ∧
      ∀ᶠ z in nhds a,evalAbsSeries (characteristicSeries A) z=(z-a)^n • g z := by
  let f := evalAbsSeries (characteristicSeries A)
  have hf : AnalyticOnNhd ℂ f (Metric.ball 0 1) := characteristic_analytic_on_disk A
  have hn : ¬∀ᶠ z in nhds a, f z=0 := by
    intro he
    have H := hf.eqOn_zero_of_preconnected_of_eventuallyEq_zero
      ((convex_ball (0:ℂ) 1).isPreconnected) ha he
    have eq : f 0=0 := H (Metric.mem_ball_self zero_lt_one)
    exact one_ne_zero ((characteristic_eval_zero_of_normalized A h0).symm.trans eq)
  obtain ⟨n,h⟩ := ((hf a ha).exists_eventuallyEq_pow_smul_nonzero_iff).mpr hn
  exact ⟨n,h,fun m hm=>AnalyticAt.unique_eventuallyEq_pow_smul_nonzero hm h⟩

#print axioms characteristic_analytic_on_disk
#print axioms characteristic_eval_zero_of_normalized
#print axioms characteristic_locally_has_unique_order
end KiwiLean.P3a
