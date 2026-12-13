import KiwiLean.P5e.RestartScale
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Function.Floor

namespace KiwiLean.P5e.Restart
open MeasureTheory ProbabilityTheory Filter Set KiwiLean.P5d
open scoped NNReal ENNReal Topology

noncomputable section
set_option maxHeartbeats 1000000

/-- A common finite law on continuous paths passes to pointwise
limits in path space by bounded continuous tests. -/
theorem map_limit {P T : Measure Path} [IsFiniteMeasure P] [IsFiniteMeasure T]
    {f : Path → Path} {g : ℕ → Path → Path}
    (hf : Measurable f) (hg : ∀ n, Measurable (g n))
    (hm : ∀ᶠ n in atTop, P.map (g n) = T)
    (ht : ∀ x, Tendsto (fun n => g n x) atTop (𝓝 (f x))) :
    P.map f = T := by
  refine ext_of_forall_integral_eq_of_IsFiniteMeasure fun H => ?_
  have hH := H.continuous.measurable
  have he : Tendsto (fun n => ∫ x, H (g n x) ∂P) atTop (𝓝 (∫ x, H (f x) ∂P)) := by
    refine tendsto_integral_of_dominated_convergence (fun _ => ‖H‖)
      (fun n => (hH.comp (hg n)).aestronglyMeasurable) (integrable_const _) ?_ ?_
    · exact fun n => ae_of_all _ fun x => H.norm_coe_le_norm _
    · exact ae_of_all _ fun x => H.continuous.continuousAt.tendsto.comp (ht x)
  rw [integral_map hf.aemeasurable hH.aestronglyMeasurable]
  refine tendsto_nhds_unique he (tendsto_const_nhds.congr' ?_)
  filter_upwards [hm] with n hn
  rw [← hn,integral_map (hg n).aemeasurable hH.aestronglyMeasurable]

def grid (N : ℕ) (s : ℝ≥0) : ℕ := ⌈(N:ℝ)*(s:ℝ)⌉₊
def roundUp (N : ℕ) (s : ℝ≥0) := (grid N s : ℝ≥0)/N

theorem grid_meas (N : ℕ) : Measurable (grid N) :=
  Nat.measurable_ceil.comp (show Measurable (fun s : ℝ≥0 => (N:ℝ)*(s:ℝ)) from by fun_prop)

theorem roundUp_meas (N : ℕ) : Measurable (roundUp N) :=
  (measurable_of_countable (fun k : ℕ => (k:ℝ≥0)/N)).comp (grid_meas N)

theorem grid_le {N : ℕ} (hN : 0 < N) (s : ℝ≥0) (k : ℕ) :
    grid N s ≤ k ↔ s ≤ (k:ℝ≥0)/N := by
  rw [grid,Nat.ceil_le,le_div_iff₀ (by positivity)]
  rw [← NNReal.coe_le_coe,NNReal.coe_mul,NNReal.coe_natCast,NNReal.coe_natCast,mul_comm]

theorem roundUp_lim (s : ℝ≥0) : Tendsto (fun N => roundUp N s) atTop (𝓝 s) := by
  apply NNReal.tendsto_coe.mp
  have h := (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)).const_add (s:ℝ)
  rw [add_zero] at h
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h ?_ ?_
  · filter_upwards [eventually_gt_atTop 0] with N hn
    exact NNReal.coe_le_coe.mpr ((grid_le hn s _).mp le_rfl)
  · filter_upwards [eventually_gt_atTop 0] with N hn
    change (↑(roundUp N s) : ℝ) ≤ s + 1/(N:ℝ)
    rw [roundUp,NNReal.coe_div,NNReal.coe_natCast,NNReal.coe_natCast,
      div_le_iff₀ (by positivity),add_mul,div_mul_cancel₀ _ (by positivity)]
    have he : (grid N s : ℝ) < (N:ℝ)*s + 1 := Nat.ceil_lt_add_one (by positivity)
    linarith

end
end KiwiLean.P5e.Restart
