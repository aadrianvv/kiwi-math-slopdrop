import KiwiLean.R404.Dec24GPSNoFixedJump
import Mathlib.Analysis.Normed.Group.Tannery
/-! The full-plane metric (9.7) is the summably weighted sum of the
diameter-one box metrics. Proposition 9.6 can therefore be used in each
ordinary bounded box, with no bound uniform in box size. -/
noncomputable section
namespace KiwiLean.R404.Triangular.DiskThreshold
open Set Filter MeasureTheory
open scoped ENNReal Topology
theorem no_fixed_jump_from_boxes_96 {T Z:Type*} [MeasurableSpace T] [PseudoMetricSpace Z]
    {Y:ℕ→Type*} [∀ n,PseudoMetricSpace (Y n)] {μ:ProbabilityMeasure T} {ev:T→ℝ→Z}
    (obs:∀ n,Z→Y n) (w:ℕ→ℝ) (w0:∀n,0≤w n) (ws:Summable w)
    (diam:∀ n z z',dist (obs n z) (obs n z')≤1)
    (plane:∀ z z',dist z z' ≤ ∑' n,w n*dist (obs n z) (obs n z'))
    (boxes:∀ n,PublishedOscillation96 μ (fun x s=>obs n (ev x s))) (t:ℝ):
    ∀ᵐ x ∂(μ:Measure T),ContinuousAt (ev x) t := by
  have all:∀ᵐ x ∂(μ:Measure T),∀n,ContinuousAt (fun s=>obs n (ev x s)) t:=
    ae_all_iff.mpr fun n=>no_fixed_jump_from_gps_96 (boxes n) t
  filter_upwards [all] with x hx
  let f (s:ℝ) (n:ℕ):ℝ:=w n * dist (obs n (ev x s)) (obs n (ev x t))
  have small (n:ℕ):Tendsto (f · n) (𝓝 t) (𝓝 0):=by
    simpa only [f,mul_zero] using
      (tendsto_iff_dist_tendsto_zero.mp (hx n).tendsto).const_mul (w n)
  have dom:∀ᶠ s in 𝓝 t,∀n,‖f s n‖≤w n:=Eventually.of_forall fun s n=>by
    rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (w0 _) dist_nonneg : 0≤f s n)]
    exact mul_le_of_le_one_right (w0 _) (diam n _ _)
  have sum0:Tendsto (fun s=>∑' n,f s n) (𝓝 t) (𝓝 0):=by
    simpa only [tsum_zero] using
      (tendsto_tsum_of_dominated_convergence (g:=fun _:ℕ=>(0:ℝ)) ws small dom)
  exact tendsto_iff_dist_tendsto_zero.mpr <|
    squeeze_zero (fun _=>dist_nonneg) (fun s=>plane (ev x s) (ev x t)) sum0

#print axioms no_fixed_jump_from_boxes_96
end KiwiLean.R404.Triangular.DiskThreshold
