import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Topology.Order.OrderClosed

/-! R404 §5: a quadratic consistency estimate on converging grids
passes to the limit and identifies the limit of the next differences
with the derivative. This does not assume differentiability of the
limit or convergence of derivatives as a hypothesis. -/

open Filter Asymptotics
open scoped Topology

namespace KiwiLean.R404

theorem hasDerivAt_of_mesh_remainders {F : ℝ → ℝ} {D x B r : ℝ} (hr : 0 < r)
    (mesh value : ℕ → ℝ → ℝ) (slope : ℕ → ℝ)
    (meshl : ∀ y ∈ Metric.ball x r,
      Tendsto (fun n => mesh n y) atTop (𝓝 y))
    (vall : ∀ y ∈ Metric.ball x r,
      Tendsto (fun n => value n y) atTop (𝓝 (F y)))
    (slopel : Tendsto slope atTop (𝓝 D))
    (rem : ∀ y ∈ Metric.ball x r, ∀ᶠ n in atTop,
      ‖value n y - value n x - (mesh n y - mesh n x) * slope n‖ ≤
        B * ‖mesh n y - mesh n x‖ ^ 2) :
    HasDerivAt F D x := by
  have hx : x ∈ Metric.ball x r := Metric.mem_ball_self hr
  have big : (fun y => F y - F x - (y - x) * D) =O[𝓝 x] fun y => ‖y - x‖ ^ 2 := by
    apply IsBigO.of_bound B
    filter_upwards [Metric.ball_mem_nhds x hr] with y hy
    have hm := (meshl y hy).sub (meshl x hx)
    have hv := (vall y hy).sub (vall x hx)
    have lr := (hv.sub (hm.mul slopel)).norm
    have rr : Tendsto (fun n => B * ‖mesh n y - mesh n x‖ ^ 2) atTop
        (𝓝 (B * ‖y - x‖ ^ 2)) := tendsto_const_nhds.mul (hm.norm.pow 2)
    simpa only [Real.norm_of_nonneg (sq_nonneg ‖y - x‖)] using
      le_of_tendsto_of_tendsto lr rr (rem y hy)
  exact HasDerivAt.of_isLittleO (by
    simpa only [smul_eq_mul] using big.trans_isLittleO (isLittleO_pow_sub_sub x (by decide : 1 < 2)))

#print axioms hasDerivAt_of_mesh_remainders

end KiwiLean.R404
