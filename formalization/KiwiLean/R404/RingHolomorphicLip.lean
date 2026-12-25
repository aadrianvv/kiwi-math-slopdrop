import Mathlib.Analysis.Complex.Schwarz
import Mathlib.Tactic
/-! # A common oscillation bound past the local Schwarz disk -/
namespace KiwiLean.R404.RingTransfer
open Set Metric

/-- Schwarz on the interior ball, and the range diameter outside.
The second point need not be joined to the first by a segment in the domain. -/
theorem room_lipschitz {U : Set ℂ} {f : ℂ → ℂ} {x y : ℂ} {r B : ℝ}
    (rp : 0 < r) (diff : DifferentiableOn ℂ f U) (bounded : ∀ z ∈ U, ‖f z‖ ≤ B)
    (room : ball x r ⊆ U) (hy : y ∈ U) :
    dist (f y) (f x) * r ≤ (2*B) * dist y x := by
  have hx := room (mem_ball_self rp)
  have bd z (hz : z ∈ U) : dist (f z) (f x) ≤ 2*B := by
    rw [dist_eq_norm]
    exact (norm_sub_le ..).trans (by have a := bounded z hz; have b := bounded x hx; linarith)
  by_cases near : y ∈ ball x r
  · have cmp := Complex.dist_le_div_mul_dist_of_mapsTo_ball (diff.mono room)
        (fun z hz => mem_closedBall.mpr (bd z (room hz))) near
    rw [div_mul_eq_mul_div, le_div_iff₀ rp] at cmp
    exact cmp
  · have far := le_of_not_gt (fun h => near (mem_ball.mpr h))
    have cap := bd y hy
    exact (mul_le_mul_of_nonneg_right cap rp.le).trans
      (mul_le_mul_of_nonneg_left far ((dist_nonneg (x := f y) (y := f x)).trans cap))

#print axioms room_lipschitz
end KiwiLean.R404.RingTransfer
