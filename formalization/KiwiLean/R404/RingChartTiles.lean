import KiwiLean.R404.RingGaugeTiles

/-! # The chart collar for the actual union of painted lattice tiles -/

noncomputable section
namespace KiwiLean.R404.RingTransfer
open Set Metric KiwiLean.R398.Arm

def gaugeError (G : PlanarGauge) (H R s : ℝ) : ℝ := G.K*H*(G.K*s/R)^2

/-- The order-one collar here is in physical *lattice* units: it is
not an additional fixed macroscopic thickening. -/
theorem chart_tiles (G : PlanarGauge) (f g : ℂ → ℂ) {R r H b : ℝ}
    (Rp : 0 < R) (size : G.K < r) (hp : 0 ≤ H) (small : G.K*(r+G.K) < b)
    (gz : g 0 = 0) (gc : ContinuousOn g (closedBall 0 1))
    (inverse : LeftInvOn f g (closedBall 0 1))
    (linearize : ∀ z : ℂ, ‖z‖ < b → dist (f z) (z/(R:ℂ)) ≤ H*(‖z‖/R)^2) :
    ({w : ℂ | ‖w‖ ≤ 1 ∧ G.value w < (r-G.K)/R - gaugeError G H R (r-G.K)} ⊆
      f '' tileRegion (captured G r)) ∧
    (f '' tileRegion (captured G r) ⊆
      {w : ℂ | G.value w ≤ (r+G.K)/R + gaugeError G H R (r+G.K)}) := by
  have sm : G.K*(r-G.K) < b := (mul_le_mul_of_nonneg_left
    (by linarith only [G.pos] : r-G.K ≤ r+G.K) G.pos.le).trans_lt small
  have low := (chart_gauge G f g Rp (sub_pos.mpr size) hp sm gz gc inverse linearize).1
  have up := (chart_gauge G f g Rp (by linarith only [size,G.pos] : 0 < r+G.K)
    hp small gz gc inverse linearize).2
  obtain ⟨inc,exc⟩ := tile_collar G r
  exact ⟨low.trans (image_mono inc),(image_mono exc).trans up⟩

#print axioms chart_tiles
end KiwiLean.R404.RingTransfer
