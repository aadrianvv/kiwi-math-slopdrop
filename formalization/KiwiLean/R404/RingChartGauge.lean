import KiwiLean.R404.RingGaugeSandwich

/-! # Both rims of an almost-linear chart for a homogeneous gauge

The constants are independent of the shape of the surrounding
lattice domain.  We give the quadratic error before choosing the
cutoffs, rather than an unspecified distortion factor. -/

noncomputable section
namespace KiwiLean.R404.RingTransfer
open Set Metric

structure PlanarGauge where
  value : ℂ → ℝ
  continuous : Continuous value
  nonneg : ∀ z, 0 ≤ value z
  zero : value 0 = 0
  hom : ∀ t : ℝ, 0 ≤ t → ∀ z : ℂ, value (t • z) = t*value z
  K : ℝ
  pos : 0 < K
  domination : ∀ z, ‖z‖ ≤ K*value z
  variation : ∀ z w, |value z-value w| ≤ K*dist z w

def diskGauge : PlanarGauge where
  value := (‖·‖)
  continuous := continuous_norm
  nonneg := norm_nonneg
  zero := norm_zero
  hom := fun t ht z => by simp [Real.norm_eq_abs,abs_of_nonneg ht]
  K := 1
  pos := zero_lt_one
  domination := fun _ => by simp
  variation := fun z w => by simpa only [one_mul,dist_eq_norm] using abs_norm_sub_norm_le z w

/-- Uniform two-sided inclusion in disk coordinates, valid also for
non-round gauges. The unknown chart enters only through its linear
approximation, one scalar radius, and its inverse along disk rays. -/
theorem chart_gauge (G : PlanarGauge) (f g : ℂ → ℂ) {R r H b : ℝ}
    (Rp : 0 < R) (rp : 0 < r) (hp : 0 ≤ H) (small : G.K*r < b)
    (gz : g 0 = 0) (gc : ContinuousOn g (closedBall 0 1))
    (inverse : LeftInvOn f g (closedBall 0 1))
    (linearize : ∀ z : ℂ, ‖z‖ < b → dist (f z) (z/(R:ℂ)) ≤ H*(‖z‖/R)^2) :
    let err := G.K*H*(G.K*r/R)^2
    ({w : ℂ | ‖w‖ ≤ 1 ∧ G.value w < r/R-err} ⊆ f '' {z : ℂ | G.value z < r}) ∧
    (f '' {z : ℂ | G.value z ≤ r} ⊆ {w : ℂ | G.value w ≤ r/R+err}) := by
  dsimp only
  rw [div_eq_inv_mul]
  apply shape_sandwich f g G.value G.value G.continuous G.zero gz gc inverse G.hom G.nonneg
    rp (inv_nonneg.mpr Rp.le)
  intro z hz
  have cz : ‖z‖ ≤ G.K*r := (G.domination z).trans (mul_le_mul_of_nonneg_left hz G.pos.le)
  have cq : 0 ≤ ‖z‖/R := div_nonneg (norm_nonneg z) Rp.le
  have czq := div_le_div_of_nonneg_right cz Rp.le
  have square := pow_le_pow_left₀ cq czq 2
  have linear := (G.variation (f z) (z/(R:ℂ))).trans
    (mul_le_mul_of_nonneg_left ((linearize z (cz.trans_lt small)).trans
      (mul_le_mul_of_nonneg_left square hp)) G.pos.le)
  have eq : z/(R:ℂ) = R⁻¹ • z := by
    rw [Complex.real_smul,Complex.ofReal_inv,div_eq_mul_inv,mul_comm]
  rw [eq,G.hom _ (inv_nonneg.mpr Rp.le)] at linear
  simpa only [mul_assoc] using linear

#print axioms chart_gauge
end KiwiLean.R404.RingTransfer
