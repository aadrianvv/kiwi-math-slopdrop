import KiwiLean.R398.PeelPlanPower

/-!
# Cotangent kernel on a moving boundary arc

Work in continuous lifts. While the mark stays within half its
starting distance to the tip, both the kernel and its change are
controlled by that original distance.
-/

namespace KiwiLean.R398.Arm.Transform.Stop.Peel

open KiwiLean.R404.Triangular Set Filter MeasureTheory Metric Real Radial
open scoped Topology
noncomputable section

def kernel (v : ℝ) := cot (v/2)

theorem kernel_left {v : ℝ} (h : v ∈ Icc (0:ℝ) π) : 0 ≤ kernel v := by
  obtain ⟨l,r⟩ := h
  rw [kernel,cot_eq_cos_div_sin]
  exact div_nonneg (cos_nonneg_of_mem_Icc ⟨by linarith [pi_pos],by linarith⟩)
    (sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith))

theorem angle_interior {v d : ℝ} (dp : 0 < d) (dist : d ≤ distEnd v) :
    v ∈ Ioo (0:ℝ) (2*π) := by
  obtain ⟨a,b⟩ := le_min_iff.mp dist
  exact ⟨dp.trans_le a,by linarith⟩

theorem kernel_bounds {v d : ℝ} (dp : 0 < d) (dist : d ≤ distEnd v) :
    |kernel v| * d ≤ π ∧ |slopeCot v| * d^2 ≤ π^2 := by
  obtain ⟨l,r⟩ := angle_interior dp dist
  obtain ⟨a,b⟩ := le_min_iff.mp dist
  rcases le_total v π with low|high
  · exact ⟨(mul_le_mul_of_nonneg_left a (abs_nonneg _)).trans (cot_left l low).1,
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ dp.le a 2) (abs_nonneg _)).trans
        (cot_left l low).2⟩
  · exact ⟨(mul_le_mul_of_nonneg_left b (abs_nonneg _)).trans (cot_right high r).1,
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ dp.le b 2) (abs_nonneg _)).trans
        (cot_right high r).2⟩

theorem half_dist {v w d : ℝ} (dist : d ≤ distEnd v) (near : |w-v| ≤ d/2) :
    d/2 ≤ distEnd w := by
  obtain ⟨a,b⟩ := le_min_iff.mp dist
  obtain ⟨l,r⟩ := abs_le.mp near
  exact le_min (by linarith) (by linarith)

theorem kernel_move {v w d : ℝ} (dp : 0 < d) (dist : d ≤ distEnd v)
    (near : |w-v| ≤ d/2) :
    |kernel w| ≤ 8/d ∧ |kernel w - kernel v| ≤ (64/d^2)*|w-v| := by
  have p := half_pos dp
  have seg (x : ℝ) (hx : x ∈ uIcc v w) : d/2 ≤ distEnd x :=
    half_dist dist ((abs_sub_left_of_mem_uIcc hx).trans near)
  have bound (x : ℝ) (hx : x ∈ uIcc v w) : ‖slopeCot x‖ ≤ 64/d^2 := by
    rw [Real.norm_eq_abs,le_div_iff₀ (by positivity)]
    linarith only [(kernel_bounds p (seg x hx)).2,pow_le_pow_left₀ pi_pos.le pi_le_four 2]
  constructor
  · rw [le_div_iff₀ dp]
    linarith only [(kernel_bounds p (half_dist dist near)).1,pi_le_four]
  · have m := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun x hx => (cot_deriv (angle_interior p (seg x hx))).hasDerivWithinAt)
      bound (convex_uIcc v w) left_mem_uIcc right_mem_uIcc
    simpa only [Real.norm_eq_abs,kernel] using m

end
end KiwiLean.R398.Arm.Transform.Stop.Peel
