import Mathlib.Topology.MetricSpace.Basic
import Mathlib.Tactic

/-! Pointwise geometric splitting for the convolution of two Newtonian
singular kernels. The near-center, middle, and far-annulus bounds
use the literal metric distance; no independence or Euclidean
coordinate hypothesis is required. -/
namespace KiwiLean.S0003
noncomputable section

def inversePower (k : ℕ) (r : ℝ) : ℝ := 1/r^k

theorem inversePower_antitone (k : ℕ) {x y : ℝ} (hx : 0 < x) (hxy : x ≤ y) :
    inversePower k y ≤ inversePower k x := by
  unfold inversePower
  exact one_div_le_one_div_of_le (pow_pos hx _) (pow_le_pow_left₀ hx.le hxy k)

variable {X : Type*} [MetricSpace X]

theorem near_other_kernel (k : ℕ) (x y z : X) (hxy : 0 < dist x y)
    (hz : dist z x ≤ dist x y/2) :
    inversePower k (dist z x)*inversePower k (dist z y) ≤
      inversePower k (dist z x)*((2:ℝ)/dist x y)^k := by
  have ht := dist_triangle x z y
  rw [dist_comm x z] at ht
  have hother : dist x y/2 ≤ dist z y := by linarith
  have hp := inversePower_antitone k (by positivity : 0 < dist x y/2) hother
  have he : inversePower k (dist x y/2) = ((2:ℝ)/dist x y)^k := by
    unfold inversePower
    rw [←one_div_pow]
    congr 1
    field_simp
  rw [he] at hp
  exact mul_le_mul_of_nonneg_left hp (by unfold inversePower; positivity)

theorem away_two_kernel (k : ℕ) (x y z : X) (hxy : 0 < dist x y)
    (hx : dist x y/2 ≤ dist z x) (hy : dist x y/2 ≤ dist z y) :
    inversePower k (dist z x)*inversePower k (dist z y) ≤
      ((2:ℝ)/dist x y)^(2*k) := by
  have he : inversePower k (dist x y/2) = ((2:ℝ)/dist x y)^k := by
    unfold inversePower
    rw [←one_div_pow]
    congr 1
    field_simp
  have hx' := inversePower_antitone k (by positivity : 0 < dist x y/2) hx
  have hy' := inversePower_antitone k (by positivity : 0 < dist x y/2) hy
  rw [he] at hx' hy'
  rw [show 2*k = k+k by omega,pow_add]
  exact mul_le_mul hx' hy' (by unfold inversePower; positivity) (by positivity)

theorem far_other_kernel (k : ℕ) (x y z : X) (hxy : 0 < dist x y)
    (hz : 2*dist x y ≤ dist z x) :
    inversePower k (dist z x)*inversePower k (dist z y) ≤
      (2:ℝ)^k*inversePower (2*k) (dist z x) := by
  have ht := dist_triangle z y x
  rw [dist_comm y x] at ht
  have hother : dist z x/2 ≤ dist z y := by linarith
  have hx : 0 < dist z x := by linarith
  have hp := inversePower_antitone k (by positivity : 0 < dist z x/2) hother
  have h := mul_le_mul_of_nonneg_left hp (by unfold inversePower; positivity : 0 ≤ inversePower k (dist z x))
  refine h.trans_eq ?_
  unfold inversePower
  rw [show 2*k=k+k by omega,pow_add,div_pow]
  field_simp [hx.ne']

#print axioms near_other_kernel
#print axioms away_two_kernel
#print axioms far_other_kernel
end
end KiwiLean.S0003
