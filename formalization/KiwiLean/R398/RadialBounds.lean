import KiwiLean.R398.RadialThird

/-!
# Uniform weighted derivative estimates for (12)

The weights are powers of the distance to the closer endpoint.
This avoids introducing a cutoff until the increments are estimated.
-/

namespace KiwiLean.R398.Arm.Transform.Radial

open KiwiLean.R404.Triangular Complex Set Filter Metric
open scoped Real Topology
noncomputable section

def size (s : ℂ) : ℝ := 1 + ‖s‖
def leftC : ℝ := 3*π^2 + π
def rightA : ℝ := 2*π^2
def rightB : ℝ := π^2 + π*rightA
def rightC : ℝ := 2*π^2*rightA + π*rightB

theorem size_one (s : ℂ) : 1 ≤ size s := le_add_of_nonneg_right (norm_nonneg _)
theorem size_pos (s : ℂ) : 0 < size s := zero_lt_one.trans_le (size_one s)
theorem norm_le_size (s : ℂ) : ‖s‖ ≤ size s := le_add_of_nonneg_left zero_le_one
theorem norm_sq_le_size (s : ℂ) : ‖s‖^2 ≤ size s ^ 2 := pow_le_pow_left₀
  (norm_nonneg s) (norm_le_size s) 2
theorem norm_le_size_sq (s : ℂ) : ‖s‖ ≤ size s ^ 2 :=
  (norm_le_size s).trans (by nlinarith [size_one s])

theorem second_small {s : ℂ} (lo : 0 ≤ s.re) {x : ℝ} (a : 0 < x) (b : x ≤ π) :
    ‖second s x‖ ≤ (1+π)*‖s‖ := by
  have p := second_norm lo ⟨a,by linarith⟩
  have q := mul_le_mul_of_nonneg_left (first_small lo ⟨a.le,b⟩) (abs_nonneg (Real.cot (x/2)))
  have r := mul_le_mul_of_nonneg_right (cot_left a b).1 (norm_nonneg s)
  linarith only [p,q,r]

theorem third_small {s : ℂ} (lo : 0 ≤ s.re) {x : ℝ} (a : 0 < x) (b : x ≤ π) :
    ‖third s x‖ * x ≤ leftC * size s ^ 2 := by
  have u := first_small lo ⟨a.le,b⟩
  have v := second_small lo a b
  have p := mul_le_mul_of_nonneg_right (third_norm s x) a.le
  have h₁ := mul_le_mul_of_nonneg_left u (mul_nonneg (norm_nonneg s) a.le)
  have h₂ := mul_le_mul_of_nonneg_left u (mul_nonneg (abs_nonneg (slopeCot x)) a.le)
  have h₃ := mul_le_mul_of_nonneg_left v (mul_nonneg (abs_nonneg (Real.cot (x/2))) a.le)
  have t₁ := mul_le_mul (pow_le_pow_left₀ a.le b 2) (norm_sq_le_size s) (sq_nonneg _) (sq_nonneg _)
  have t₂ := mul_le_mul (cot_left a b).2 (norm_le_size_sq s) (norm_nonneg _) (sq_nonneg _)
  have t₃ := mul_le_mul (cot_left a b).1 (norm_le_size_sq s) (norm_nonneg _) Real.pi_pos.le
  unfold leftC
  linarith only [p,h₁,h₂,h₃,t₁,t₂,mul_le_mul_of_nonneg_left t₃ (by positivity : 0 ≤ 1+π)]

theorem first_right {s : ℂ} (lo : 0 ≤ s.re) {x : ℝ} (a : π ≤ x) (b : x < 2*π) :
    ‖first s x‖ * (2*π-x) ≤ rightA * ‖s‖ := by
  have h : x ∈ Ioo (0:ℝ) (2*π) := ⟨Real.pi_pos.trans_le a,b⟩
  have d := sub_pos.mpr b
  have lower : (2*π-x)/π ≤ density x := by
    refine le_trans ?_ (density_right ⟨a,b⟩)
    exact Real.self_le_rpow_of_le_one (div_nonneg d.le Real.pi_pos.le)
      ((div_le_one Real.pi_pos).mpr (by linarith)) (by norm_num)
  have p := flux_bound lo h (C := 1) (fun _ ht => density_le_one ⟨ht.1,ht.2.trans b.le⟩)
  have q := (mul_le_mul_of_nonneg_right lower (norm_nonneg (first s x))).trans p
  rw [div_mul_eq_mul_div,div_le_iff₀ Real.pi_pos] at q
  unfold rightA
  linarith only [q,mul_le_mul_of_nonneg_right b.le (mul_nonneg (norm_nonneg s) Real.pi_pos.le)]

theorem second_right {s : ℂ} (lo : 0 ≤ s.re) {x : ℝ} (a : π ≤ x) (b : x < 2*π) :
    ‖second s x‖ * (2*π-x)^2 ≤ rightB * ‖s‖ := by
  have d := sub_pos.mpr b
  have p := mul_le_mul_of_nonneg_right (second_norm lo ⟨Real.pi_pos.trans_le a,b⟩)
    (sq_nonneg (2*π-x))
  have q := mul_le_mul (cot_right a b).1 (first_right lo a b)
    (mul_nonneg (norm_nonneg _) d.le) Real.pi_pos.le
  have r := mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ d.le (by linarith : 2*π-x ≤ π) 2) (norm_nonneg s)
  unfold rightB
  linarith only [p,q,r]

theorem third_right {s : ℂ} (lo : 0 ≤ s.re) {x : ℝ} (a : π ≤ x) (b : x < 2*π) :
    ‖third s x‖ * (2*π-x)^3 ≤ rightC * size s^2 := by
  have d := sub_pos.mpr b
  have p := mul_le_mul_of_nonneg_right (third_norm s x) (pow_nonneg d.le 3)
  have q := first_right lo a b
  have r := second_right lo a b
  have d2 := pow_le_pow_left₀ d.le (by linarith : 2*π-x ≤ π) 2
  have h₁ := mul_le_mul d2 q (mul_nonneg (norm_nonneg _) d.le) (sq_nonneg _)
  have h₂ := mul_le_mul (cot_right a b).2 q (mul_nonneg (norm_nonneg _) d.le) (sq_nonneg _)
  have h₃ := mul_le_mul (cot_right a b).1 r (mul_nonneg (norm_nonneg _) (sq_nonneg _)) Real.pi_pos.le
  have u := mul_le_mul_of_nonneg_left (norm_sq_le_size s)
    (by unfold rightA;positivity : 0 ≤ π^2*rightA)
  have v := mul_le_mul_of_nonneg_left (norm_le_size_sq s)
    (by unfold rightB rightA;positivity : 0 ≤ π^2*rightA + π*rightB)
  unfold rightC
  linarith only [p,mul_le_mul_of_nonneg_right h₁ (norm_nonneg s),h₂,h₃,u,v]

end
end KiwiLean.R398.Arm.Transform.Radial
