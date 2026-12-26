import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import KiwiLean.R406.RightLinear
import KiwiLean.R406.RightCircle
import KiwiLean.R406.RightEscape

/-! Uniform linear approximation on any prescribed compact disk after removing a long enough initial segment of the product. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R406
open Set Filter Metric Complex
open scoped Topology

namespace PositiveRoots
variable (G : PositiveRoots)


theorem approximate {g : ℂ → ℂ} (o : OrderAtMost g 1) (e : ∀ z, G.f z = g (z-1)) (T : ℝ) :
    ∃ (n : ℕ) (c : ℂ), 0 < n ∧ ∀ z : ℂ, ‖z‖ ≤ T →
      ∃ w : ℂ, (G.tail n).f z = G.f 0 * exp (z*c + w) ∧ ‖w‖ ≤ 1 := by
  obtain ⟨C,cp,h⟩ := G.circle_estimate o e
  have t := (tendsto_rpow_atTop (by norm_num : (0:ℝ)<2-3/2)).comp G.escapes
  obtain ⟨n,hn,hr,ht,H⟩ := ((eventually_gt_atTop (0:ℕ)).and
    ((G.escapes.eventually (eventually_ge_atTop 1)).and
    ((G.escapes.eventually (eventually_gt_atTop (2*T))).and
    (t.eventually (eventually_ge_atTop (16*C*T^2)))))).exists
  have p := G.roots_pos n
  change _ ≤ (G.roots n) ^ ((2:ℝ)-3/2) at H
  have b := mul_le_mul_of_nonneg_right H (Real.rpow_nonneg p.le ((3:ℝ)/2))
  rw [←Real.rpow_add p,sub_add_cancel,Real.rpow_two] at b
  obtain ⟨c,u⟩ := G.linear_tail n (by positivity) (h _ hr)
  refine ⟨n,c,hn,fun z hz => ?_⟩
  obtain ⟨w,ew,hw⟩ := u z (by linarith)
  refine ⟨w,ew,hw.trans ?_⟩
  rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity),one_mul]
  calc
    _ ≤ 16 * (C * G.roots n ^ ((3:ℝ)/2)) * T^2 := by gcongr
    _ = 16*C*T^2 * G.roots n ^ ((3:ℝ)/2) := by ring
    _ ≤ _ := b

end PositiveRoots
end KiwiLean.R406
