import KiwiLean.R406.FactorZeros
import KiwiLean.R406.FactorLog
import Mathlib.Analysis.Complex.BorelCaratheodory
import Mathlib.Tactic.Linarith

/-! The tail after n zeros has a logarithm on the disk ending at the next zero. Its size there is controlled by the original function on the doubled disk. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R406
open Set Filter Metric Complex
open scoped Topology

namespace PositiveRoots
variable (G : PositiveRoots)

theorem tail_circle (n : ℕ) {z : ℂ} (hz : ‖z‖ = 2 * G.roots n) :
    ‖(G.tail n).f z‖ ≤ ‖G.f z‖ := by
  rw [G.tail_product n z,norm_mul]
  refine le_mul_of_one_le_left (norm_nonneg _) ?_
  rw [norm_prod]
  apply Finset.one_le_prod₀
  intro i hi
  have hp := G.roots_pos i
  have h := G.roots_mono (Finset.mem_range.mp hi).le
  have bd := norm_sub_norm_le (z / (G.roots i:ℂ)) 1
  rw [norm_sub_rev,norm_one,norm_div,hz,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hp] at bd
  have : 2 ≤ 2 * G.roots n / G.roots i := (le_div_iff₀ hp).mpr (by linarith)
  linarith

theorem tail_bound (n : ℕ) {M : ℝ} (hm : ∀ z, ‖z‖ = 2 * G.roots n → ‖G.f z‖ ≤ M)
    {z : ℂ} (hz : z ∈ ball (0:ℂ) (G.roots n)) : ‖(G.tail n).f z‖ ≤ M := by
  have h := G.roots_pos n
  refine norm_le_of_forall_mem_frontier_norm_le
    (isBounded_ball (x := (0:ℂ)) (r := 2 * G.roots n)) (G.tail n).entire.diffContOnCl ?_
    (subset_closure (ball_subset_ball (by linarith) hz))
  intro w hw
  rw [frontier_ball (0:ℂ) (by linarith : 2 * G.roots n ≠ 0),mem_sphere,dist_zero_right] at hw
  exact (G.tail_circle n hw).trans (hm w hw)

theorem tail_log (n : ℕ) {M : ℝ} (pos : 0 < M)
    (hm : ∀ z, ‖z‖ = 2 * G.roots n → ‖G.f z‖ ≤ ‖G.f 0‖ * Real.exp M) :
    ∃ L : ℂ → ℂ, ∀ z : ℂ, ‖z‖ < G.roots n →
      (G.tail n).f z = G.f 0 * exp (L z) ∧ ‖L z‖ ≤ 2 * M * ‖z‖ / (G.roots n - ‖z‖) := by
  obtain ⟨L,h0,dL,e⟩ := disk_log (G.roots_pos n) (G.tail n).entire.differentiableOn
    (fun z hz h => (mem_ball_zero_iff.mp hz).not_ge ((G.tail n).lower z h))
  rw [G.tail_origin] at e
  refine ⟨L,fun z hz => ⟨e z (mem_ball_zero_iff.mpr hz),borelCaratheodory_zero pos dL ?_
    (G.roots_pos n) (mem_ball_zero_iff.mpr hz) h0⟩⟩
  intro w hw
  have b := G.tail_bound n hm hw
  rw [e w hw,norm_mul,Complex.norm_exp] at b
  exact Real.exp_le_exp.mp (le_of_mul_le_mul_left b (norm_pos_iff.mpr G.origin))

end PositiveRoots
end KiwiLean.R406
