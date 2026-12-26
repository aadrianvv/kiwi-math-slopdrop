import KiwiLean.R406.FactorSequence
import KiwiLean.R406.FactorSum

/-! Control the paired product by evaluating on the negative real ray. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R406
open Set Filter Metric Complex
open scoped Topology

open scoped ComplexConjugate

namespace Fold

namespace Paired
variable {u : ℂ} (G : Paired u)
theorem tail_bound (n : ℕ) {M : ℝ} (hm : ∀ z, ‖z‖ = 2 * G.E n → ‖G.f z‖ ≤ M)
    {z : ℂ} (hz : z ∈ ball (0:ℂ) (G.E n)) : ‖(G.tail n).f z‖ ≤ M := by
  have h := G.positive n
  refine norm_le_of_forall_mem_frontier_norm_le
    (isBounded_ball (x := (0:ℂ)) (r := 2 * G.E n)) (G.tail n).diff.diffContOnCl ?_
    (subset_closure (ball_subset_ball (by linarith) hz))
  intro w hw
  rw [frontier_ball (0:ℂ) (by linarith : 2 * G.E n ≠ 0),mem_sphere,dist_zero_right] at hw
  exact (G.tail_circle n hw).trans (hm w hw)

theorem tail_log (n : ℕ) {M : ℝ} (pos : 0 < M)
    (hm : ∀ z, ‖z‖ = 2 * G.E n → ‖G.f z‖ ≤ ‖G.f 0‖ * Real.exp M) :
    ∃ L : ℂ → ℂ, ∀ z : ℂ, ‖z‖ < G.E n →
      (G.tail n).f z = G.f 0 * exp (L z) ∧ ‖L z‖ ≤ 2 * M * ‖z‖ / (G.E n - ‖z‖) := by
  obtain ⟨L,h0,dL,e⟩ := disk_log (G.positive n) (G.tail n).diff.differentiableOn
    (fun z hz h => (mem_ball_zero_iff.mp hz).not_ge ((G.tail n).lower z h))
  rw [G.tail_origin] at e
  refine ⟨L,fun z hz => ⟨e z (mem_ball_zero_iff.mpr hz),borelCaratheodory_zero pos dL ?_
    (G.positive n) (mem_ball_zero_iff.mpr hz) h0⟩⟩
  intro w hw
  have b := G.tail_bound n hm hw
  rw [e w hw,norm_mul,Complex.norm_exp] at b
  exact Real.exp_le_exp.mp (le_of_mul_le_mul_left b (norm_pos_iff.mpr G.origin))

theorem tail_remainder (h : MinimalType G.f) {ε : ℝ} (he : 0 < ε) :
    ∃ M : ℝ, 0 < M ∧ ∀ n : ℕ, ∀ z : ℂ, 2 * ‖z‖ ≤ G.E n →
    ∃ w : ℂ, (G.tail n).f z = G.f 0 * exp w ∧
      ‖w‖ ≤ (4 * M / G.E n + 8 * ε) * ‖z‖ := by
  obtain ⟨M,mp,b⟩ := h ε he
  refine ⟨M,mp,fun n z hz => ?_⟩
  have p := G.positive n
  have a : ‖z‖ < G.E n := by linarith
  obtain ⟨L,hL⟩ := G.tail_log n (show 0 < M + ε * (2 * G.E n) by positivity)
    (fun z hz => hz ▸ b z)
  refine ⟨L z,(hL z a).1,(hL z a).2.trans ?_⟩
  calc
    _ ≤ 2 * (M + ε * (2 * G.E n)) * ‖z‖ / (G.E n / 2) :=
      div_le_div_of_nonneg_left (by positivity) (by positivity) (by linarith)
    _ = _ := by field_simp; ring


end Paired
end Fold
end KiwiLean.R406
