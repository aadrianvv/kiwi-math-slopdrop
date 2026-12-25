import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic
/-! # Choosing a single tip cutoff before every rough board and orientation -/
noncomputable section
namespace KiwiLean.R404.RingTransfer
open Filter Real
open scoped Topology

theorem boundary_arm_scales {p b ep A β C γ L : ℝ} (p0 : 0≤p) (p1 : p<1)
    (bp : 0<b) (eps : 0<ep) (bet : 0<β) (gam : 0<γ) :
    ∃ (n : ℕ) (H M : ℝ), 0<H ∧ 32^n * H ≤ b ∧ p^n<ep ∧ L≤M ∧
      ∀ m≥M, A*m^(-β) ≤ H ∧ 2*(C*m^(-γ)) ≤ H/2 := by
  obtain ⟨n,hn⟩ := ((tendsto_pow_atTop_nhds_zero_of_lt_one p0 p1).eventually
    (gt_mem_nhds eps)).exists
  let H := b / 32^n
  have hp : 0<H := div_pos bp (pow_pos (by norm_num) _)
  have f : Tendsto (fun m : ℝ => A*m^(-β)) atTop (𝓝 0) := by
    simpa only [mul_zero] using (tendsto_rpow_neg_atTop bet).const_mul A
  have g : Tendsto (fun m : ℝ => 2*(C*m^(-γ))) atTop (𝓝 0) := by
    simpa only [mul_zero] using ((tendsto_rpow_neg_atTop gam).const_mul C).const_mul (2:ℝ)
  obtain ⟨M,price⟩ := eventually_atTop.mp ((f.eventually (gt_mem_nhds hp)).and
    (g.eventually (gt_mem_nhds (half_pos hp))))
  refine ⟨n,H,max L M,hp,?_,hn,le_max_left ..,?_⟩
  · exact (mul_div_cancel₀ b (pow_ne_zero n (by norm_num : (32:ℝ) ≠ 0))).le
  intro m hm
  obtain ⟨x,y⟩ := price m (max_le_iff.mp hm).2
  exact ⟨le_of_lt x,le_of_lt y⟩
#print axioms boundary_arm_scales
end KiwiLean.R404.RingTransfer
