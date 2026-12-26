import KiwiLean.R406.FactorZeros
import KiwiLean.R406.FactorBound

/-! An elementary disk estimate for quotients. Reflect any zero in the inner half of a disk across its boundary. Each step doubles the modulus at the center without changing the boundary modulus, so the procedure terminates by the maximum principle. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R406
open Set Filter Metric Complex
open scoped Topology

open scoped ComplexConjugate

namespace Disk

theorem upper {g : ℂ → ℂ} {R M : ℝ} (d : Differentiable ℂ g) (rp : 0 < R)
    (b : ∀ z, ‖z‖ = R → ‖g z‖ ≤ M) {z : ℂ} (hz : ‖z‖ < R) : ‖g z‖ ≤ M := by
  refine norm_le_of_forall_mem_frontier_norm_le isBounded_ball d.diffContOnCl ?_
    (subset_closure (mem_ball_zero_iff.mpr hz))
  intro w hw
  rw [frontier_ball (0:ℂ) rp.ne',mem_sphere,dist_zero_right] at hw
  exact b w hw

theorem reflect_zero {g : ℂ → ℂ} {R : ℝ} (d : Differentiable ℂ g) (rp : 0 < R)
    {w : ℂ} (hw : ‖w‖ < R/2) (gw : g w = 0) :
    ∃ k : ℂ → ℂ, Differentiable ℂ k ∧ 2 * ‖g 0‖ ≤ ‖k 0‖ ∧
      ∀ z : ℂ, ‖z‖ = R → ‖k z‖ = ‖g z‖ := by
  have ds : Differentiable ℂ (dslope g w) :=
    differentiableOn_univ.mp ((differentiableOn_dslope
      (Filter.univ_mem : Set.univ ∈ 𝓝 w)).2 d.differentiableOn)
  let k := fun z : ℂ => ((R:ℂ)^2 - conj w * z) / R * dslope g w z
  have e (z : ℂ) : ‖g z‖ = ‖z-w‖ * ‖dslope g w z‖ := by
    rw [←norm_mul,←smul_eq_mul,sub_smul_dslope,gw,sub_zero]
  refine ⟨k,by unfold k;fun_prop,?_,?_⟩
  · rw [e,zero_sub,norm_neg]
    unfold k
    rw [mul_zero,sub_zero,norm_mul,norm_div,norm_pow,norm_real,Real.norm_eq_abs,abs_of_pos rp,
      sq,mul_div_cancel_right₀ _ rp.ne',←mul_assoc]
    exact mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
  · intro z hz
    subst R
    have a : (↑‖z‖:ℂ)^2 - conj w * z = conj (z-w) * z := by
      rw [←ofReal_pow,←normSq_eq_norm_sq,normSq_eq_conj_mul_self,map_sub,sub_mul]
    unfold k
    rw [e,a,norm_mul,norm_div,norm_mul,norm_conj,norm_real,Real.norm_eq_abs,
      abs_of_pos rp,mul_div_cancel_right₀ _ rp.ne']

end Disk
end KiwiLean.R406
