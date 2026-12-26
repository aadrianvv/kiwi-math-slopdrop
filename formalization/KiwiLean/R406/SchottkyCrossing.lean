import KiwiLean.R406.SchottkyBridge

/-! Uniform control across a diameter on which one of the two omitted values is allowed. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R406
open Set Filter Metric Complex
open scoped Topology

namespace Schottky


theorem cut_lift {f : ℂ → ℂ}
    (d : DifferentiableOn ℂ f (ball 0 4))
    (nz : ∀ z ∈ ball (0:ℂ) 4, f z ≠ 0)
    (no : ∀ z ∈ ball (0:ℂ) 4, z.im ≠ 0 → f z ≠ 1) :
    ∃ g : ℂ → ℂ, Cut g ∧ ∀ z ∈ ball (0:ℂ) 4, height (f z) = -(g z).im := by
  obtain ⟨L,dl,e⟩ := disk_exp (by norm_num) d nz
  let c : ℂ := 2*Real.pi*I
  have cn : c ≠ 0 := by
    unfold c
    exact mul_ne_zero (mul_ne_zero (by norm_num) (ofReal_ne_zero.mpr Real.pi_pos.ne')) I_ne_zero
  let g := fun z => L z / c
  have a (z : ℂ) : L z = g z * c := (div_mul_cancel₀ _ cn).symm
  refine ⟨g,⟨dl.div_const _,?_⟩,?_⟩
  · intro z hz h k he
    apply no z hz h
    rw [←e z hz,exp_eq_one_iff]
    exact ⟨k,by rw [a,he]⟩
  · intro z hz
    rw [height,←e z hz,norm_exp,Real.log_exp,a,div_eq_iff Real.two_pi_pos.ne']
    unfold c
    simp

def cost (f : ℂ → ℂ) (z : ℂ) := 1 + |height (f z)|

theorem crossing : ∃ K : ℝ, 0 < K ∧ ∀ f : ℂ → ℂ, DifferentiableOn ℂ f (ball 0 4) →
    (∀ z ∈ ball (0:ℂ) 4, f z ≠ 0) →
    (∀ z ∈ ball (0:ℂ) 4, z.im ≠ 0 → f z ≠ 1) →
    ∀ z, ‖z‖ ≤ 1/2 → cost f z ≤ K * (cost f (anchor (3/2)) + cost f (anchor (-3/2))) := by
  obtain ⟨n,b⟩ := pow_unbounded_of_one_lt fee (by norm_num : (1:ℝ) < 2)
  refine ⟨toll + rate n,add_pos (by unfold toll;positivity) (rate_pos n),fun f d nz no z hz => ?_⟩
  obtain ⟨g,G,e⟩ := cut_lift d nz no
  have E (w : ℂ) (hw : ‖w‖ < 4) : cost f w = size (g w) := by
    rw [cost,e _ (mem_ball_zero_iff.mpr hw),abs_neg,size]
  rw [E z (by linarith), E _ (by rw [anchor_norm];norm_num), E _ (by rw [anchor_norm];norm_num)]
  exact G.bridge b.le hz

#print axioms crossing
end Schottky
end KiwiLean.R406
