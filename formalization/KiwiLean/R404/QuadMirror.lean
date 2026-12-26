import Mathlib.Analysis.Calculus.Deriv.Star
import KiwiLean.R404.QuadSquareLimit

/-! Reflections that preserve a centered tile domain also
preserve its normalized conformal coordinate. This follows by
applying Schwarz rigidity to the twice reflected map. -/
namespace KiwiLean.R404.Triangular.QuadLimit
open KiwiLean.R398.Arm KiwiLean.R398.Arm.Transform.Stop
open Peel Peel.KS.Hex Peel.SC Cardy Boundary
open Set MeasureTheory Filter Metric Real
open scoped Topology Classical
noncomputable section

open scoped ComplexConjugate

def mirror (a z : ℂ) := a*conj z
variable {a : ℂ} {V : Set Site}

theorem mirror_norm (ha : ‖a‖ = 1) (z : ℂ) : ‖mirror a z‖ = ‖z‖ := by
  rw [mirror,norm_mul,ha,Complex.norm_conj,one_mul]

theorem mirror_twice (ha : ‖a‖ = 1) (z : ℂ) : mirror a (mirror a z) = z := by
  rw [mirror,mirror,map_mul,starRingEnd_self_apply,← mul_assoc,Complex.mul_conj,
    Complex.normSq_eq_norm_sq,ha,one_pow,Complex.ofReal_one,one_mul]

theorem reflect_project (D : DiskMap V) (ha : ‖a‖ = 1)
    (sub : MapsTo (mirror a) (tileRegion V) (tileRegion V))
    {z : ℂ} (hz : z ∈ tileRegion V) :
    D.project (mirror a z) = mirror a (D.project z) := by
  let f := fun w => D.project (a*w)
  let g := fun w => a * (conj ∘ f ∘ conj) w
  have reg : DifferentiableOn ℂ g (tileRegion V) := by
    intro w hw
    have d := D.back.1.differentiableAt (isOpen_interior.mem_nhds (sub hw))
    have dw : DifferentiableAt ℂ f (conj w) :=
      d.comp (conj w) (differentiableAt_id.const_mul _)
    exact (differentiableAt_conj_conj_iff.mpr dw).const_mul a |>.differentiableWithinAt
  have der : HasDerivAt g (radius V : ℂ)⁻¹ 0 := by
    have dp : HasDerivAt D.project (radius V : ℂ)⁻¹ (a*0) := by
      rw [mul_zero,← D.deriv_project]
      exact D.back_differentiable.hasDerivAt
    have e : HasDerivAt f ((radius V : ℂ)⁻¹*a) 0 :=
      dp.comp 0 (((hasDerivAt_id' (0:ℂ)).const_mul a).congr_deriv (mul_one _))
    have h := e.conj_conj.const_mul a
    rw [map_zero,map_mul,map_inv₀,Complex.conj_ofReal,mul_left_comm,Complex.mul_conj,
      Complex.normSq_eq_norm_sq,ha,one_pow,Complex.ofReal_one,mul_one] at h
    exact h
  have into : MapsTo (g ∘ D.map) (ball 0 1) (ball 0 1) := by
    intro t ht
    change mirror a (D.project (mirror a (D.map t))) ∈ ball (0:ℂ) 1
    rw [mem_ball_zero_iff,mirror_norm ha]
    exact mem_ball_zero_iff.mp (D.onto (sub (D.into ht)))
  have one : deriv (g ∘ D.map) 0 = ((1:ℝ):ℂ) := by
    have dg : HasDerivAt g (radius V : ℂ)⁻¹ (D.map 0) := by rw [D.zero];exact der
    rw [(dg.comp 0 D.differentiable.hasDerivAt).deriv,← D.deriv_project,D.reciprocal,
      Complex.ofReal_one]
  have zero : (g ∘ D.map) 0 = 0 := by simp [g,f,D.zero,D.back_zero]
  have cmp := self_estimate (reg.comp D.regular.1 D.into) into zero one zero_lt_one le_rfl (D.onto hz)
  rw [sub_self,mul_zero,Function.comp_apply,D.right (subset_closure hz)] at cmp
  have eq : mirror a (D.project (mirror a z)) = D.project z :=
    dist_eq_zero.mp (le_antisymm (nonpos_of_mul_nonpos_left cmp (D.depth_pos hz)) dist_nonneg)
  exact (mirror_twice ha _).symm.trans (congrArg (mirror a) eq)

#print axioms reflect_project

end
end KiwiLean.R404.Triangular.QuadLimit
