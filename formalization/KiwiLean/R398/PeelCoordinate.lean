import KiwiLean.R398.PeelIncrements

/-!
# Normalized disk coordinates

A boundary homeomorphism conformal in the interior is sufficient.
The extremal-derivative definition of the conformal radius agrees
with the actual derivative by Schwarz's lemma.
-/

namespace KiwiLean.R398.Arm.Transform.Stop.Peel

open KiwiLean.R404.Triangular Set Filter MeasureTheory Metric Real
open scoped Topology
noncomputable section

structure DiskMap (V : Set Site) where
  map : ℂ → ℂ
  project : ℂ → ℂ
  zero : map 0 = 0
  regular : DiffContOnCl ℂ map (ball 0 1)
  back : DiffContOnCl ℂ project (tileRegion V)
  into : MapsTo map (ball 0 1) (tileRegion V)
  onto : MapsTo project (tileRegion V) (ball 0 1)
  left : LeftInvOn project map (closedBall 0 1)
  right : LeftInvOn map project (closure (tileRegion V))
  normalized : ∃ a : ℝ, 0 < a ∧ deriv map 0 = a

namespace DiskMap

variable {V : Set Site} (D : DiskMap V)

include D in
theorem origin : (0:ℂ) ∈ tileRegion V := D.zero ▸ D.into (mem_ball_self zero_lt_one)

theorem back_zero : D.project 0 = 0 := by
  simpa only [D.zero] using D.left (mem_closedBall_self zero_le_one)

theorem map_closure : MapsTo D.map (closedBall 0 1) (closure (tileRegion V)) := by
  rw [← closure_ball _ one_ne_zero]
  exact D.into.closure_of_continuousOn D.regular.2

theorem project_closure : MapsTo D.project (closure (tileRegion V)) (closedBall 0 1) := by
  rw [← closure_ball _ one_ne_zero]
  exact D.onto.closure_of_continuousOn D.back.2

theorem back_differentiable : DifferentiableAt ℂ D.project 0 :=
  D.back.1.differentiableAt (isOpen_interior.mem_nhds D.origin)

theorem differentiable : DifferentiableAt ℂ D.map 0 :=
  D.regular.1.differentiableAt (ball_mem_nhds _ zero_lt_one)

theorem reciprocal : deriv D.project 0 * deriv D.map 0 = 1 := by
  have hd : DifferentiableAt ℂ D.project (D.map 0) := D.zero.symm ▸ D.back_differentiable
  have eq : D.project ∘ D.map =ᶠ[𝓝 (0:ℂ)] id := by
    filter_upwards [closedBall_mem_nhds (0:ℂ) zero_lt_one] with z hz
    exact D.left hz
  have val := eq.deriv_eq
  rwa [(hd.hasDerivAt.comp 0 D.differentiable.hasDerivAt).deriv,D.zero,deriv_id] at val

theorem extremal : ‖deriv D.map 0‖ = radius V := by
  let rates := {a | ∃ f : ℂ → ℂ, f 0 = 0 ∧ DifferentiableOn ℂ f (ball 0 1) ∧
    MapsTo f (ball 0 1) (tileRegion V) ∧ ‖deriv f 0‖ = a}
  have top : IsGreatest rates ‖deriv D.map 0‖ := by
    refine ⟨⟨D.map,D.zero,D.regular.1,D.into,rfl⟩,?_⟩
    rintro a ⟨f,fz,diff,into,rfl⟩
    have target : MapsTo (D.project ∘ f) (ball 0 1) (closedBall ((D.project ∘ f) 0) 1) := by
      rw [Function.comp_apply,fz,D.back_zero]
      exact fun _ hx => ball_subset_closedBall (D.onto (into hx))
    have cap := Complex.norm_deriv_le_div_of_mapsTo_ball (D.back.1.comp diff into) target zero_lt_one
    have hd : DifferentiableAt ℂ D.project (f 0) := fz.symm ▸ D.back_differentiable
    have fd := diff.differentiableAt (ball_mem_nhds _ zero_lt_one)
    rw [(hd.hasDerivAt.comp 0 fd.hasDerivAt).deriv,fz,norm_mul,div_one] at cap
    have le := mul_le_mul_of_nonneg_right cap (norm_nonneg (deriv D.map 0))
    rwa [mul_right_comm,← norm_mul,D.reciprocal,norm_one,one_mul,one_mul] at le
  exact top.csSup_eq.symm

theorem deriv_map : deriv D.map 0 = radius V := by
  obtain ⟨a,pos,eq⟩ := D.normalized
  rw [← D.extremal,eq,Complex.norm_real,Real.norm_eq_abs,abs_of_pos pos]

include D in
theorem pos : 0 < radius V := by
  obtain ⟨a,pos,eq⟩ := D.normalized
  rwa [← D.extremal,eq,Complex.norm_real,Real.norm_eq_abs,abs_of_pos pos]

theorem deriv_project : deriv D.project 0 = (radius V : ℂ)⁻¹ := by
  apply eq_inv_of_mul_eq_one_left
  rw [← D.deriv_map,D.reciprocal]

end DiskMap
end
end KiwiLean.R398.Arm.Transform.Stop.Peel
