import KiwiLean.R404.QuadCorner

/-! Uniform angular separation at the corner sites. The
only finite-size error is the discrepancy between an exposed
midpoint and its own center. -/
namespace KiwiLean.R404.Triangular.QuadLimit
open KiwiLean.R398.Arm KiwiLean.R398.Arm.Transform.Stop
open Peel Peel.KS.Hex Peel.SC Cardy Boundary
open Set MeasureTheory Filter Metric Real
open scoped Topology Classical
noncomputable section

namespace Square
theorem edge_witness (n : ℕ) (w t : Bool) :
    ∃ y, Exposed (sites n) (vertex n w t) y := by
  refine ⟨(outerX w n,(vertex n w t).2),vertex_mem _ _ _,?_,Or.inl ⟨?_,rfl⟩⟩
  · rw [member]
    cases w <;> simp only [outerX,Bool.false_eq_true,ite_true,ite_false,abs_le] <;> omega
  cases w <;> simp only [vertex,innerX,outerX,Bool.false_eq_true,ite_true,ite_false,
    abs_eq (by norm_num : (0:ℤ) ≤ 1)] <;> omega

theorem image_lower (n : ℕ) (w t : Bool) : 1-meshAt n ≤ ‖image n w t‖ := by
  obtain ⟨y,e⟩ := edge_witness n w t
  let D : Pointed (sites n) := ⟨charts n,1,norm_one⟩
  have one : ‖(charts n).project (middle (vertex n w t) y)‖ = 1 := by
    simpa only [Pointed.relative,D,inv_one,one_mul] using D.relative_norm e.mem
  have le : dist ((charts n).project (middle (vertex n w t) y)) (image n w t) ≤ meshAt n :=
    (charts n).power_mesh _ e.inside _ (middle_tile e.adj) _ (center_tile _)
  have lower := (norm_sub_norm_le _ _).trans (show ‖(charts n).project (middle (vertex n w t) y)
    -image n w t‖ ≤ meshAt n by rwa [← dist_eq_norm])
  linarith

theorem perpendicular (n : ℕ) (w t : Bool) :
    dist (image n w (!w)) (image n t t) ^ 2 = ‖image n w (!w)‖^2 + ‖image n t t‖^2 := by
  let a := image n w (!w)
  let b := image n t t
  have x : mirror flip a = a := by unfold a;rw [swap_image,Bool.not_not]
  have y : mirror flip b = -b := by unfold b;rw [swap_image,antipode]
  have eq : ‖a-b‖ = ‖a+b‖ := by
    rw [← mirror_norm flip_unit (a-b)]
    have r : mirror flip (a-b) = mirror flip a - mirror flip b := by
      simp only [mirror,map_sub,mul_sub]
    rw [r,x,y,sub_neg_eq_add]
  have add := congrArg (fun r : ℝ => r^2) eq
  change dist a b ^ 2 = _
  rw [dist_eq_norm]
  change ‖a-b‖^2 = ‖a‖^2+‖b‖^2
  simp only [Complex.sq_norm,Complex.normSq_add,Complex.normSq_sub] at add ⊢
  linarith

#print axioms perpendicular
end Square

end
end KiwiLean.R404.Triangular.QuadLimit
