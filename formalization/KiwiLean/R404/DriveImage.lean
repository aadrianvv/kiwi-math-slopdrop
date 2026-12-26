import KiwiLean.R404.DriveCharts

/-! The protected chart disk in the physical capture estimate is
independent of the choice of extremal chart. Schwarz rigidity supplies
the inverse rotation inside the unit disk. -/
namespace KiwiLean.R404.Triangular.Drive
open KiwiLean.R398.Arm KiwiLean.R398.Arm.Transform.Stop
open Peel Cardy Set MeasureTheory Filter Real
open scoped Topology Classical
noncomputable section

open Metric

theorem chart_image {V : Set Site} (D : Pointed V) (E : Chart V)
    {r : ℝ} (rs : r ≤ 1) : D.map '' ball 0 r ⊆ E.image r := by
  let f := D.project ∘ E.map
  have zero : f 0 = 0 := by simp [f,E.zero,D.toDiskMap.back_zero]
  have target : MapsTo f (ball 0 1) (closedBall (f 0) 1) := by
    rw [zero]
    exact fun _ hz => ball_subset_closedBall (D.onto (E.into hz))
  have p := D.toDiskMap.pos
  have unit : ‖dslope f 0 0‖ = 1 := by
    have d : DifferentiableAt ℂ D.project (E.map 0) := E.zero.symm ▸ D.toDiskMap.back_differentiable
    have m := E.diff.differentiableAt (ball_mem_nhds _ zero_lt_one)
    unfold f
    rw [dslope_same,(d.hasDerivAt.comp 0 m.hasDerivAt).deriv,
      E.zero,D.toDiskMap.deriv_project,norm_mul,norm_inv,E.extremal,Complex.norm_real,
      Real.norm_eq_abs,abs_of_pos p,inv_mul_cancel₀ p.ne']
  have pure := Complex.affine_of_mapsTo_ball_of_norm_dslope_eq_div
    (D.back.1.comp E.diff E.into) target (mem_ball_self zero_lt_one)
    (by change ‖dslope f 0 0‖ = _;rw [unit,div_one])
  rintro _ ⟨z,hz,rfl⟩
  let w := z / dslope f 0 0
  have hw : w ∈ ball (0:ℂ) r := by
    rwa [mem_ball,dist_zero_right,show w = z / dslope f 0 0 from rfl,norm_div,unit,div_one,
      ← dist_zero_right,← mem_ball]
  have inside := ball_subset_ball rs hw
  have eq := pure inside
  change f w = f 0 + (w - 0) • dslope f 0 0 at eq
  rw [zero,sub_zero,zero_add,smul_eq_mul] at eq
  have id : D.project (E.map w) = z :=
    eq.trans (div_mul_cancel₀ _ (norm_ne_zero_iff.mp (unit.trans_ne one_ne_zero)))
  exact ⟨w,hw,(D.right (subset_closure (E.into inside))).symm.trans (congrArg D.map id)⟩

#print axioms chart_image

end
end KiwiLean.R404.Triangular.Drive
