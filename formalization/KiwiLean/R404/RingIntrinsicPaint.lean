import KiwiLean.R404.RingRoundPaint
import Mathlib.Analysis.Complex.Schwarz

/-! # The common round paint is intrinsic

Schwarz contraction both ways shows that the normalized radial coordinate
agrees throughout the tiled domain and on its boundary. In particular
the identical center sites are painted no matter which Riemann chart
or marked-quad representation a comparison uses. -/
noncomputable section
namespace KiwiLean.R404.Triangular.PivotalAngle
open Set Metric KiwiLean.R398.Arm KiwiLean.R398.Arm.Transform.Stop
open KiwiLean.R398.Arm.Transform.Stop.Cardy KiwiLean.R398.Arm.Transform.Stop.Peel

private theorem project_radius_le {V : Set Site} (D E : DiskMap V) {z : ℂ}
    (hz : z ∈ tileRegion V) : ‖E.project z‖ ≤ ‖D.project z‖ := by
  let f := E.project ∘ D.map
  have f0 : f 0 = 0 := by simp only [f, Function.comp_apply, D.zero, E.back_zero]
  have fd : DifferentiableOn ℂ f (ball 0 1) := E.back.1.comp D.regular.1 D.into
  have fm : MapsTo f (ball 0 1) (closedBall (f 0) 1) := by
    rw [f0]
    exact fun w hw => ball_subset_closedBall (E.onto (D.into hw))
  have h := Complex.dist_le_dist_of_mapsTo_ball fd fm (D.onto hz)
  rw [f0,dist_zero_right,dist_zero_right] at h
  simpa only [f,Function.comp_apply,D.right (subset_closure hz)] using h

theorem project_radius_eq {V : Set Site} (D E : DiskMap V) :
    EqOn (fun z => ‖D.project z‖) (fun z => ‖E.project z‖) (closure (tileRegion V)) := by
  have h : EqOn (fun z => ‖D.project z‖) (fun z => ‖E.project z‖) (tileRegion V) :=
    fun _ hz => le_antisymm (project_radius_le E D hz) (project_radius_le D E hz)
  exact h.of_subset_closure D.back.2.norm E.back.2.norm subset_closure (Subset.rfl)

theorem roundPaint_eq {V : Set Site} (D E : DiskMap V) (s : ℝ) :
    roundPaint D s = roundPaint E s := by
  ext z
  change (_ ∧ _) ↔ (_ ∧ _)
  constructor
  · rintro ⟨cl,h⟩
    exact ⟨cl,(project_radius_eq D E cl).ge.trans h⟩
  · rintro ⟨cl,h⟩
    exact ⟨cl,(project_radius_eq E D cl).ge.trans h⟩

#print axioms project_radius_eq
#print axioms roundPaint_eq
end KiwiLean.R404.Triangular.PivotalAngle

