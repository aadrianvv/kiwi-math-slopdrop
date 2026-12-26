import KiwiLean.R404.DriveMaps

/-! The inverse of a reverse radial transition is analytic on every
open disk carried inside its image. This permits estimates independent
of the physical starting shape. -/
namespace KiwiLean.R404.Triangular.Drive
open KiwiLean.R398.Arm KiwiLean.R398.Arm.Transform.Stop
open Peel Cardy Set MeasureTheory Filter Real
open scoped Topology Classical
noncomputable section

open Metric
variable {U V : Set Site} (D : Pointed U) (E : Pointed V)

def unroll (w : ℂ) := D.d⁻¹ * E.project (D.map (D.d*w))

theorem unroll_zero : unroll D E 0 = 0 := by
  simp [unroll,D.zero,E.toDiskMap.back_zero]

theorem back_in {z : ℂ} (sub : V ⊆ U) (hz : z ∈ ball (0:ℂ) 1) :
    D.map (D.d * D.change E z) = E.map (D.d*z) := by
  rw [Pointed.change,Pointed.relative,mul_inv_cancel_left₀ D.nz]
  exact D.right (subset_closure (tileRegion_mono sub (E.into (D.rotate hz))))

theorem unroll_inverse (sub : V ⊆ U) :
    LeftInvOn (unroll D E) (D.change E) (ball 0 1) := by
  intro z hz
  rw [unroll,back_in D E sub hz,E.left (ball_subset_closedBall (D.rotate hz)),
    inv_mul_cancel_left₀ D.nz]

theorem unroll_maps (sub : V ⊆ U) :
    MapsTo (unroll D E) (D.change E '' ball 0 1) (ball 0 1) := by
  rintro _ ⟨z,hz,rfl⟩
  rwa [unroll_inverse D E sub hz]

theorem unroll_smooth (sub : V ⊆ U) :
    DifferentiableOn ℂ (unroll D E) (D.change E '' ball 0 1) := by
  have into : MapsTo (fun w => D.d*w) (D.change E '' ball 0 1) (ball 0 1) := by
    rintro _ ⟨z,hz,rfl⟩
    have m := D.onto (tileRegion_mono sub (E.into (D.rotate hz)))
    change D.d * D.change E z ∈ ball (0:ℂ) 1
    rw [Pointed.change,Pointed.relative,mul_inv_cancel_left₀ D.nz]
    exact m
  have maps : MapsTo (fun w => D.map (D.d*w)) (D.change E '' ball 0 1) (tileRegion V) := by
    rintro _ ⟨z,hz,rfl⟩
    change D.map (D.d * D.change E z) ∈ tileRegion V
    rw [back_in D E sub hz]
    exact E.into (D.rotate hz)
  exact (E.back.1.comp (D.regular.1.comp (by fun_prop) into) maps).const_mul D.d⁻¹

#print axioms unroll_smooth

end
end KiwiLean.R404.Triangular.Drive
