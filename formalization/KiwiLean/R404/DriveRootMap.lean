import KiwiLean.R404.DriveRootMob
import KiwiLean.R404.DriveRootIso

/-! Identification of the entire translated chart, including every boundary
point. In the original coordinates translation acts by the automorphism
sending the physical root to zero, up to rotation. -/
namespace KiwiLean.R404.Triangular.Drive
open KiwiLean.R398.Arm KiwiLean.R398.Arm.Transform.Stop
open Peel Cardy Set MeasureTheory Filter Real
open scoped Topology Classical
noncomputable section
open Metric Boundary
namespace Recenter

open SC.Grid
variable {U W : Set Site} {c x y : Site} {z : ℂ}
open TileDomain.Mapping

variable (D : Pointed U) (E : DiskMap (shift U c))

theorem toward : MapsTo (fun z => center c+z) (tileRegion (shift U c)) (tileRegion U) :=
  fun _ m => shift_tiles.mp m

theorem away : MapsTo (fun z => z-center c) (tileRegion U) (tileRegion (shift U c)) := by
  intro z m
  rw [shift_tiles,add_sub_cancel]
  exact m

theorem small (m : c ∈ U) : ‖D.project (center c)‖ < 1 :=
  mem_ball_zero_iff.mp (D.onto (Banks.center_in m))

theorem identify (m : c ∈ U) :
    ∃ u : ℂ, ‖u‖ = 1 ∧ ∀ z ∈ closure (tileRegion (shift U c)),
      mob (D.project (center c)) (D.project (center c + z)) = u * E.project z := by
  let a := D.project (center c)
  have ok : ‖a‖ < 1 := small D m
  let f := fun z => mob a (D.project (center c + E.map z))
  let g := fun z => E.project (D.map (mob (-a) z) - center c)
  have h := mob_into ok
  have j := mob_into (show ‖-a‖ < 1 by rwa [norm_neg])
  have step : MapsTo (fun z => center c + E.map z) (ball (0:ℂ) 1) (tileRegion U) :=
    toward.comp E.into
  have back : MapsTo (fun z => D.map (mob (-a) z) - center c) (ball (0:ℂ) 1)
      (tileRegion (shift U c)) := away.comp (D.into.comp j.into)
  have df : DifferentiableOn ℂ f (ball 0 1) :=
    h.diff.comp (D.back.1.comp (E.regular.1.const_add _) step) (D.onto.comp step)
  have dg : DifferentiableOn ℂ g (ball 0 1) :=
    E.back.1.comp ((D.regular.1.comp j.diff j.into).sub_const _) back
  have ff : f 0 = 0 := by unfold f; rw [E.zero,add_zero];exact mob_self a
  have gg : g 0 = 0 := by
    have e : mob (-a) 0 = a := by simp [mob]
    unfold g
    rw [e,show D.map a = center c from D.right (subset_closure (Banks.center_in m)),
      sub_self,E.back_zero]
  have inv : LeftInvOn g f (ball 0 1) := by
    intro z hz
    unfold g f
    rw [mob_back ok (mem_ball_zero_iff.mp (D.onto (step hz))).le,
      D.right (subset_closure (step hz)),add_sub_cancel_left,E.left (ball_subset_closedBall hz)]
  obtain ⟨u,unit,val⟩ := rotation df dg (h.into.comp (D.onto.comp step)) (E.onto.comp back)
    ff gg inv
  refine ⟨u,unit,?_⟩
  have e : EqOn (fun z => mob a (D.project (center c + z))) (fun z => u * E.project z)
      (tileRegion (shift U c)) := by
    intro z hz
    have exactVal := val _ (E.onto hz)
    unfold f at exactVal
    rwa [E.right (subset_closure hz)] at exactVal
  have cont : Continuous (fun z : ℂ => center c+z) := by fun_prop
  have into := (toward (c:=c) (U:=U)).closure cont
  exact fun _ hz => e.of_subset_closure
    ((mob_cont ok).comp (D.back.2.comp cont.continuousOn into)
      (D.toDiskMap.project_closure.comp into))
    (E.back.2.const_mul u) subset_closure Subset.rfl hz

#print axioms identify

end Recenter

end
end KiwiLean.R404.Triangular.Drive
