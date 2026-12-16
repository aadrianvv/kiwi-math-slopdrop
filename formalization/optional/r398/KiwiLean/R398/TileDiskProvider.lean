import KiwiLean.R398.PeelTileChart
import TauCeti.Analysis.Complex.Conformal.SimplyConnected
import TauCeti.Analysis.Complex.Conformal.Caratheodory
import TauCeti.Analysis.Complex.Conformal.Inverse.BoundaryCluster
import TauCeti.Analysis.Complex.Conformal.Inverse.Function
import TauCeti.Analysis.Complex.Conformal.BoundaryCorrespondence
import TauCeti.Analysis.Complex.Conformal.Koebe
import TauCeti.Topology.FilledHull

/-!
# Disk charts for the actual finite lattice domains

This adapter uses the analytic results of TauCeti (Apache 2.0) at
commit 1f9b4414105d86e487a4ac4c3d3397076a44d0d2. The lattice
no-holes condition supplies square roots. The locally connected
frontier gives the boundary extension, and the connected interior
approach regions force injectivity of that extension. No Jordan
parameterization or smoothness of the tile domains is assumed.
-/

namespace KiwiLean.R398.Arm.Transform.Stop.Peel

open KiwiLean.R404.Triangular Set Filter Metric Real Cardy Boundary
open scoped Topology
noncomputable section

open Bornology

namespace TileDomain

theorem filled {V : Set Site} (dom : Domain V) :
    TauCeti.filledHull (tileRegion V) ⊆ tileRegion V := by
  intro z hz
  by_contra out
  exact complement_component_unbounded dom out (TauCeti.mem_filledHull_iff.mp hz)

theorem pointed_map {V : Set Site} (dom : Domain V) :
    ∃ p : ℂ → ℂ, p 0 = 0 ∧ DifferentiableOn ℂ p (tileRegion V) ∧
      BijOn p (tileRegion V) (ball 0 1) := by
  have op : IsOpen (tileRegion V) := isOpen_interior
  have proper : tileRegion V ≠ univ := by
    intro eq
    exact NormedSpace.unbounded_univ ℝ ℂ (eq ▸ bounded dom)
  have roots := TauCeti.hasHolomorphicSquareRoots_of_filledHull_subset op (filled dom)
  obtain ⟨p,hp,extremal⟩ :=
    TauCeti.exists_isMaxOn_norm_deriv_of_hasHolomorphicSquareRoots roots op
      (pathConnected dom).isConnected.isPreconnected proper (origin dom)
  exact ⟨p,hp.map_base,hp.differentiableOn,hp.mapsTo,hp.injOn,
    TauCeti.surjOn_ball_of_isMaxOn op roots (origin dom) hp extremal⟩

theorem extended {V : Set Site} (dom : Domain V) {f : ℂ → ℂ}
    (hd : DifferentiableOn ℂ f (ball 0 1)) (hb : BijOn f (ball 0 1) (tileRegion V)) :
    ∃ g : ℂ → ℂ, EqOn g f (ball 0 1) ∧ ContinuousOn g (closedBall 0 1) ∧
      BijOn g (closedBall 0 1) (closure (tileRegion V)) := by
  have bd : IsBounded (f '' ball 0 1) := by rw [hb.image_eq];exact bounded dom
  have lc : LocallyConnectedSpace (frontier (f '' ball 0 1)) := by
    rw [hb.image_eq];exact locallyConnected V
  have acc : ∀ a ∈ frontier (f '' ball 0 1),
      TauCeti.IsPreconnectedApproachAt (f '' ball 0 1) a := by
    rw [hb.image_eq]
    exact fun a _ => TauCeti.isPreconnectedApproachAt_def.mpr (approach V a)
  obtain ⟨g,gc,eq⟩ := TauCeti.exists_continuousOn_closedBall_eqOn_of_locallyConnectedSpace_frontier
    one_pos hd hb.injOn bd
  have inj := TauCeti.injOn_closedBall_of_isPreconnected_image_approach
    one_pos hd hb.injOn gc eq acc
  refine ⟨g,eq,gc,?_⟩
  have closed : closure (ball (0:ℂ) 1) = closedBall 0 1 := closure_ball _ one_ne_zero
  have full := TauCeti.bijOn_closure_closure_image isBounded_ball
    (closed.symm ▸ gc : ContinuousOn g (closure (ball 0 1))) eq (closed.symm ▸ inj)
  rwa [closed,hb.image_eq] at full

theorem chart {V : Set Site} (dom : Domain V) : Nonempty (DiskMap V) := by
  obtain ⟨p,pz,pd,pb⟩ := pointed_map dom
  let f := Function.invFunOn p (tileRegion V)
  have fd : DifferentiableOn ℂ f (ball 0 1) := by
    have inv := DifferentiableOn.invFunOn pd isOpen_interior pb.injOn
    rwa [pb.image_eq] at inv
  have fb : BijOn f (ball 0 1) (tileRegion V) := BijOn.symm pb.invOn_invFunOn.symm pb
  obtain ⟨g,eq,gc,full⟩ := extended dom fd fb
  have left : LeftInvOn g p (tileRegion V) := fun _ hz =>
    (eq (pb.mapsTo hz)).trans (pb.invOn_invFunOn.1 hz)
  exact from_extension dom pz pd pb (fd.congr (fun _ hz => eq hz)) left gc full

end TileDomain

theorem domainCharts : DomainCharts := fun _ dom => TileDomain.chart dom

end
end KiwiLean.R398.Arm.Transform.Stop.Peel
