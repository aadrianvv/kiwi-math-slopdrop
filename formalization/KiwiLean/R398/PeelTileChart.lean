import KiwiLean.R398.PeelTileRotation

/-!
# Assembly of a disk chart from a pointed Riemann map and its extension

Only interior holomorphicity and the closed extension in the reverse
direction are needed. Compactness supplies the other boundary extension.
-/

namespace KiwiLean.R398.Arm.Transform.Stop.Peel

open KiwiLean.R404.Triangular Set Filter Metric Real Cardy Boundary
open scoped Topology
noncomputable section

namespace TileDomain

theorem from_extension {V : Set Site} (dom : Domain V) {p g : ℂ → ℂ}
    (pz : p 0 = 0) (pd : DifferentiableOn ℂ p (tileRegion V))
    (pb : BijOn p (tileRegion V) (ball 0 1)) (gd : DifferentiableOn ℂ g (ball 0 1))
    (undo : LeftInvOn g p (tileRegion V)) (gc : ContinuousOn g (closedBall 0 1))
    (full : BijOn g (closedBall 0 1) (closure (tileRegion V))) : Nonempty (DiskMap V) := by
  let q := Function.invFunOn g (closedBall 0 1)
  have qc : ContinuousOn q (closure (tileRegion V)) :=
    inverse_continuous (isCompact_closedBall _ _) gc full
  have inv : InvOn q g (closedBall 0 1) (closure (tileRegion V)) := full.invOn_invFunOn
  have agree : EqOn q p (tileRegion V) := by
    intro z hz
    have eq := inv.1 (ball_subset_closedBall (pb.mapsTo hz))
    rwa [undo hz] at eq
  have qd := pd.congr (f₁ := q) fun _ hz => agree hz
  have zero := undo (origin dom)
  rw [pz] at zero
  have reg : DiffContOnCl ℂ g (ball 0 1) := ⟨gd,by rwa [closure_ball _ one_ne_zero]⟩
  have onto : MapsTo q (tileRegion V) (ball 0 1) := fun _ hz => (agree hz).symm ▸ pb.mapsTo hz
  exact normalized zero reg ⟨qd,qc⟩ (undo.mapsTo pb.surjOn) onto inv.1 inv.2

end TileDomain
end
end KiwiLean.R398.Arm.Transform.Stop.Peel
