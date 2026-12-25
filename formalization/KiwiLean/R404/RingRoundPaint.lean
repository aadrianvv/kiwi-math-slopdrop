import KiwiLean.R404.RingNativeRoundChart
import KiwiLean.R404.RingRoundSites
import KiwiLean.R404.RingGaugeTiles

/-! # Exact pullback of a common round paint, uniformly over marked domains

The two bounding squares are in physical lattice units, the middle disk
is literally the *same* Euclidean disk in unit-chart coordinates. Its
definition has no physical cutoff. This removes any correspondence of
tiny painted polygon boundaries from the cross-mesh comparison. -/

noncomputable section
namespace KiwiLean.R404.Triangular.PivotalAngle
open Set Metric KiwiLean.R404.RingTransfer KiwiLean.R398.Arm
open KiwiLean.R398.Arm.Transform.Stop KiwiLean.R398.Arm.Transform.Stop.Cardy
open KiwiLean.R398.Arm.Transform.Stop.Peel

def roundPaint {V : Set Site} (D : DiskMap V) (s : ℝ) : Set Site :=
  {z | center z ∈ closure (tileRegion V) ∧ ‖D.project (center z)‖ ≤ 10*s}

theorem roundPaint_fit {V : Set Site} (D : DiskMap V) {s N : ℝ}
    (sp : 0 < s) (ss : 20*s ≤ legRatio) (np : 0 < N)
    (lo : N ≤ radius V) (hi : radius V ≤ 2*N) :
    boxAround 0 ⌊s*N⌋₊ ⊆ roundPaint D s ∧ roundPaint D s ⊆ boxAround 0 ⌊80*s*N⌋₊ := by
  obtain ⟨forward,back⟩ := round_chart_at_zero D sp ss
  apply round_sites center (latticeDist 0) _ _ _ sp np lo hi D.right _ forward back
  intro z
  constructor
  · simpa only [axial_center,latticeDist,sub_zero] using norm_le_axial (center z)
  simpa only [center_norm,latticeDist,sub_zero] using latticeRadius_le_twice_euclidean z

#print axioms roundPaint_fit
end KiwiLean.R404.Triangular.PivotalAngle
