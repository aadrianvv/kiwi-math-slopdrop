import KiwiLean.R404.RingRoundContinuum
import KiwiLean.R404.RingTouchedRadius

/-! # Tile-intersection digitization preserves the fixed-core sandwich -/
noncomputable section
namespace KiwiLean.R404.Triangular.PivotalAngle
open Set Metric KiwiLean.R404.RingTransfer KiwiLean.R398.Arm KiwiLean.R398.Arm.Transform.Stop
open KiwiLean.R398.Arm.Transform.Stop.Cardy KiwiLean.R398.Arm.Transform.Stop.Peel

theorem roundTiles_fit {V : Set Site} (D : DiskMap V) {s N : ℝ}
    (sp : 0 < s) (ss : 20*s ≤ legRatio) (np : 0 < N) (one : 1 ≤ s*N)
    (lo : N ≤ radius V) (hi : radius V ≤ 2*N) :
    boxAround 0 ⌊s*N⌋₊ ⊆ roundTiles D s ∧ roundTiles D s ⊆ boxAround 0 ⌊82*s*N⌋₊ := by
  obtain ⟨inn,_⟩ := roundPaint_fit D sp ss np lo hi
  obtain ⟨_,back⟩ := round_chart_at_zero D sp ss
  constructor
  · exact fun z hz => ⟨center z,inn hz,center_tile _⟩
  rintro z ⟨p,hp,tilep⟩
  have small := back (D.project p) hp.2
  rw [D.right hp.1] at small
  have d : ‖center z‖ ≤ ‖p‖+1 := by
    have d0 := dist_triangle (center z) p 0
    rw [dist_zero_right,dist_zero_right] at d0
    have bd : dist (center z) p ≤ 1 := by rw [dist_comm]; exact tile_bound tilep
    calc ‖center z‖ ≤ dist (center z) p + ‖p‖ := d0
         _ ≤ ‖p‖+1 := by linarith only [bd]
  exact touched_radius _ sp one hi (by simpa only [center_norm,latticeDist,sub_zero]
    using latticeRadius_le_twice_euclidean z) d small

#print axioms roundTiles_fit
end KiwiLean.R404.Triangular.PivotalAngle

