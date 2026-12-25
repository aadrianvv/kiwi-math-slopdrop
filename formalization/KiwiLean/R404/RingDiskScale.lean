import KiwiLean.R398.TileBounds
import KiwiLean.R398.ArmDisk

/-! # A canonical disk target strictly inside each comparison window

Even when the desired relative radius is exactly one, adding two
lattice units keeps its true conformal radius in [M,2M).  The error
remains at most three lattice units for all scales. -/
noncomputable section
namespace KiwiLean.R404.RingTransfer
open Set Filter KiwiLean.R404.Triangular KiwiLean.R398.Arm
open scoped Topology

theorem disk_scale_bounds {a : ℝ} (one : 1 ≤ a) (two : a < 2) :
    ∀ᶠ M : ℝ in atTop, let V := disk (a*M+2);
      Domain V ∧ M ≤ radius V ∧ radius V < 2*M ∧
        a*M+1 ≤ radius V ∧ radius V ≤ a*M+3 := by
  filter_upwards [eventually_gt_atTop (3/(2-a)),eventually_gt_atTop (0:ℝ)] with M large mp
  have far := (div_lt_iff₀ (sub_pos.mpr two)).mp large
  have low := le_mul_of_one_le_left mp.le one
  have pos : 1 < a*M+2 := by linarith only [low,mp]
  obtain ⟨l,h⟩ := radius_disk pos
  exact ⟨disk_domain (by linarith),by linarith only [l,low],by linarith only [far,h],
    by linarith only [l],by linarith only [h]⟩

#print axioms disk_scale_bounds
end KiwiLean.R404.RingTransfer
