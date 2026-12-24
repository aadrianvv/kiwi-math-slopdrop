import KiwiLean.R398.PeelContact
import KiwiLean.R398.PeelConformalPower

/-!
# A single cut on a pointed boundary

The point at the cut has offset one full turn. Everywhere else the
angle is strictly inside the turn and continuous on the boundary.
-/

namespace KiwiLean.R398.Arm.Transform.Stop.Peel

open KiwiLean.R404.Triangular Set Filter Metric Real Cardy Boundary
open scoped Topology
noncomputable section

theorem turn_injective {s t : ℝ} (width : |s-t| < 2*π)
    (eq : direction s = direction t) : s = t := by
  obtain ⟨k,le⟩ := Boundary.lift s t
  rw [eq,dist_self,mul_zero] at le
  have eq := sub_eq_zero.mp (abs_nonpos_iff.mp le)
  obtain ⟨lo,hi⟩ := abs_lt.mp width
  rcases lt_trichotomy k 0 with neg|zero|pos
  · have cmp : (k:ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt neg
    linarith only [mul_le_mul_of_nonneg_right cmp two_pi_pos.le,lo,eq]
  · simpa only [zero,Int.cast_zero,zero_mul,sub_zero] using eq
  · have cmp : (1:ℝ) ≤ k := by exact_mod_cast Int.add_one_le_of_lt pos
    linarith only [mul_le_mul_of_nonneg_right cmp two_pi_pos.le,hi,eq]

namespace Pointed

variable {V : Set Site} (D : Pointed V)

theorem edge_mem (s : ℝ) : D.edge s ∈ frontier (tileRegion V) := by
  rw [(show IsOpen (tileRegion V) from isOpen_interior).frontier_eq]
  exact ⟨D.toDiskMap.map_closure (D.closed s),
    D.toDiskMap.boundary (by rw [norm_mul,D.unit,Boundary.unit,one_mul])⟩

theorem edge_cont : Continuous D.edge := by
  have c := D.regular.2
  rw [closure_ball _ one_ne_zero] at c
  exact continuousOn_univ.mp
    (c.comp (((continuous_circleMap 0 1).const_mul D.d).continuousOn) (fun s _ => D.closed s))

theorem edge_periodic : Function.Periodic D.edge (2*π) := by
  intro t
  rw [edge,edge,Boundary.periodic t]

theorem edge_inj {a b : ℝ} (short : b < a+2*π) : InjOn D.edge (Icc a b) := by
  intro s hs t ht eq
  apply turn_injective (by rw [abs_lt];constructor <;> linarith only [hs.1,hs.2,ht.1,ht.2,short])
  rw [← D.relative_edge,← D.relative_edge,eq]

theorem relative_norm {z : ℂ} (hz : z ∈ frontier (tileRegion V)) :
    ‖D.relative z‖ = 1 := by
  rw [(show IsOpen (tileRegion V) from isOpen_interior).frontier_eq] at hz
  have le := D.toDiskMap.project_closure hz.1
  rw [mem_closedBall,dist_zero_right] at le
  rw [relative,norm_mul,norm_inv,D.unit,inv_one,one_mul]
  exact le_antisymm le (le_of_not_gt fun lt => hz.2 (D.toDiskMap.inside hz.1 lt))

theorem edge_of_direction {z : ℂ} {t : ℝ} (hz : z ∈ frontier (tileRegion V))
    (eq : direction t = D.relative z) : D.edge t = z := by
  rw [edge,eq,relative,mul_inv_cancel_left₀ D.nz]
  exact D.right (frontier_subset_closure hz)

def offset (z : ℂ) := π + Complex.arg (- D.relative z)

theorem offset_pos (z : ℂ) : 0 < D.offset z := by
  unfold offset
  linarith only [Complex.neg_pi_lt_arg (- D.relative z)]

theorem offset_le (z : ℂ) : D.offset z ≤ 2*π := by
  unfold offset
  linarith only [Complex.arg_le_pi (- D.relative z)]

theorem edge_offset {z : ℂ} (hz : z ∈ frontier (tileRegion V)) :
    D.edge (D.offset z) = z := by
  apply D.edge_of_direction hz
  have add : direction (D.offset z) =
      direction π * direction (Complex.arg (- D.relative z)) := ray_add _ _
  rw [add,argument (by rw [norm_neg,D.relative_norm hz]),formula,Complex.exp_pi_mul_I]
  ring

theorem offset_lt {z : ℂ} (hz : z ∈ frontier (tileRegion V)) (ne : z ≠ D.edge 0) :
    D.offset z < 2*π := by
  refine lt_of_le_of_ne (D.offset_le z) fun eq => ne ?_
  rw [← D.edge_offset hz,eq,show 2*π = 0+2*π by ring,D.edge_periodic]

theorem offset_cont {S : Set ℂ} (b : S ⊆ frontier (tileRegion V)) (cut : D.edge 0 ∉ S) :
    ContinuousOn D.offset S := by
  intro z hz
  have key : - D.relative z ∈ Complex.slitPlane := by
    by_contra neg
    rw [Complex.mem_slitPlane_iff,not_or,not_lt,not_not] at neg
    have lt := D.offset_lt (b hz) (fun eq => cut (eq ▸ hz))
    unfold offset at lt
    have a : Complex.arg (- D.relative z) < π := by linarith only [lt]
    have zero := (Complex.arg_lt_pi_iff.mp a).resolve_right (not_not.mpr neg.2)
    have h : - D.relative z = 0 := Complex.ext (neg.1.antisymm zero) neg.2
    have norm := D.relative_norm (b hz)
    rw [neg_eq_zero.mp h,norm_zero] at norm
    exact zero_ne_one norm
  have c : ContinuousOn (fun z => - D.relative z) S :=
    ((D.back.2.mono (b.trans frontier_subset_closure)).const_mul D.d⁻¹).neg
  exact (continuousWithinAt_const.add ((Complex.continuousAt_arg key).comp_continuousWithinAt
    (f := fun z => - D.relative z) (c z hz)))

theorem offset_edge {t : ℝ} (ht : t ∈ Ioc 0 (2*π)) : D.offset (D.edge t) = t := by
  apply turn_injective (by rw [abs_lt];constructor <;>
    linarith only [D.offset_pos (D.edge t),D.offset_le (D.edge t),ht.1,ht.2])
  rw [← D.relative_edge,← D.relative_edge,D.edge_offset (D.edge_mem t)]

end Pointed
end
end KiwiLean.R398.Arm.Transform.Stop.Peel
