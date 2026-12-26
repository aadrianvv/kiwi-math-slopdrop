import KiwiLean.R404.DriveRootRadius

/-! Strict interior bound for the limiting projection at any point
of a compact connected probe. Adjoining one radial segment permits
the fixed-origin maximum modulus principle. -/
namespace KiwiLean.R404.Triangular.Drive
open KiwiLean.R398.Arm KiwiLean.R398.Arm.Transform.Stop
open Peel Cardy Set MeasureTheory Filter Real
open scoped Topology Classical
noncomputable section
open Metric QuadLimit
namespace Rhombus
open Square Recenter

namespace Observer

variable {k n : ℕ} {x : Site}

variable {K : Set ℂ}

structure Target (k : ℕ) (x : Site) (K : Set ℂ) : Prop extends Inside k x where
  comp : IsCompact K
  conn : IsPreconnected K
  mark : anchor k x ∈ K
  sub : K ⊆ Square.core 1

namespace Target
variable (h : Target k x K)
include h

theorem interior : ContinuousOn radial K ∧ ∀ z ∈ K, ‖radial z‖ < 1 := by
  let a := anchor k x
  let j := fun t : ℝ => (t:ℂ)*a
  let J := j '' Icc 0 1
  have ct : Continuous j := by unfold j;fun_prop
  have endpt : a ∈ J := ⟨1,right_mem_Icc.mpr zero_le_one,by simp [j]⟩
  have zero : (0:ℂ) ∈ J := ⟨0,left_mem_Icc.mpr zero_le_one,by simp [j]⟩
  have sub : J ⊆ Square.core 1 := by
    rintro _ ⟨t,⟨p,q⟩,rfl⟩ b
    unfold j
    rw [coord_scale,abs_mul,abs_of_nonneg p]
    exact (mul_le_of_le_one_left (abs_nonneg _) q).trans_lt (h.sub h.mark b)
  obtain ⟨c,d,p,room⟩ := radial_interior (h.comp.union (isCompact_Icc.image ct))
    (h.conn.union a h.mark endpt (isPreconnected_Icc.image j ct.continuousOn))
    (Or.inr zero) (union_subset h.sub sub)
  refine ⟨c.mono subset_union_left,fun z hz => ?_⟩
  exact (le_of_tendsto (scaled_limit (h.sub hz)).norm
    (room.mono fun _ k => k _ (Or.inl hz))).trans_lt (sub_lt_self _ p)

theorem at_anchor : ‖radial (anchor k x)‖ < 1 := h.interior.2 _ h.mark

theorem anchor_limit : Tendsto (fun n => (charts (k*n)).project (center (location x n)))
    atTop (𝓝 (radial (anchor k x))) := by
  simp_rw [← expand_anchor h.kp]
  exact (scaled_limit (h.sub h.mark)).comp h.toInside.scale

#print axioms interior
#print axioms anchor_limit
end Target

end Observer
end Rhombus

end
end KiwiLean.R404.Triangular.Drive
