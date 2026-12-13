import KiwiLean.P5e.SegmentResample

/-! Box-uniform tail for approximations with arbitrary varying
meshes and arbitrary varying endpoints, as used in the path test. -/
namespace KiwiLean.P5e
open Filter MeasureTheory Real
open scoped Topology
noncomputable section

def adaptiveBad (m : ℕ) (X : ℝ → Plane) : Prop :=
  ∃ p d : Plane, InBox m p d ∧ Adaptive X p d (tolerance m)

/-- The origin and direction may vary with the tolerance; the horizontal
length has a fixed positive lower bound and both parameters stay bounded. -/
def FineSegment (x : ℝ → Plane) : Prop :=
  ∃ H w : ℝ, 0 < w ∧ ∀ ε : ℝ, 0 < ε → ∃ p d : Plane,
    |p.1| ≤ H ∧ |p.2| ≤ H ∧ |d.1| ≤ H ∧ |d.2| ≤ H ∧ w ≤ d.1 ∧ Adaptive x p d ε

theorem FineSegment.eventual {x : ℝ → Plane} (hf : FineSegment x) :
    ∀ᶠ m in atTop, adaptiveBad m x := by
  obtain ⟨H,w,hw,h⟩ := hf
  have ht : Tendsto (fun m : ℕ ↦ (m:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  filter_upwards [ht.eventually (eventually_ge_atTop H),
    tendsto_inv_atTop_nhds_zero_nat.eventually (gt_mem_nhds hw),
    eventually_gt_atTop 0] with m hm hu hp
  obtain ⟨p,d,h₁,h₂,h₃,h₄,hd,ha⟩ := h _ (tolerance_pos hp)
  exact ⟨p,d,⟨h₁.trans hm,h₂.trans hm,h₃.trans hm,h₄.trans hm,
    by rw [one_div]; exact hu.le.trans hd⟩,ha⟩

namespace PlanarLaw
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
  [IsProbabilityMeasure μ] {X : Ω → ℝ → Plane} (H : PlanarLaw X μ)
include H

theorem adaptive_tail :
    ∀ᶠ m : ℕ in atTop, μ.real {ω | adaptiveBad m (X ω)} ≤ exp (-(m:ℝ)) := by
  filter_upwards [approximation_tail H.continuous H.mesh,
    eventually_ge_atTop 10] with m h hm
  refine (measureReal_mono ?_ (measure_ne_top μ _)).trans h
  rintro ω ⟨p,d,hp,ha⟩
  exact ⟨p,d,hp,ha.resample hm hp⟩

theorem no_fine_segment : ∀ᵐ ω ∂μ, ¬ FineSegment (X ω) := by
  let S := {ω | FineSegment (X ω)}
  have hh : μ.real S ≤ 0 := by
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    have ht : Tendsto (fun m : ℕ ↦ exp (-(m:ℝ))) atTop (𝓝 0) :=
      tendsto_exp_neg_atTop_nhds_zero.comp tendsto_natCast_atTop_atTop
    refine eventual_bound (U := fun m ↦ {ω | adaptiveBad m (X ω)})
      (fun _ hw ↦ FineSegment.eventual hw) ?_
    filter_upwards [H.adaptive_tail,ht.eventually (gt_mem_nhds hε)] with m hm he
    rw [zero_add]
    exact hm.trans he.le
  exact measure_eq_zero_iff_ae_notMem.mp
    ((measureReal_eq_zero_iff (measure_ne_top μ S)).mp (le_antisymm hh measureReal_nonneg))

end PlanarLaw
#print axioms PlanarLaw.adaptive_tail
#print axioms PlanarLaw.no_fine_segment
end
end KiwiLean.P5e