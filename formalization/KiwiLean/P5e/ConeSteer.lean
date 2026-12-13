import KiwiLean.P5e.ConeCorridor
import Mathlib.Topology.MetricSpace.Thickening

/-! Any compact subset of the exterior can be steered through the
common waypoint −v along straight segments with a uniform tolerance.
No regularity of the boundary is needed. -/
namespace KiwiLean.P5e.Squash
open Metric Set Filter
noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {K : Set E} (h : Pointed K)
include h

theorem Pointed.inner_scale {v : E} (hv : v ∈ interior K) {a : ℝ} (ha : 0 < a) :
    a • v ∈ interior K := by
  have hc : Continuous (fun y : E ↦ a⁻¹ • y) := continuous_const.smul continuous_id
  have he : a • v ∈ (fun y ↦ a⁻¹ • y) ⁻¹' interior K := by
    change a⁻¹ • a • v ∈ interior K
    rwa [inv_smul_smul₀ ha.ne']
  refine mem_interior_iff_mem_nhds.mpr (mem_of_superset
    ((isOpen_interior.preimage hc).mem_nhds he) ?_)
  intro y hy
  have hm := h.smul a ha.le _ (interior_subset (show a⁻¹ • y ∈ interior K from hy))
  rwa [smul_inv_smul₀ ha.ne'] at hm

theorem Pointed.exterior_segment {v x : E} (hv : v ∈ K) (hn : v ≠ 0) (hx : x ∉ K)
    {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) : (1-t) • x - t • v ∉ K := by
  rcases ht.2.eq_or_lt with he|he
  · rw [he,sub_self,zero_smul,one_smul,zero_sub]
    exact fun hm ↦ hn (h.pointed v hv hm)
  intro hm
  have hg := h.add_mem hm (h.smul t ht.1 v hv)
  rw [sub_add_cancel] at hg
  have hp := sub_pos.mpr he
  have h' := h.smul (1-t)⁻¹ (by positivity) _ hg
  rw [inv_smul_smul₀ hp.ne'] at h'
  exact hx h'

theorem Pointed.uniform_waypoint {H : Set E} (hc : IsCompact H) (hu : H ⊆ Kᶜ)
    {v : E} (hv : v ∈ K) (hn : v ≠ 0) :
    ∃ δ > 0, ∀ x ∈ H, ∀ t ∈ Icc (0:ℝ) 1, closedBall ((1-t) • x - t • v) δ ⊆ Kᶜ := by
  let f := fun y : E × ℝ ↦ (1-y.2) • y.1 - y.2 • v
  have hf : Continuous f := by unfold f; fun_prop
  have hh : f '' (H ×ˢ Icc (0:ℝ) 1) ⊆ Kᶜ := by
    rintro _ ⟨⟨x,t⟩,⟨hx,ht⟩,rfl⟩
    exact h.exterior_segment hv hn (hu hx) ht
  obtain ⟨δ,hd,hδ⟩ := ((hc.prod isCompact_Icc).image hf).exists_cthickening_subset_open
    h.closed.isOpen_compl hh
  refine ⟨δ,hd,fun x hx t ht ↦ (closedBall_subset_cthickening ?_ δ).trans hδ⟩
  exact ⟨(x,t),⟨hx,ht⟩,rfl⟩

theorem Pointed.transverse {v x : E} (hv : v ∈ interior K) (hx : x ∈ frontier K)
    {a : ℝ} (ha : 0 < a) : x - a • v ∉ K ∧ x + a • v ∈ interior K := by
  rw [h.closed.frontier_eq] at hx
  have he := h.inner_scale hv ha
  refine ⟨fun hm ↦ hx.2 ?_,by rw [add_comm]; exact h.inner_add he hx.1⟩
  simpa only [add_comm (a • v),sub_add_cancel] using h.inner_add he hm

#print axioms Pointed.uniform_waypoint
#print axioms Pointed.transverse
end
end KiwiLean.P5e.Squash