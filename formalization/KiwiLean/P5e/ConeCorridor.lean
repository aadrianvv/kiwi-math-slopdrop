import KiwiLean.P5e.ConeDual
import Mathlib.Analysis.Convex.PathConnected
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-! The two boundary rays and their exterior midpoint displacement.
The construction is intrinsic to the cone, and does not rely on an
orthant, a polyhedral description, or a two-dimensional aperture. -/
namespace KiwiLean.P5e.Squash
open Metric Set Filter Module
open scoped Topology
noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {K : Set E} (h : Pointed K)
include h

theorem Pointed.add_mem {x y : E} (hx : x ∈ K) (hy : y ∈ K) : x + y ∈ K := by
  have he := h.convex (h.smul 2 (by norm_num) _ hx) (h.smul 2 (by norm_num) _ hy)
    (show (0:ℝ) ≤ 1/2 by norm_num) (show (0:ℝ) ≤ 1/2 by norm_num) (by norm_num)
  simpa only [smul_smul,show (1:ℝ)/2*2 = 1 by norm_num,one_smul] using he

theorem Pointed.inner_add {v z : E} (hv : v ∈ interior K) (hz : z ∈ K) :
    v + z ∈ interior K := by
  have hc : Continuous (fun x : E ↦ x - z) := continuous_id.sub continuous_const
  have he : v + z ∈ (fun x ↦ x - z) ⁻¹' interior K := by simpa using hv
  refine mem_interior_iff_mem_nhds.mpr (mem_of_superset
    ((isOpen_interior.preimage hc).mem_nhds he) ?_)
  intro x hx
  simpa using h.add_mem (interior_subset (show x-z ∈ interior K from hx)) hz

theorem Pointed.face_scale {x : E} (hx : x ∈ frontier K) {a : ℝ} (ha : 0 < a) :
    a • x ∈ frontier K := by
  rw [h.closed.frontier_eq] at hx ⊢
  refine ⟨h.smul a ha.le _ hx.1,fun hi ↦ hx.2 ?_⟩
  have hc : Continuous (fun y : E ↦ a • y) := continuous_const.smul continuous_id
  have he : x ∈ (fun y ↦ a • y) ⁻¹' interior K := hi
  refine mem_interior_iff_mem_nhds.mpr (mem_of_superset
    ((isOpen_interior.preimage hc).mem_nhds he) ?_)
  intro y hy
  have hm := h.smul a⁻¹ (by positivity) _ (interior_subset (show a • y ∈ interior K from hy))
  rwa [inv_smul_smul₀ ha.ne'] at hm

theorem Pointed.face_ray {v w : E} (hv : v ∈ interior K) (hw : w ∉ K) :
    ∃ a : ℝ, 0 < a ∧ v + a • w ∈ frontier K := by
  have he : segment ℝ v w ⊆ K ∪ (interior K)ᶜ := by
    intro x _
    by_cases hx : x ∈ interior K
    · exact Or.inl (interior_subset hx)
    · exact Or.inr hx
  obtain ⟨x,hx,hk,hi⟩ := isPreconnected_closed_iff.mp
    (convex_segment (𝕜 := ℝ) v w).isPreconnected _ _ h.closed isOpen_interior.isClosed_compl he
      ⟨v,left_mem_segment _ _ _,interior_subset hv⟩
      ⟨w,right_mem_segment _ _ _,fun h' ↦ hw (interior_subset h')⟩
  have hxv : v ≠ x := fun eq ↦ hi (eq ▸ hv)
  have hxw : w ≠ x := fun eq ↦ hw (eq.symm ▸ hk)
  obtain ⟨c,d,hc,hd,_,hcd⟩ := mem_openSegment_of_ne_left_right hxv hxw hx
  have hm : x ∈ frontier K := by rw [h.closed.frontier_eq]; exact ⟨hk,hi⟩
  have hs := h.face_scale hm (inv_pos.mpr hc)
  rw [← hcd,smul_add,inv_smul_smul₀ hc.ne',smul_smul] at hs
  exact ⟨c⁻¹*d,by positivity,hs⟩

theorem Pointed.corridor [FiniteDimensional ℝ E] [ProperSpace E]
    (hd : 2 ≤ finrank ℝ E) {v : E} (hv : v ∈ interior K) (hv' : v ≠ 0) :
    ∃ x y z : E, x ∈ frontier K ∧ x ≠ 0 ∧ y ∈ frontier K ∧ y ≠ 0 ∧
      z ∉ K ∧ y + z = v ∧ x - z = v := by
  obtain ⟨f,hf⟩ := h.positive
  have hp := hf v (interior_subset hv) hv'
  have hker : LinearMap.ker f.toLinearMap ≠ ⊥ :=
    LinearMap.ker_ne_bot_of_finrank_lt (by rw [Module.finrank_self]; exact hd)
  obtain ⟨w,hw,hn⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker
  change f w = 0 at hw
  obtain ⟨a,ha,ha'⟩ := h.face_ray hv (w := w) (fun hw' ↦ (hf w hw' hn).ne' hw)
  obtain ⟨b,hb,hb'⟩ := h.face_ray hv (w := -w) (fun hw' ↦
    (hf (-w) hw' (neg_ne_zero.mpr hn)).ne' (by rw [map_neg,hw,neg_zero]))
  let c := 2*b/(a+b)
  let d := 2*a/(a+b)
  have hc : 0 < c := by unfold c; positivity
  have hd' : 0 < d := by unfold d; positivity
  have hsum : c+d = 2 := by unfold c d; field_simp; ring
  have hmul : c*a = d*b := by unfold c d; ring
  let x := c • (v + a • w)
  let y := d • (v + b • (-w))
  have hx : x ∈ frontier K := h.face_scale ha' hc
  have hy : y ∈ frontier K := h.face_scale hb' hd'
  have he : x + y = v + v := by
    unfold x y
    rw [smul_add,smul_add,add_add_add_comm,← add_smul,hsum,two_smul,
      smul_smul,smul_smul,hmul,smul_neg,add_neg_cancel,add_zero]
  have hx' : x ≠ 0 := by
    have hh : 0 < f x := by simp only [x,map_smul,map_add,hw,smul_eq_mul,mul_zero,add_zero]; exact mul_pos hc hp
    exact fun hz ↦ hh.ne' (by rw [hz,map_zero])
  have hy' : y ≠ 0 := by
    have hh : 0 < f y := by simp only [y,map_smul,map_add,map_neg,hw,neg_zero,smul_eq_mul,mul_zero,add_zero]; exact mul_pos hd' hp
    exact fun hz ↦ hh.ne' (by rw [hz,map_zero])
  refine ⟨x,y,x-v,hx,hx',hy,hy',?_,?_,sub_sub_cancel _ _⟩
  · intro hm
    rw [h.closed.frontier_eq] at hx
    apply hx.2
    simpa [add_comm] using h.inner_add hv hm
  · rw [← add_sub_assoc,add_comm y x,he,add_sub_cancel_right]

#print axioms Pointed.corridor
end
end KiwiLean.P5e.Squash