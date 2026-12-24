import KiwiLean.R403ZonotopeCriterion
import KiwiLean.R403SupportingPlanes
import Mathlib.Analysis.Normed.Affine.AddTorsorBases

/-! # The three-dimensional zonotope criterion

In a supporting plane a non-facet has empty relative interior, hence
is a point or a segment. Thus only genuine two-dimensional faces need
a symmetry hypothesis, expressed by the same patch condition as in the
stationary comparison.
-/

set_option autoImplicit false

open Set Filter Topology Module
open scoped Classical Pointwise
noncomputable section
namespace KiwiLean.R403

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {K : Set E} {f : E →L[ℝ] ℝ}

namespace Zones

private theorem face_eq {p : E} (hp : p ∈ face K f) :
    face K f = {x | x ∈ K ∧ f x = f p} := by
  refine Subset.antisymm (fun x hx => ⟨hx.1,face_const hp hx⟩) ?_
  exact fun x hx => ⟨hx.1, fun y hy => (hp.2 y hy).trans_eq hx.2.symm⟩

private def slice (K : Set E) (f : E →L[ℝ] ℝ) (p : E) : Set f.ker :=
  {u | p + (u:E) ∈ K}

private theorem compact_slice (hc : IsCompact K) (f : E →L[ℝ] ℝ) (p : E) :
    IsCompact (slice K f p) := by
  have he := (Homeomorph.addLeft p).isClosedEmbedding.comp
    f.isClosed_ker.isClosedEmbedding_subtypeVal
  exact he.isCompact_preimage hc

private theorem convex_slice (hk : Convex ℝ K) (f : E →L[ℝ] ℝ) (p : E) :
    Convex ℝ (slice K f p) := by
  intro u hu v hv a b ha hb hab
  change p + (a • (u:E) + b • (v:E)) ∈ K
  rw [show p + (a • (u:E) + b • (v:E)) = a • (p+(u:E)) + b • (p+(v:E)) by
    rw [smul_add,smul_add,add_add_add_comm,← add_smul,hab,one_smul]]
  exact hk hu hv ha hb hab

private theorem slice_patch {p : E} (hp : p ∈ face K f)
    (hi : (interior (slice K f p)).Nonempty) :
    ∃ q ∈ face K f, Patch K f q := by
  obtain ⟨u,hu⟩ := hi
  obtain ⟨r,hr,hb⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hu)
  refine ⟨p+(u:E), ?_, ?_⟩
  · rw [face_eq hp]
    exact ⟨show u ∈ slice K f p from interior_subset hu, by rw [map_add,show f u = 0 from u.property,add_zero]⟩
  filter_upwards [Metric.ball_mem_nhds (0:E) hr] with x hx hfx
  let v : f.ker := ⟨x,hfx⟩
  have h : u+v ∈ Metric.ball u r := by
    rw [Metric.mem_ball,dist_eq_norm,add_sub_cancel_left]
    exact show ‖x‖ < r from by simpa [Metric.mem_ball] using hx
  rw [add_assoc]
  exact hb h

private theorem of_symmetric_slice {p : E} (hp : p ∈ face K f)
    (hs : CentrallySymmetric (slice K f p)) : CentrallySymmetric (face K f) := by
  obtain ⟨c,hc⟩ := hs
  refine symmetric_of_reflect (c := p+(c:E)) ?_
  intro x hx
  let u : f.ker := ⟨x-p,by
    change f (x-p) = 0
    rw [map_sub,face_const hp hx,sub_self]⟩
  have hu : u ∈ slice K f p := by
    change p+(x-p) ∈ K
    rw [add_sub_cancel]
    exact hx.1
  let w := c+c-u
  have hw : w ∈ slice K f p := (hc u).mp hu
  rw [show p+(c:E)+(p+(c:E))-x = p+(w:E) by
    change p+(c:E)+(p+(c:E))-x = p+((c:E)+c-(x-p))
    abel, face_eq hp]
  exact ⟨hw, by rw [map_add,show f w = 0 from w.property,add_zero]⟩

variable [FiniteDimensional ℝ E]

/-- A planar compact convex set with empty interior and at least two
points equals the segment joining its extrema. -/
private theorem thin_symmetric (hd : finrank ℝ E = 2)
    (hc : IsCompact K) (hk : Convex ℝ K) (hn : K.Nonempty)
    (hi : ¬(interior K).Nonempty) : CentrallySymmetric K := by
  by_cases hs : K.Subsingleton
  · exact symmetric_small hs hn
  obtain ⟨x,hx,y,hy,hxy⟩ := Set.not_subsingleton_iff.mp hs
  obtain ⟨g,hg⟩ := exists_positive_form (sub_ne_zero.mpr hxy)
  rw [map_sub] at hg
  obtain ⟨p,hp,hmin⟩ := hc.exists_isMinOn hn g.continuous.continuousOn
  obtain ⟨q,hq,hmax⟩ := hc.exists_isMaxOn hn g.continuous.continuousOn
  have hlt : g p < g q := (hmin hy).trans_lt ((sub_pos.mp hg).trans_le (hmax hx))
  have hne : q-p ≠ 0 := sub_ne_zero.mpr (fun h => hlt.ne (congrArg g h.symm))
  have hnt : vectorSpan ℝ K ≠ ⊤ := by
    intro he
    apply hi
    rw [hk.interior_nonempty_iff_affineSpan_eq_top]
    have hn' : (affineSpan ℝ K : Set E).Nonempty := ⟨p,subset_affineSpan ℝ _ hp⟩
    rw [← AffineSubspace.direction_eq_top_iff_of_nonempty hn',direction_affineSpan]
    exact he
  have hdim := Submodule.finrank_lt_finrank_of_lt (lt_top_iff_ne_top.mpr hnt)
  rw [finrank_top,hd] at hdim
  have hle : ℝ ∙ (q-p) ≤ vectorSpan ℝ K :=
    (Submodule.span_singleton_le_iff_mem _ _).mpr (vsub_mem_vectorSpan ℝ hq hp)
  have heq : ℝ ∙ (q-p) = vectorSpan ℝ K := by
    apply Submodule.eq_of_le_of_finrank_eq hle
    have hr := Submodule.finrank_mono hle
    rw [finrank_span_singleton hne] at hr ⊢
    omega
  suffices he : K = segment ℝ p q from he.symm ▸ symmetric_segment _ _
  refine Subset.antisymm ?_ (hk.segment_subset hp hq)
  intro z hz
  have hz' : z-p ∈ ℝ ∙ (q-p) := heq.symm ▸ vsub_mem_vectorSpan ℝ hz hp
  obtain ⟨t,ht⟩ := Submodule.mem_span_singleton.mp hz'
  have he := congrArg g ht
  rw [map_smul,smul_eq_mul,map_sub,map_sub] at he
  have h0 : 0 ≤ t := nonneg_of_mul_nonneg_left (by rw [he]; exact sub_nonneg.mpr (hmin hz))
    (sub_pos.mpr hlt)
  have h1 : t ≤ 1 := le_of_mul_le_mul_right (by rw [he,one_mul]; exact (sub_le_sub_iff_right _).mpr (hmax hz)) (sub_pos.mpr hlt)
  rw [segment_eq_image']
  exact ⟨t,⟨h0,h1⟩,by change p + t • (q-p) = z; rw [ht]; abel⟩

private theorem ker_dim (hd : finrank ℝ E = 3) (hf : f ≠ 0) : finrank ℝ f.ker = 2 := by
  have hne : f.toLinearMap ≠ 0 := fun h => hf (by ext z; exact LinearMap.congr_fun h z)
  have he := f.toLinearMap.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr (LinearMap.surjective_of_ne_zero hne),
    finrank_top, Module.finrank_self, hd] at he
  change finrank ℝ f.toLinearMap.ker = 2
  omega

end Zones

open Zones

/-- Symmetry of every actual facet, not of all supporting sections. -/
def SymmetricFacets (K : Set E) : Prop :=
  ∀ f : E →L[ℝ] ℝ, f ≠ 0 → ∀ p ∈ K, (∀ x ∈ K, f x ≤ f p) →
    Patch K f p → CentrallySymmetric {x | x ∈ K ∧ f x = f p}

theorem IsZonotope.symmetric_facets (h : IsZonotope K) : SymmetricFacets K := by
  intro f _ p hp hmax _
  rw [← face_eq (show p ∈ face K f from ⟨hp,hmax⟩)]
  exact h.symmetric_face f

theorem IsZonotope.symmetric_body (h : IsZonotope K) : CentrallySymmetric K := by
  simpa only [face_zero] using h.symmetric_face 0

variable [FiniteDimensional ℝ E]

/-- Dimension three is essential only here: every lower-dimensional
proper support face is a segment or a singleton. -/
theorem symmetric_faces_of_facets_three (hd : finrank ℝ E = 3)
    (hc : IsCompact K) (hk : Convex ℝ K) (hn : K.Nonempty)
    (hs : CentrallySymmetric K) (hF : SymmetricFacets K) (f : E →L[ℝ] ℝ) :
    CentrallySymmetric (face K f) := by
  by_cases hf : f = 0
  · rwa [hf,face_zero]
  obtain ⟨p,hp⟩ := face_nonempty hc hn f
  by_cases hi : (interior (slice K f p)).Nonempty
  · obtain ⟨q,hq,hpatch⟩ := slice_patch hp hi
    rw [face_eq hq]
    exact hF f hf q hq.1 hq.2 hpatch
  have h0 : (0 : f.ker) ∈ slice K f p := by simpa [slice] using hp.1
  exact of_symmetric_slice hp (thin_symmetric (ker_dim hd hf) (compact_slice hc f p)
    (convex_slice hk f p) ⟨0,h0⟩ hi)

/-- The three-dimensional zonotope criterion, with a literal finite sum
of closed segments. All facets are required, but not any lower faces. -/
theorem zonotope_iff_symmetric_facets_three (hd : finrank ℝ E = 3)
    (hV : ∃ V : Set E, V.Finite ∧ convexHull ℝ V = K) (hn : K.Nonempty) :
    IsZonotope K ↔ CentrallySymmetric K ∧ SymmetricFacets K := by
  refine ⟨fun h => ⟨h.symmetric_body,h.symmetric_facets⟩,fun h => ?_⟩
  apply (zonotope_iff_symmetric_faces hV hn).mpr
  obtain ⟨V,hV,rfl⟩ := hV
  exact symmetric_faces_of_facets_three hd (hV.isCompact_convexHull ℝ)
    (convex_convexHull ℝ V) hn h.1 h.2

end KiwiLean.R403
