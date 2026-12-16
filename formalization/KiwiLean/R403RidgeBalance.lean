import KiwiLean.R403TangentFacet
import KiwiLean.R403Symmetry

/-! # One-sided comparisons on genuine ridges suffice

If the first support point is not in the relative interior, translate
it within the support. A support of lower dimension has zero volume.
Reversing the orientation uses an isometry of the two kernels and hence
preserves the standard Euclidean measure exactly. Only after comparing
those masses do we change to an arbitrary Haar normalization.
-/

set_option autoImplicit false

open Set Filter Topology MeasureTheory
open scoped Classical Pointwise ENNReal
noncomputable section
namespace KiwiLean.R403

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {K : Set E} {f : E →L[ℝ] ℝ} {p q : E}

namespace tangentSection

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem shift (K : Set E) (f : E →L[ℝ] ℝ) (p : E) (v : f.ker) :
    tangentSection K f (p+(v:E)) =
      (fun u : f.ker => v+u) ⁻¹' tangentSection K f p := by
  ext u
  change p+v+(u:E) ∈ K ↔ p+((v:E)+u) ∈ K
  rw [add_assoc]

theorem volume_shift (K : Set E) (f : E →L[ℝ] ℝ) (p : E) (v : f.ker) :
    volume (tangentSection K f (p+(v:E))) = volume (tangentSection K f p) := by
  rw [shift,measure_preimage_add]

theorem volume_opposite (hc : IsCompact K) (f : E →L[ℝ] ℝ) (p : E) :
    volume (tangentSection K (-f) p) = volume (tangentSection K f p) := by
  have he : (-f).ker = f.ker := by
    ext x
    change -f x = 0 ↔ f x = 0
    exact neg_eq_zero
  let e := LinearIsometryEquiv.ofEq _ _ he
  exact e.measurePreserving.measure_preimage (compact hc f p).measurableSet.nullMeasurableSet

theorem volume_zero (hc : IsCompact K) (hk : Convex ℝ K)
    (hi : ¬(interior (tangentSection K f p)).Nonempty) :
    volume (tangentSection K f p) = 0 := by
  have h := (convex hk f p).addHaar_frontier volume
  rwa [frontier,(compact hc f p).isClosed.closure_eq,not_nonempty_iff_eq_empty.mp hi,
    sdiff_empty] at h

end tangentSection

/-- Only the lower support is required to carry a patch, and only the
inequality toward the other support is requested. -/
def OneSidedSections (K : Set E) : Prop :=
  ∀ (f : E →L[ℝ] ℝ), f ≠ 0 → ∀ p ∈ K, ∀ q ∈ K,
    (∀ x ∈ K, f p ≤ f x) → (∀ x ∈ K, f x ≤ f q) → Patch K f p →
    volume.real (tangentSection K f p) ≤ volume.real (tangentSection K f q)

namespace OneSidedSections

theorem le (h : OneSidedSections K) (hc : IsCompact K) (hk : Convex ℝ K)
    (hf : f ≠ 0) (hq : q ∈ K)
    (hl : ∀ x ∈ K, f p ≤ f x) (hu : ∀ x ∈ K, f x ≤ f q) :
    volume (tangentSection K f p) ≤ volume (tangentSection K f q) := by
  by_cases hi : (interior (tangentSection K f p)).Nonempty
  · obtain ⟨v,hv⟩ := hi
    have hh := h f hf _ (show v ∈ tangentSection K f p from interior_subset hv) q hq
      (by rw [map_add,show f v = 0 from v.property,add_zero]; exact hl) hu
      (tangentSection.patch_add hv)
    rw [measureReal_def,tangentSection.volume_shift,measureReal_def] at hh
    exact (ENNReal.toReal_le_toReal (tangentSection.compact hc f p).measure_lt_top.ne
      (tangentSection.compact hc f q).measure_lt_top.ne).mp hh
  rw [tangentSection.volume_zero hc hk hi]
  exact bot_le

theorem balanced (h : OneSidedSections K) (hc : IsCompact K) (hk : Convex ℝ K) :
    BalancedSections K := by
  intro f hf p hp q hq hl hu μ hμ
  have ha := h.le hc hk hf hq hl hu
  have hb := h.le hc hk (neg_ne_zero.mpr hf) hp
    (fun x hx => neg_le_neg (hu x hx)) (fun x hx => neg_le_neg (hl x hx))
  rw [tangentSection.volume_opposite hc,tangentSection.volume_opposite hc] at hb
  change μ (tangentSection K f p) = μ (tangentSection K f q)
  rw [Measure.isAddLeftInvariant_eq_smul μ volume, Measure.smul_apply,Measure.smul_apply,
    ha.antisymm hb]

end OneSidedSections

/-- The intrinsic facet body is full-dimensional by the patch
hypothesis. Minkowski uniqueness is applied in its own vector space. -/
theorem symmetricFacets_of_oneSided (hc : IsCompact K) (hk : Convex ℝ K)
    (hV : ∃ V : Set E, V.Finite ∧ convexHull ℝ V = K)
    (h : ∀ f : E →L[ℝ] ℝ, f ≠ 0 → ∀ p ∈ K, (∀ x ∈ K, f x ≤ f p) →
      Patch K f p → OneSidedSections (tangentSection K f p)) :
    SymmetricFacets K := by
  intro f hf p hp hm hpatch
  have hs := tangentSection.compact hc f p
  have hv := tangentSection.convex hk f p
  apply tangentSection.symmetric
  exact centrallySymmetric_of_balancedSections hs hv
    ⟨_,tangentSection.zero_interior hpatch⟩ (tangentSection.finite_hull hV hp hm)
    ((h f hf p hp hm hpatch).balanced hs hv)

end KiwiLean.R403
