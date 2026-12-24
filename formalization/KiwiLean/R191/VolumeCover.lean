import KiwiLean.R191.FacetIncidence
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.Convex.Topology

/-! # R191 §5: a visible facet separates each point in the added volume

A point gained by adding the viewer need not itself be in general position.
Strictly separate it from the old hull, then maximize the number of tight
sample constraints while preserving strict separation. Whenever fewer
than d are tight, two spare old points give an affine tilt that vanishes
at the separated point and all tight constraints.
-/
set_option autoImplicit false

open Finset Module
open scoped Classical

noncomputable section
namespace KiwiLean.R191

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {S F : Finset E}

private theorem tilt_fixing_viewer (hg : SampleGeneralPosition S)
    (hs : finrank ℝ E + 1 ≤ S.card) (hf : F ⊆ S) (hsmall : F.card < finrank ℝ E) (w : E) :
    ∃ v : E →ᵃ[ℝ] ℝ, v w = 0 ∧ (∀ z ∈ F, v z = 0) ∧ ∃ z ∈ S, 0 < v z := by
  obtain ⟨x, hx, hx'⟩ := exists_mem_notMem_of_card_lt_card
    (show F.card < S.card by omega)
  have hcx : (insert x F).card ≤ finrank ℝ E := (card_insert_le x F).trans hsmall
  obtain ⟨y, hy, hy'⟩ := exists_mem_notMem_of_card_lt_card
    (show (insert x F).card < S.card by omega)
  have hcy : (insert y F).card ≤ finrank ℝ E := (card_insert_le y F).trans hsmall
  have hn : x ∉ insert y F := by
    intro h
    rcases mem_insert.mp h with hxy | hF
    · exact hy' (mem_insert.mpr (Or.inl hxy.symm))
    exact hx' hF
  obtain ⟨u,hux,hu⟩ := hg.tilt hs (insert_subset_iff.mpr ⟨hy,hf⟩) hcy hx hn
  obtain ⟨v,hvy,hv⟩ := hg.tilt hs (insert_subset_iff.mpr ⟨hx,hf⟩) hcx hy hy'
  by_cases hw : u w = 0
  · exact ⟨u,hw,fun z hz => hu z (mem_insert_of_mem hz),x,hx,hux.symm ▸ one_pos⟩
  refine ⟨v - (v w / u w) • u, ?_, ?_, y, hy, ?_⟩
  · change v w - v w / u w * u w = 0
    rw [div_mul_cancel₀ _ hw, sub_self]
  · intro z hz
    change v z - v w / u w * u z = 0
    rw [hv z (mem_insert_of_mem hz), hu z (mem_insert_of_mem hz), mul_zero, sub_zero]
  · change 0 < v y - v w / u w * u y
    rw [hvy, hu y (mem_insert_self _ _), mul_zero, sub_zero]
    exact one_pos

/-- An arbitrary outside point sees some old facet. There is no
general-position hypothesis on the point `w` itself. -/
theorem exists_visible_of_notMem_hull (hg : SampleGeneralPosition S)
    (hs : finrank ℝ E + 1 ≤ S.card) {w : E} (hw : w ∉ convexHull ℝ (↑S : Set E)) :
    (visibleSupports S w).Nonempty := by
  obtain ⟨l,a,hl,ha⟩ := geometric_hahn_banach_closed_point
    (convex_convexHull ℝ _) (S.finite_toSet.isClosed_convexHull ℝ) hw
  let u := l.toLinearMap.toAffineMap - AffineMap.const ℝ E a
  have hu (z : E) (hz : z ∈ S) : u z < 0 :=
    sub_neg.mpr (hl z (subset_convexHull ℝ _ hz))
  let C := S.powerset.filter fun A => ∃ v, ExposesOn S A v ∧ 0 < v w
  have hC : C.Nonempty := by
    have hex : ExposesOn S ∅ u :=
      ⟨fun z hz => (hu z hz).le, fun z hz => iff_of_false (hu z hz).ne (notMem_empty _)⟩
    exact ⟨∅, mem_filter.mpr ⟨mem_powerset.mpr (empty_subset _),u,hex,sub_pos.mpr ha⟩⟩
  obtain ⟨F,hF,hmax⟩ := C.exists_max_image Finset.card hC
  obtain ⟨hfs,v,hv,hvw⟩ := mem_filter.mp hF
  have hf := mem_powerset.mp hfs
  have hle := hg.card_tight_le hf (fun z hz => (hv.2 z (hf hz)).mpr hz) hvw
  have hge : finrank ℝ E ≤ F.card := by
    by_contra! hsmall
    obtain ⟨t, htw, ht, hpos⟩ := tilt_fixing_viewer hg hs hf hsmall w
    obtain ⟨B,r,_,hb,_,hex,hincr⟩ := tilt_support hf hv ht
    have he : 0 < (v + r • t) w := by
      change 0 < v w + r * t w
      rwa [htw, mul_zero, add_zero]
    have hbc : B ∈ C := mem_filter.mpr ⟨mem_powerset.mpr hb,_,hex,he⟩
    exact (hincr hpos).not_ge (hmax _ hbc)
  exact ⟨F,mem_visibleSupports.mpr ⟨⟨hf,hle.antisymm hge⟩,v,hv,hvw⟩⟩

/-- Each gained point lies strictly beyond an old supporting facet,
on the same side as the new sample point. -/
theorem gained_point_separated (hg : SampleGeneralPosition S)
    (hs : finrank ℝ E + 1 ≤ S.card) {w x : E}
    (hw : w ∈ convexHull ℝ (insert x (↑S : Set E)) \ convexHull ℝ (↑S : Set E)) :
    ∃ F ⊆ S, F.card = finrank ℝ E ∧
      ∃ u, ExposesOn S F u ∧ 0 < u x ∧ 0 < u w := by
  obtain ⟨F,hF⟩ := exists_visible_of_notMem_hull hg hs hw.2
  obtain ⟨⟨hf,hc⟩,u,hu,huw⟩ := mem_visibleSupports.mp hF
  refine ⟨F,hf,hc,u,hu,?_,huw⟩
  by_contra! hux
  have hsub : insert x (↑S : Set E) ⊆ u ⁻¹' Set.Iic 0 := by
    rintro z (rfl|hz)
    · exact hux
    exact hu.1 z hz
  exact huw.not_ge (convexHull_min hsub ((convex_Iic (0 : ℝ)).affine_preimage u) hw.1)

end KiwiLean.R191
end
