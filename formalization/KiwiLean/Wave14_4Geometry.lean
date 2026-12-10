module
public import KiwiLean.Wave14_4Support
import Mathlib.Data.List.Nodup

@[expose] public section
namespace KiwiLean.Wave14_4

/-- Affine coordinates with an exposing supporting hyperplane for every specified simplex
facet. Extra exposed faces are allowed, so an obstruction applies in particular to exact
realizations of the boundary complex. -/
def AffineFacetRealization (r : ℕ) (F : FacetFamily) : Prop :=
  ∃ x : ℤ → Fin r → ℝ, ∀ f ∈ F, AffineIndependent ℝ (fun i : f => x i) ∧
    ∃ (L : (Fin r → ℝ) →ₗ[ℝ] ℝ) (b : ℝ), (∀ v ∈ f, L (x v)+b=0) ∧
      ∀ v∈vertexLabels F, v∉f → 0 < L (x v) + b

theorem AffineFacetRealization.supported {r : ℕ} {F : FacetFamily}
    (h : AffineFacetRealization r F) : HasSupportingFacets (r+1) F := by
  obtain ⟨x,h⟩ := h
  refine ⟨fun a => homogeneousColumn (x a),?_⟩
  intro f hf
  obtain ⟨hi,L,b,hL,hp⟩ := h f hf
  let M := L.comp (LinearMap.funLeft ℝ ℝ (@Fin.succ r)) + b • LinearMap.proj 0
  have he (v : ℤ) : M (homogeneousColumn (x v)) = L (x v) + b := by
    have hs : homogeneousColumn (x v) ∘ Fin.succ = x v := by
      funext j
      simp [homogeneousColumn]
    simp [M,homogeneousColumn,LinearMap.funLeft,hs]
  exact ⟨(linearIndependent_homogeneousColumn_iff _).2 hi,M,
    fun v hv => (he v).trans (hL v hv), fun v hv hn => (he v).symm ▸ hp v hv hn⟩

/-- Interpret the finite strict-sign input directly from the listed facets' supporting
hyperplanes, allowing independent choices of sign on disconnected groups. -/
theorem facetSides_of_supported {d : ℕ} {p : ℤ → Fin (d+1) → ℝ} {F : FacetFamily}
    {facets : List (List ℤ)} {vertices : List ℤ}
    (h : ∀ f ∈ F, SupportedFacet p (vertexLabels F) f)
    (hf : ∀ f ∈ facets, f.toFinset ∈ F)
    (hv : ∀ v ∈ vertices, v ∈ vertexLabels F)
    (hd : ∀ f ∈ facets, f.Nodup ∧ f.length = d) : FacetSides (detBracket p) facets vertices := by
  intro f hmem v hv' hnv w hw' hnw
  obtain ⟨hi,L,hL,hpos⟩ := h _ (hf _ hmem)
  obtain ⟨nd,hl⟩ := hd _ hmem
  let idx (j : Fin d) : f.toFinset :=
    ⟨f.get (j.cast hl.symm),List.mem_toFinset.mpr (f.get_mem _)⟩
  have inj : Function.Injective idx := by
    intro i j hij
    exact Fin.ext (congrArg (@Fin.val f.length) (nd.get_inj_iff.mp (congrArg Subtype.val hij)))
  have hid := hi.comp idx inj
  have he (j : Fin d) : f[j.val]?.getD 0 = (idx j).val := by
    have hj : j.val < f.length := hl ▸ j.isLt
    simp [idx,hj,List.get_eq_getElem]
  have extend (z : ℤ) (hz : z ∉ f) : (f++[z]).Nodup :=
    nd.append (List.nodup_singleton _) (List.disjoint_singleton.2 hz)
  rw [ordered_det_eq _ _ (by simp [hl]) (extend v hnv),
    ordered_det_eq _ _ (by simp [hl]) (extend w hnw)]
  exact detBracket_same_side p f hl (by simpa only [he,Function.comp_def] using hid) L
    (fun a ha => hL a (List.mem_toFinset.mpr ha)) v w
    (hpos v (hv v hv') (by simpa using hnv)) (hpos w (hv w hw') (by simpa using hnw))

#print axioms AffineFacetRealization.supported
#print axioms facetSides_of_supported
end KiwiLean.Wave14_4
