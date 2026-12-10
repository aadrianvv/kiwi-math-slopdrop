import KiwiLean.Nill.Wave1_1ActualFacets
import KiwiLean.Nill.Wave1_1FiniteFaceSystem
import KiwiLean.Nill.Wave1_1FacetRadial

open Set
namespace KiwiLean.Wave1_1

universe u
variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- A codimension-one contact set determines its supporting halfspace uniquely. -/
theorem facet_halfspace_unique {P F : Set E} {f g : E →ₗ[ℝ] ℝ} {b c : ℝ}
    (hf : ∀ x ∈ P, f x ≤ b) (hg : ∀ x ∈ P, g x ≤ c)
    (hF : F = P ∩ {x | f x = b}) (hG : F = P ∩ {x | g x = c})
    (hn : F.Nonempty) (hneq : F ≠ P)
    (hd : Module.finrank ℝ (vectorSpan ℝ F) + 1 = Module.finrank ℝ E) :
    ∀ x, f x ≤ b ↔ g x ≤ c := by
  classical
  obtain ⟨a,ha⟩ := hn
  have hab : f a = b := (hF ▸ ha).2
  have hac : g a = c := (hG ▸ ha).2
  obtain ⟨y,hy,hyF⟩ : ∃ y ∈ P, y ∉ F := by
    by_contra! H
    apply hneq
    exact Subset.antisymm (hF ▸ inter_subset_left) H
  have hyf : f y < b := lt_of_le_of_ne (hf y hy) (fun hh => hyF (hF ▸ ⟨hy,hh⟩))
  have hyg : g y < c := lt_of_le_of_ne (hg y hy) (fun hh => hyF (hG ▸ ⟨hy,hh⟩))
  let z := y-a
  let A := vectorSpan ℝ F
  have hfz : f z < 0 := by rw [show z = y-a from rfl,map_sub,hab]; linarith
  have hgz : g z < 0 := by rw [show z = y-a from rfl,map_sub,hac]; linarith
  have hfA : A ≤ f.ker := by
    change vectorSpan ℝ F ≤ f.ker
    rw [vectorSpan_eq_span_vsub_set_right ℝ ha]
    apply Submodule.span_le.mpr
    rintro _ ⟨x,hx,rfl⟩
    change f (x-a) = 0
    rw [map_sub,hab,show f x=b from (hF ▸ hx).2,sub_self]
  have hgA : A ≤ g.ker := by
    change vectorSpan ℝ F ≤ g.ker
    rw [vectorSpan_eq_span_vsub_set_right ℝ ha]
    apply Submodule.span_le.mpr
    rintro _ ⟨x,hx,rfl⟩
    change g (x-a) = 0
    rw [map_sub,hac,show g x=c from (hG ▸ hx).2,sub_self]
  have hzA : z ∉ A := fun hz => hfz.ne (hfA hz)
  have htop : A ⊔ Submodule.span ℝ {z} = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    rw [Submodule.finrank_sup_span_singleton hzA]
    exact hd
  let α := g z / f z
  have hα : 0 < α := div_pos_of_neg_of_neg hgz hfz
  let L := g - α • f
  have hL (w : E) : L w = 0 := by
    have htop' : A ⊔ Submodule.span ℝ {z} ≤ L.ker := by
      apply sup_le
      · intro x hx
        change g x - α * f x = 0
        rw [show g x=0 from hgA hx,show f x=0 from hfA hx,mul_zero,sub_zero]
      · apply Submodule.span_le.mpr
        rintro _ rfl
        change g z - (g z / f z) * f z = 0
        rw [div_mul_cancel₀ _ hfz.ne,sub_self]
    exact htop' (htop ▸ Submodule.mem_top)
  intro x
  have H := hL (x-a)
  change g (x-a) - α * f (x-a) = 0 at H
  rw [map_sub,map_sub,hab,hac,sub_eq_zero] at H
  constructor
  · intro h
    have h' := mul_nonpos_of_nonneg_of_nonpos hα.le (sub_nonpos.mpr h)
    linarith
  · intro h
    have hz : α * (f x-b) ≤ 0 := by linarith
    exact sub_nonpos.mp (nonpos_of_mul_nonpos_right hz hα)

def facetFamily (P : Set E) : Set (Set E) :=
  {F | F.Nonempty ∧ Module.finrank ℝ (vectorSpan ℝ F) + 1 = Module.finrank ℝ E ∧
    ∃ (f : E →ₗ[ℝ] ℝ) (b : ℝ), (∀ x ∈ P, f x ≤ b) ∧ F = P ∩ {x | f x = b}}

omit [FiniteDimensional ℝ E] in
private theorem facetFamily_finite {S : Set E} (hS : S.Finite) :
    (facetFamily (convexHull ℝ S)).Finite := by
  apply (polytopeExposedFaces_finite hS).subset
  rintro F ⟨_,_,f,b,hf,he⟩
  exact Or.inr ⟨f,b,fun x hx => hf x (subset_convexHull ℝ _ hx),he⟩

/-- A finite, full-dimensional convex hull has a finite halfspace
presentation, indexed by its actual facets. -/
theorem exists_distinct_finite_facet_presentation {I : Type*} [Fintype I] [Nonempty I] (v : I → E)
    (hspan : vectorSpan ℝ (convexHull ℝ (range v)) = ⊤) :
    ∃ (J : Type u) (_ : Fintype J) (l : J → E →ₗ[ℝ] ℝ) (b : J → ℝ),
      convexHull ℝ (range v) = halfspacePolytope l b ∧
      (∀ j, (supportedFacet l b j).Nonempty ∧
        Module.finrank ℝ (vectorSpan ℝ (supportedFacet l b j)) + 1 = Module.finrank ℝ E) ∧
      Function.Injective (supportedFacet l b) ∧
      ∀ F ∈ facetFamily (convexHull ℝ (range v)), ∃ j, supportedFacet l b j = F := by
  classical
  let P := convexHull ℝ (range v)
  let J := ↥(facetFamily P)
  let : Fintype J := (facetFamily_finite (finite_range v)).fintype
  have w (j : J) : ∃ (f : E →ₗ[ℝ] ℝ) (b : ℝ), (∀ x ∈ P, f x ≤ b) ∧
    (j:Set E) = P ∩ {x | f x = b} := j.property.2.2
  choose l b hb hcontact using w
  have he : P = halfspacePolytope l b := by
    ext p
    refine ⟨fun hp j => hb j p hp,fun hp => ?_⟩
    by_contra h
    obtain ⟨f,c,hf,hsep,hn,hd⟩ := outside_point_violates_facet v h hspan
    rw [hspan,finrank_top] at hd
    let F := P ∩ {x | f x = c}
    have hfam : F ∈ facetFamily P := ⟨hn,hd,f.toLinearMap,c,hf,rfl⟩
    let j : J := ⟨F,hfam⟩
    have hFne : F ≠ P := by
      intro he
      change Module.finrank ℝ (vectorSpan ℝ F) + 1 = Module.finrank ℝ E at hd
      rw [he]
        at hd
      change vectorSpan ℝ P = ⊤ at hspan
      rw [hspan,finrank_top] at hd
      omega
    have H := facet_halfspace_unique hf (hb j) (F := F) rfl (hcontact j) hn hFne hd p
    exact hsep.not_ge (H.mpr (hp j))
  have hfacet (j : J) : supportedFacet l b j = (j : Set E) := by
    rw [hcontact j,he]
    rfl
  refine ⟨J,inferInstance,l,b,he,fun j => ?_,?_,?_⟩
  · rw [hfacet]
    exact ⟨j.property.1,j.property.2.1⟩
  · intro i j H
    exact Subtype.ext ((hfacet i).symm.trans (H.trans (hfacet j)))
  · intro F hF
    exact ⟨⟨F,hF⟩,hfacet ⟨F,hF⟩⟩

theorem exists_finite_facet_presentation {I : Type*} [Fintype I] [Nonempty I] (v : I → E)
    (hspan : vectorSpan ℝ (convexHull ℝ (range v)) = ⊤) :
    ∃ (J : Type u) (_ : Fintype J) (l : J → E →ₗ[ℝ] ℝ) (b : J → ℝ),
      convexHull ℝ (range v) = halfspacePolytope l b ∧
      ∀ j, (supportedFacet l b j).Nonempty ∧
        Module.finrank ℝ (vectorSpan ℝ (supportedFacet l b j)) + 1 = Module.finrank ℝ E := by
  obtain ⟨J,_,l,b,he,hf,_,_⟩ := exists_distinct_finite_facet_presentation v hspan
  exact ⟨J,inferInstance,l,b,he,hf⟩

/-- A full-dimensional finite convex hull is the union of cones from an
apex to the facets excluding that apex. The cones intersect exactly in
cones of the corresponding facet intersections. -/
theorem polytope_facets_cone_cover {I : Type*} [Fintype I] [Nonempty I] (v : I → E)
    (hspan : vectorSpan ℝ (convexHull ℝ (range v)) = ⊤) {a : E}
    (ha : a ∈ convexHull ℝ (range v)) :
    ∃ (J : Type u) (_ : Fintype J) (F : J → Set E),
      convexHull ℝ (range v) = {a} ∪ ⋃ j, coneAt a (F j) ∧
      (∀ j, IsExposed ℝ (convexHull ℝ (range v)) (F j) ∧ a ∉ F j ∧
        (F j).Nonempty ∧ Module.finrank ℝ (vectorSpan ℝ (F j)) + 1 = Module.finrank ℝ E) ∧
      ∀ i j (S T : Set E), S ⊆ F i → T ⊆ F j →
        coneAt a S ∩ coneAt a T = coneAt a (S ∩ T) := by
  classical
  obtain ⟨J,_,l,b,hP,hF⟩ := exists_finite_facet_presentation v hspan
  let J' := {j : J // l j a < b j}
  let F (j : J') := supportedFacet l b j
  have hbound : ∃ R : ℝ, ∀ y ∈ halfspacePolytope l b, ‖y‖ ≤ R :=
    hP ▸ ((finite_range v).isCompact_convexHull ℝ).isBounded.exists_norm_le
  refine ⟨J',inferInstance,F,hP.trans (coning_covers_halfspace_polytope l b hbound (hP ▸ ha)),
    ?_,fun i j S T hS hT => coneAt_inter_of_facet_subsets l b i.property j.property hS hT⟩
  intro j
  refine ⟨?_,fun hc => j.property.ne hc.2,(hF j).1,(hF j).2⟩
  rintro ⟨z,hz⟩
  refine ⟨(l j).toContinuousLinearMap,?_⟩
  ext x
  have hc : l j z = b j := hz.2
  change (x ∈ halfspacePolytope l b ∧ l j x = b j) ↔
    x ∈ convexHull ℝ (range v) ∧ ∀ y ∈ convexHull ℝ (range v), l j y ≤ l j x
  rw [← hP]
  exact ⟨fun ⟨hx,he⟩ => ⟨hx,fun y hy => (show l j y ≤ b j from (hP ▸ hy) j).trans_eq he.symm⟩,
    fun ⟨hx,h⟩ => ⟨hx,(show l j x ≤ b j from (hP ▸ hx) j).antisymm
      (hc ▸ h z (hP ▸ hz.1))⟩⟩

#print axioms polytope_facets_cone_cover
#print axioms facet_halfspace_unique
#print axioms exists_finite_facet_presentation
end KiwiLean.Wave1_1
