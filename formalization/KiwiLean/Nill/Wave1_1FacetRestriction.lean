import KiwiLean.Nill.Wave1_1HalfspacePresentation
import KiwiLean.Nill.Wave1_1FaceGrading
import Mathlib.Analysis.Convex.Combination

open Set
namespace KiwiLean.Wave1_1

/-- An equal-weight barycenter of a finite nonempty generating family
can saturate a supporting inequality only if every generator does. -/
theorem exists_support_detecting_point {E I : Type*}
    [AddCommGroup E] [Module ℝ E] [Fintype I] [Nonempty I] (v : I → E) :
    ∃ y ∈ convexHull ℝ (range v),
      ∀ (f : E →ₗ[ℝ] ℝ) (c : ℝ), (∀ x ∈ convexHull ℝ (range v), f x ≤ c) →
        f y = c → ∀ x ∈ convexHull ℝ (range v), f x = c := by
  classical
  let n : ℝ := Fintype.card I
  have hn : 0 < n := by change 0 < (Fintype.card I : ℝ); exact_mod_cast (Fintype.card_pos : 0 < Fintype.card I)
  let w : I → ℝ := fun _ => n⁻¹
  have hw (i : I) : 0 < w i := inv_pos.mpr hn
  have h1 : ∑ i, w i = 1 := by
    simp only [w,Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
    exact mul_inv_cancel₀ hn.ne'
  let y := ∑ i, w i • v i
  have hy : y ∈ convexHull ℝ (range v) :=
    mem_convexHull_of_exists_fintype w v (fun i => (hw i).le) h1 (fun i => ⟨i,rfl⟩) rfl
  refine ⟨y,hy,fun f c hb hfy => ?_⟩
  have hsum : ∑ i, w i * (c-f (v i)) = 0 := by
    dsimp [y] at hfy
    simp only [map_sum,map_smul,smul_eq_mul] at hfy
    simp_rw [mul_sub]
    rw [Finset.sum_sub_distrib,← Finset.sum_mul,h1,one_mul,hfy,sub_self]
  have hall (i : I) : f (v i) = c := by
    have H := (Finset.sum_eq_zero_iff_of_nonneg
      (fun j _ => mul_nonneg (hw j).le (sub_nonneg.mpr
        (hb _ (subset_convexHull ℝ _ ⟨j,rfl⟩))))).mp hsum i (Finset.mem_univ _)
    exact (sub_eq_zero.mp ((mul_eq_zero.mp H).resolve_left (hw i).ne')).symm
  exact convexHull_min (by rintro _ ⟨i,rfl⟩; exact hall i) (convex_hyperplane f.isLinear _)

/-- Any nonempty exposed subface excluding the apex lies in an ambient
supporting section that also excludes the apex. -/
theorem exists_ambient_support_containing_subface {E I : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [Fintype I]
    (l : I → E →ₗ[ℝ] ℝ) (b : I → ℝ) {D G : Set E}
    (hbounded : ∃ R : ℝ, ∀ y ∈ halfspacePolytope l b, ‖y‖ ≤ R)
    (f : E →ₗ[ℝ] ℝ) (c : ℝ)
    (hD : D = halfspacePolytope l b ∩ {x | f x = c})
    (hG : IsExposed ℝ D G) {y z : E} (hy : y ∈ G) (hz : z ∈ D) (hzG : z ∉ G)
    (hdetect : ∀ i, l i y = b i → ∀ x ∈ G, l i x = b i) :
    ∃ i, l i z < b i ∧ G ⊆ supportedFacet l b i := by
  classical
  obtain ⟨g,d,hg,hGe⟩ := exposed_normal_form hG ⟨y,hy⟩
  have hyD := hG.subset hy
  have hyG : g y = d := (hGe ▸ hy).2
  have hgz : g z < d := lt_of_le_of_ne (hg z hz) (fun hh => hzG (hGe ▸ ⟨hz,hh⟩))
  have hzD : z ∈ halfspacePolytope l b ∩ {x | f x = c} := hD ▸ hz
  have hyD' : y ∈ halfspacePolytope l b ∩ {x | f x = c} := hD ▸ hyD
  have hyz : y ≠ z := fun h => hzG (h ▸ hy)
  obtain ⟨i,t,ht,hstrict,hpoint⟩ := finite_halfspace_ray_exit l b hbounded hzD.1 hyD'.1 hyz
  let w := z + t • (y-z)
  have hwD : w ∈ D := by
    rw [hD]
    refine ⟨hpoint.1,?_⟩
    change f (z+t • (y-z)) = c
    rw [map_add,map_smul,map_sub,hzD.2,hyD'.2,sub_self,smul_zero,add_zero]
  have ht1 : t = 1 := by
    have hwg := hg w hwD
    change g (z+t • (y-z)) ≤ d at hwg
    rw [map_add,map_smul,map_sub,smul_eq_mul,hyG] at hwg
    have H : t*(d-g z) ≤ 1*(d-g z) := by linarith
    exact (le_of_mul_le_mul_right H (sub_pos.mpr hgz)).antisymm ht
  have hyi : l i y = b i := by
    have hw : w = y := by dsimp [w]; rw [ht1,one_smul,add_comm,sub_add_cancel]
    exact hw ▸ hpoint.2
  refine ⟨i,hstrict,fun x hx => ?_⟩
  have hs (u : E) (hu : u ∈ G) : u ∈ halfspacePolytope l b :=
    (hD ▸ (hG.subset hu) : u ∈ halfspacePolytope l b ∩ {x | f x = c}).1
  exact ⟨hs _ hx,hdetect i hyi x hx⟩

/-- Restricting an ambient finite halfspace presentation to an exposed face
supplies each facet of that face by restriction of an active inequality. -/
theorem supporting_facet_of_face_is_restriction {E I : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [Fintype I]
    (l : I → E →ₗ[ℝ] ℝ) (b : I → ℝ) {D G : Set E}
    (hbounded : ∃ R : ℝ, ∀ y ∈ halfspacePolytope l b, ‖y‖ ≤ R)
    (f : E →ₗ[ℝ] ℝ) (c : ℝ)
    (hD : D = halfspacePolytope l b ∩ {x | f x = c})
    (hG : IsExposed ℝ D G) (hn : G.Nonempty) (hne : G ≠ D)
    (hrank : Module.finrank ℝ (vectorSpan ℝ G) + 1 = Module.finrank ℝ (vectorSpan ℝ D))
    {y : E} (hy : y ∈ G)
    (hdetect : ∀ (u : E →ₗ[ℝ] ℝ) (d : ℝ), (∀ x ∈ G, u x ≤ d) →
      u y = d → ∀ x ∈ G, u x = d) :
    ∃ i, G = D ∩ {x | l i x = b i} := by
  classical
  obtain ⟨z,hz,hzG⟩ : ∃ z ∈ D, z ∉ G := by
    by_contra! H
    exact hne (hG.subset.antisymm H)
  obtain ⟨i,hstrict,hi⟩ := exists_ambient_support_containing_subface l b hbounded f c hD hG hy hz hzG
    (fun i eq => hdetect (l i) (b i) (fun x hx =>
      (hD ▸ (hG.subset hx) : x ∈ halfspacePolytope l b ∩ {x | f x = c}).1 i) eq)
  have hyD := hG.subset hy
  have hyi : l i y = b i := (hi hy).2
  let H := D ∩ {x | l i x = b i}
  have hDH (u : E) (hu : u ∈ D) : l i u ≤ b i := (hD ▸ hu).1 i
  have hGH : G ⊆ H := by
    intro x hx
    exact ⟨hG.subset hx,hdetect (l i) (b i) (fun u hu => hDH u (hG.subset hu)) hyi x hx⟩
  have hHD : IsExposed ℝ D H := by
    intro _
    refine ⟨(l i).toContinuousLinearMap,?_⟩
    ext x
    change (x ∈ D ∧ l i x = b i) ↔ x ∈ D ∧ ∀ u ∈ D, l i u ≤ l i x
    exact ⟨fun ⟨hx,he⟩ => ⟨hx,fun u hu => (hDH u hu).trans_eq he.symm⟩,
      fun ⟨hx,hh⟩ => ⟨hx,(hDH x hx).antisymm (hyi ▸ hh y hyD)⟩⟩
  have hHDne : H ≠ D := fun eq => hstrict.ne ((eq ▸ hz : z ∈ H).2)
  have heq : G = H := by
    by_contra he
    have h1 := exposed_face_dimension_lt (hG.mono hHD.subset hGH) hn he
    have h2 := exposed_face_dimension_lt hHD (hn.mono hGH) hHDne
    omega
  exact ⟨i,heq⟩

theorem finite_generators_exposed_face {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {S F : Set E} (hS : S.Finite)
    (hF : IsExposed ℝ (convexHull ℝ S) F) (hn : F.Nonempty) :
    ∃ T : Set E, T.Finite ∧ T ⊆ S ∧ convexHull ℝ T = F := by
  obtain ⟨f,b,hf,he⟩ := exposed_normal_form hF hn
  refine ⟨S ∩ {x | f x = b},hS.inter_of_left _,inter_subset_left,?_⟩
  rw [he]
  exact convexHull_exposed_eq S f.toLinearMap b (fun x hx => hf x (subset_convexHull ℝ _ hx))

theorem support_detecting_point_of_exposed_subface {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {S D G : Set E} (hS : S.Finite)
    (hD : IsExposed ℝ (convexHull ℝ S) D)
    (hG : IsExposed ℝ D G) (hGn : G.Nonempty) :
    ∃ y ∈ G, ∀ (f : E →ₗ[ℝ] ℝ) (c : ℝ), (∀ x ∈ G, f x ≤ c) →
      f y = c → ∀ x ∈ G, f x = c := by
  classical
  obtain ⟨T,hT,_,he⟩ := finite_generators_exposed_face hS hD (hGn.mono hG.subset)
  obtain ⟨U,hU,_,hUe⟩ := finite_generators_exposed_face hT (he ▸ hG) hGn
  let : Fintype U := hU.fintype
  have hu : U.Nonempty := by
    by_contra! H
    rw [H,convexHull_empty] at hUe
    exact not_nonempty_empty (hUe ▸ hGn)
  have : Nonempty U := hu.to_subtype
  have hr : range (Subtype.val : U → E) = U := by simp
  simpa only [hr,hUe] using exists_support_detecting_point (Subtype.val : U → E)

theorem polytope_facet_of_face_is_ambient_facet {E I J : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [Fintype J]
    [Finite I] (v : I → E)
    (l : J → E →ₗ[ℝ] ℝ) (b : J → ℝ)
    (hrep : convexHull ℝ (range v) = halfspacePolytope l b) {D G : Set E}
    (hD : IsExposed ℝ (convexHull ℝ (range v)) D)
    (hG : IsExposed ℝ D G) (hn : G.Nonempty) (hne : G ≠ D)
    (hrank : Module.finrank ℝ (vectorSpan ℝ G) + 1 = Module.finrank ℝ (vectorSpan ℝ D)) :
    ∃ j, G = D ∩ supportedFacet l b j := by
  obtain ⟨y,hy,hd⟩ := support_detecting_point_of_exposed_subface (finite_range v) hD hG hn
  obtain ⟨f,c,_,hDe⟩ := exposed_normal_form hD (hn.mono hG.subset)
  have H : ∃ R : ℝ, ∀ y ∈ halfspacePolytope l b, ‖y‖ ≤ R :=
    hrep ▸ ((finite_range v).isCompact_convexHull ℝ).isBounded.exists_norm_le
  obtain ⟨j,hj⟩ := supporting_facet_of_face_is_restriction l b H f.toLinearMap c
    (hrep ▸ hDe) hG hn hne hrank hy hd
  refine ⟨j,?_⟩
  rw [hj]
  ext x
  have hd' : D ⊆ halfspacePolytope l b := hrep ▸ hD.subset
  exact ⟨fun ⟨hx,h⟩ => ⟨hx,⟨hd' hx,h⟩⟩,fun ⟨hx,h⟩ => ⟨hx,h.2⟩⟩

/-- Any nonempty exposed face is coned over its ambient restrictions, using
the same ambient inequalities at every depth. -/
theorem coning_exposed_sections {E I : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [Fintype I]
    (l : I → E →ₗ[ℝ] ℝ) (b : I → ℝ)
    (hbounded : ∃ R : ℝ, ∀ y ∈ halfspacePolytope l b, ‖y‖ ≤ R)
    (f : E →ₗ[ℝ] ℝ) (c : ℝ) {a : E} {D : Set E}
    (hD : D = halfspacePolytope l b ∩ {x | f x = c}) (ha : a ∈ D) :
    D = {a} ∪ ⋃ i : {i : I // l i a < b i}, coneAt a (D ∩ supportedFacet l b i) := by
  have ha' : a ∈ halfspacePolytope l b ∩ {x | f x = c} := hD ▸ ha
  have hP := coning_covers_halfspace_polytope l b hbounded ha'.1
  ext x
  by_cases hx : x = a
  · subst x; simp [ha]
  simp only [mem_union, mem_singleton_iff, hx, false_or, mem_iUnion]
  constructor
  · intro h
    have hx' : x ∈ halfspacePolytope l b ∩ {x | f x = c} := hD ▸ h
    have H : x ∈ {a} ∪ ⋃ i : {i // l i a < b i}, coneAt a (supportedFacet l b i) := hP ▸ hx'.1
    simp only [mem_union,mem_singleton_iff,hx,false_or,mem_iUnion] at H
    obtain ⟨i,hi⟩ := H
    have hi' : x ∈ coneAt a (supportedFacet l b i ∩ {x | f x = c}) := by
      rw [← coneAt_inter_support_contains f c ha'.2]
      exact ⟨hi,hx'.2⟩
    refine ⟨i,?_⟩
    have he : supportedFacet l b i ∩ {x | f x = c} = D ∩ supportedFacet l b i := by
      rw [hD]
      ext y
      exact ⟨fun ⟨hu,hv⟩ => ⟨⟨hu.1,hv⟩,hu⟩,fun ⟨hu,hv⟩ => ⟨hv,hu.2⟩⟩
    exact he ▸ hi'
  · rintro ⟨i,hi⟩
    rcases (nonapex_mem_cone hx).mp hi with ⟨y,hy,s,hs,he⟩
    have hp : x ∈ halfspacePolytope l b := by
      rw [hP]
      exact Or.inr (mem_iUnion.mpr ⟨i,(nonapex_mem_cone hx).mpr ⟨y,hy.2,s,hs,he⟩⟩)
    have hy' : y ∈ halfspacePolytope l b ∩ {x | f x = c} := hD ▸ hy.1
    have H := congrArg f he
    rw [map_sub,map_smul,map_sub,hy'.2,ha'.2,sub_self,smul_zero,sub_eq_zero] at H
    rw [hD]
    exact ⟨hp,H⟩

#print axioms coning_exposed_sections
#print axioms exists_ambient_support_containing_subface
#print axioms polytope_facet_of_face_is_ambient_facet
#print axioms exists_support_detecting_point
#print axioms supporting_facet_of_face_is_restriction
end KiwiLean.Wave1_1
