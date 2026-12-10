import KiwiLean.Nill.Wave1_1FacetIntegral
import KiwiLean.Nill.Wave1_1WidthBoundary

open Set MeasureTheory
namespace KiwiLean.Wave1_1

theorem standard_lattice_mem_iff {I : Type*} [Fintype I] (x : I → ℝ) :
    x ∈ Submodule.span ℤ (range (Pi.basisFun ℝ I)) ↔ ∀ i, ∃ z : ℤ, x i = z := by
  rw [(Pi.basisFun ℝ I).mem_span_iff_repr_mem ℤ x]
  constructor
  · intro H i
    obtain ⟨z,hz⟩ := H i
    exact ⟨z,by simpa [algebraMap_int_eq] using hz.symm⟩
  · intro H i
    obtain ⟨z,hz⟩ := H i
    exact ⟨z,by simpa [algebraMap_int_eq] using hz.symm⟩

/-- A real functional integral on the standard lattice is the extension
of an integer linear form, surjective if the real form is primitive. -/
theorem integral_pi_form {I : Type*} [Fintype I] (g : (I → ℝ) →ₗ[ℝ] ℝ)
    (hInt : ∀ x ∈ Submodule.span ℤ (range (Pi.basisFun ℝ I)), ∃ k : ℤ, g x = k)
    (hOnto : ∀ k : ℤ, ∃ x ∈ Submodule.span ℤ (range (Pi.basisFun ℝ I)), g x = k) :
    ∃ u : (I → ℤ) →ₗ[ℤ] ℤ, Function.Surjective u ∧
      ∀ x : I → ℤ, g (fun i => (x i:ℝ)) = (u x:ℝ) := by
  classical
  let R : (I → ℤ) →ₗ[ℤ] (I → ℝ) :=
    { toFun := fun x i => (x i:ℝ)
      map_add' := fun x y => by ext i; simp
      map_smul' := fun a x => by ext i; simp [zsmul_eq_mul] }
  have hR (x : I → ℤ) : ∃ k : ℤ, g (R x) = k :=
    hInt _ ((standard_lattice_mem_iff _).mpr (fun i => ⟨x i,rfl⟩))
  let U (x : I → ℤ) : ℤ := (hR x).choose
  have hU (x : I → ℤ) : g (R x) = (U x:ℝ) := (hR x).choose_spec
  let u : (I → ℤ) →ₗ[ℤ] ℤ :=
    { toFun := U
      map_add' := fun x y => by
        apply Int.cast_injective (α := ℝ)
        push_cast
        rw [← hU,← hU,← hU,map_add,map_add]
      map_smul' := fun k x => by
        apply Int.cast_injective (α := ℝ)
        push_cast
        rw [← hU,map_smul,map_zsmul,hU]
        change k • (U x:ℝ) = ((k • U x : ℤ):ℝ)
        simp [zsmul_eq_mul] }
  refine ⟨u,?_,hU⟩
  intro k
  obtain ⟨x,hx,hkx⟩ := hOnto k
  choose p hp using (standard_lattice_mem_iff _).mp hx
  have he : R p = x := by funext i; exact (hp i).symm
  refine ⟨p,Int.cast_injective (α := ℝ) ?_⟩
  change (U p:ℝ) = k
  rw [← hU,he,hkx]

/-- Every full-dimensional standard lattice hull has a finite irredundant
presentation by primitive integer facet inequalities. -/
theorem lattice_hull_integral_facet_presentation {m : ℕ} {J : Type*} [Fintype J] [Nonempty J]
    (v : J → Fin m → ℝ) (hZ : ∀ j i, ∃ k : ℤ, v j i = k)
    (hspan : vectorSpan ℝ (convexHull ℝ (range v)) = ⊤) :
    ∃ (I : Type) (_ : Fintype I) (l : I → (Fin m → ℝ) →ₗ[ℝ] ℝ) (b : I → ℝ)
      (u : I → (Fin m → ℤ) →ₗ[ℤ] ℤ),
      halfspacePolyhedron l b = convexHull ℝ (range v) ∧
      (∀ i, (volumeSupportedFacet l b i).Nonempty ∧
        Module.finrank ℝ (vectorSpan ℝ (volumeSupportedFacet l b i)) + 1 = m) ∧
      Function.Injective (volumeSupportedFacet l b) ∧
      (∀ F ∈ facetFamily (convexHull ℝ (range v)), ∃ i, volumeSupportedFacet l b i = F) ∧
      (∀ i, Function.Surjective (u i)) ∧
      ∀ i (x : Fin m → ℤ), l i (fun k => (x k:ℝ)) = (u i x:ℝ) := by
  classical
  obtain ⟨I,_,l,b,hP,hF,hDistinct,hAll⟩ := exists_distinct_finite_facet_presentation v hspan
  have Hi (i : I) : ∃ (g : (Fin m → ℝ) →ₗ[ℝ] ℝ) (q : ℝ) (u : (Fin m → ℤ) →ₗ[ℤ] ℤ),
      0 < q ∧ g = q • l i ∧ Function.Surjective u ∧
      ∀ x : Fin m → ℤ, g (fun k => (x k:ℝ)) = (u x:ℝ) := by
    have hF' : supportedFacet l b i = convexHull ℝ (range v) ∩ {x | l i x = b i} := by rw [hP]; rfl
    obtain ⟨g,q,hq,he,hInt,hOnto⟩ := primitive_support_of_lattice_facet (Pi.basisFun ℝ (Fin m))
      v (fun j => (standard_lattice_mem_iff _).mpr (hZ j)) (l i) (b i)
      (fun x hx => (hP ▸ hx) i) (hF' ▸ (hF i).1) (hF' ▸ (hF i).2) hspan
    obtain ⟨u,hU,hUE⟩ := integral_pi_form g hInt hOnto
    exact ⟨g,q,u,hq,he,hU,hUE⟩
  choose g q u hq hg hu hUE using Hi
  let d (i : I) := q i * b i
  have hNew : halfspacePolyhedron g d = halfspacePolytope l b := by
    ext x
    change (∀ i, g i x ≤ q i * b i) ↔ ∀ i, l i x ≤ b i
    simp only [hg,LinearMap.smul_apply,smul_eq_mul,mul_le_mul_iff_right₀ (hq _)]
  have hNewFace (i : I) : volumeSupportedFacet g d i = supportedFacet l b i := by
    ext x
    change (x ∈ halfspacePolyhedron g d ∧ g i x = q i * b i) ↔
      x ∈ halfspacePolytope l b ∧ l i x = b i
    rw [hNew,hg,LinearMap.smul_apply,smul_eq_mul,mul_right_inj' (hq i).ne']
  refine ⟨I,inferInstance,g,d,u,hNew.trans hP.symm,?_,?_,?_,hu,hUE⟩
  · intro i
    rw [hNewFace]
    exact ⟨(hF i).1,by simpa [Module.finrank_pi_fintype] using (hF i).2⟩
  · intro i j he
    rw [hNewFace,hNewFace] at he
    exact hDistinct he
  · intro F hF
    obtain ⟨i,hi⟩ := hAll F hF
    exact ⟨i,(hNewFace i).trans hi⟩

#print axioms lattice_hull_integral_facet_presentation
end KiwiLean.Wave1_1
