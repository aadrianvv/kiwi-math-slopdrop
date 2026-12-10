import KiwiLean.Nill.Wave1_1AffineSubfaceTransport

open Set
open scoped Pointwise
namespace KiwiLean.Wave1_1

/-- A simultaneous affine chart for a lattice hull and all its subfaces. -/
structure StandardFaceChart {E : Type*} [AddCommGroup E] [Module ℝ E]
    {K : Type*} (A : Module.Basis K ℝ E) (F : Set E) (d : ℕ) where
  V : Finset (Fin d → ℝ)
  nonempty : V.Nonempty
  verticesIntegral : ∀ q ∈ V, ∀ i, ∃ k : ℤ, q i = k
  fullSpan : vectorSpan ℝ (convexHull ℝ (V : Set (Fin d → ℝ))) = ⊤
  lift : (Fin d → ℝ) →ᵃ[ℝ] E
  inj : Function.Injective lift.linear
  onto : lift '' convexHull ℝ (V : Set (Fin d → ℝ)) = F
  integral : ∀ q, lift q ∈ Submodule.span ℤ (range A) ↔ ∀ i, ∃ k : ℤ, q i = k
  counts : ∀ S : Set (Fin d → ℝ), ∀ n,
    integerPiCount d S n = Nat.card {x : Submodule.span ℤ (range A) //
      (x:E) ∈ (n:ℝ) • (lift '' S)}

theorem exists_standard_chart_for_hull
    {E I J : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [Finite I] [Fintype J] [Nonempty J] (A : Module.Basis I ℝ E) (v : J → E)
    (hA : ∀ j, v j ∈ Submodule.span ℤ (range A)) :
    Nonempty (StandardFaceChart A (convexHull ℝ (range v)) (Module.finrank ℝ (vectorSpan ℝ (range v)))) := by
  classical
  let a := Classical.choice (inferInstance : Nonempty J)
  let W := faceDirection v a
  let u := faceShift v a
  have hd : W = vectorSpan ℝ (range v) := by
    rw [vectorSpan_range_eq_span_range_vsub_right ℝ v a]
    rfl
  rw [← hd]
  have hu0 : u a = 0 := by ext; change v a - v a = 0; exact sub_self _
  have hu : vectorSpan ℝ (range u) = ⊤ := by
    rw [vectorSpan_range_eq_span_range_vsub_right ℝ u a]
    simp only [vsub_eq_sub,hu0,sub_zero]
    apply (Submodule.map_injective_of_injective W.subtype_injective)
    rw [Submodule.map_span,Submodule.map_subtype_top]
    have he : W.subtype '' range u = range (fun i => v i-v a) := by
      ext x
      exact ⟨by rintro ⟨_,⟨i,rfl⟩,rfl⟩; exact ⟨i,rfl⟩,
        by rintro ⟨i,rfl⟩; exact ⟨u i,⟨i,rfl⟩,rfl⟩⟩
    rw [he]
    rfl
  obtain ⟨B,hB⟩ := face_lattice_basis A v a hA
  let π := B.equivFun
  let T : W →ᵃ[ℝ] E := W.subtype.toAffineMap + AffineMap.const ℝ W (v a)
  let R : (Fin (Module.finrank ℝ W) → ℝ) →ᵃ[ℝ] E := T.comp π.symm.toLinearMap.toAffineMap
  let S := Finset.univ.image (π ∘ u)
  have hS : (S : Set (Fin (Module.finrank ℝ W) → ℝ)) = π '' range u := by
    rw [Finset.coe_image,Finset.coe_univ,image_univ,range_comp]
  have hH : convexHull ℝ (S : Set (Fin (Module.finrank ℝ W) → ℝ)) =
      π '' convexHull ℝ (range u) := by
    rw [hS]
    exact (π.toLinearMap.image_convexHull (range u)).symm
  have hT : T '' convexHull ℝ (range u) = convexHull ℝ (range v) := by
    rw [T.image_convexHull,← range_comp]
    congr 2
    funext i
    change v i - v a + v a = v i
    exact sub_add_cancel _ _
  have hInj : Function.Injective R.linear := by
    simpa [R,T,LinearMap.comp_apply,Function.comp_def] using W.subtype_injective.comp π.symm.injective
  refine ⟨⟨S,Finset.univ_nonempty.image _,?_,?_,R,hInj,?_,?_,?_⟩⟩
  · intro q hq i
    obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hq
    have hj : u j ∈ Submodule.span ℤ (range B) := by
      rw [hB]
      change v j - v a + v a ∈ Submodule.span ℤ (range A)
      simpa only [sub_add_cancel] using hA j
    obtain ⟨z,hz⟩ := (B.mem_span_iff_repr_mem ℤ _).mp hj i
    exact ⟨z,by change B.repr (u j) i = _; simpa [algebraMap_int_eq] using hz.symm⟩
  · rw [hS,← direction_affineSpan,affineSpan_convexHull,direction_affineSpan]
    have H := AffineMap.map_vectorSpan π.toLinearMap.toAffineMap (s := range u)
    change (vectorSpan ℝ (range u)).map π.toLinearMap = vectorSpan ℝ (π '' range u) at H
    rw [← H,hu,Submodule.map_top,LinearEquiv.range]
  · rw [hH,Set.image_image,← hT]
    congr 1
    funext x
    change T (π.symm (π x)) = T x
    rw [LinearEquiv.symm_apply_apply]
  · intro q
    change (π.symm q:E) + v a ∈ Submodule.span ℤ (range A) ↔ _
    rw [← hB,(B.mem_span_iff_repr_mem ℤ (π.symm q))]
    have H : π (π.symm q) = q := π.apply_symm_apply q
    constructor
    · intro h i
      obtain ⟨k,hk⟩ := h i
      change (algebraMap ℤ ℝ) k = π (π.symm q) i at hk
      rw [H] at hk
      exact ⟨k,by simpa [algebraMap_int_eq] using hk.symm⟩
    · intro h i
      obtain ⟨k,hk⟩ := h i
      refine ⟨k,?_⟩
      change (algebraMap ℤ ℝ) k = π (π.symm q) i
      rw [H]
      simpa [algebraMap_int_eq] using hk.symm
  · intro U n
    have hU : π '' (π.symm '' U) = U := by rw [Set.image_image]; simp
    have hR : R '' U = T '' (π.symm '' U) := by rw [Set.image_image]; rfl
    rw [hR,← affine_intrinsic_chart_counts W (v a) A B (hA a) hB,
      ← coordinates_preserve_pi_count B,hU]

#print axioms exists_standard_chart_for_hull
end KiwiLean.Wave1_1
