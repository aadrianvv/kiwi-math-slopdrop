import KiwiLean.Nill.Wave1_1EhrhartNumerator
import KiwiLean.Nill.Wave1_1FaceLattice

open Set Polynomial
open scoped Pointwise PowerSeries Polynomial
namespace KiwiLean.Wave1_1

/-- The exact ordinary Ehrhart numerator bound for a finite lattice hull,
in its intrinsic dimension, without a full-dimensionality premise. -/
theorem intrinsic_polytope_series_numerator {E I K : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [LinearOrder I] [Fintype I] [Nonempty I] [Finite K]
    (v : I → E) (A : Module.Basis K ℝ E) (hv : Function.Injective v)
    (hA : ∀ i, v i ∈ Submodule.span ℤ (range A)) :
    ∃ P : ℝ[X], P.natDegree ≤ Module.finrank ℝ (vectorSpan ℝ (range v)) ∧
      (P : ℝ⟦X⟧) = countSeries A (convexHull ℝ (range v)) *
        (1 - PowerSeries.X)^(Module.finrank ℝ (vectorSpan ℝ (range v)) + 1) := by
  classical
  let a := Classical.choice (inferInstance : Nonempty I)
  let W := faceDirection v a
  let u := faceShift v a
  have huinj : Function.Injective u := fun i j H => hv
    (sub_left_inj.mp (congrArg (fun x : W => x.val) H))
  have hu0 : u a = 0 := by ext; change v a - v a = 0; exact sub_self _
  have hspan : vectorSpan ℝ (range u) = ⊤ := by
    rw [vectorSpan_range_eq_span_range_vsub_right ℝ u a]
    simp only [vsub_eq_sub,hu0,sub_zero]
    apply (Submodule.map_injective_of_injective W.subtype_injective)
    rw [Submodule.map_span,Submodule.map_subtype_top]
    have he : W.subtype '' range u = range (fun i => v i - v a) := by
      ext x
      exact ⟨by rintro ⟨_,⟨i,rfl⟩,rfl⟩; exact ⟨i,rfl⟩,
        by rintro ⟨i,rfl⟩; exact ⟨u i,⟨i,rfl⟩,rfl⟩⟩
    rw [he]
    rfl
  have hspanHull : vectorSpan ℝ (vertexHull u Finset.univ) = ⊤ := by
    rw [vertexHull,Finset.coe_univ,image_univ]
    apply eq_top_iff.mpr
    rw [← hspan]
    exact vectorSpan_mono ℝ (subset_convexHull ℝ _)
  have hd : faceDirection v a = vectorSpan ℝ (range v) := by
    rw [vectorSpan_range_eq_span_range_vsub_right ℝ v a]
    rfl
  obtain ⟨B,hB,hCnt⟩ := face_lattice_counts A v a hA
  obtain ⟨P,hP,hE⟩ := lattice_polytope_series_numerator u huinj Finset.univ Finset.univ_nonempty
    B (fun i _ => hB i) hspanHull
  have he : countSeries B (vertexHull u Finset.univ) = countSeries A (convexHull ℝ (range v)) := by
    rw [vertexHull,Finset.coe_univ,image_univ]
    ext n
    simp only [countSeries,PowerSeries.coeff_mk]
    exact_mod_cast hCnt n
  rw [he,hd] at hE
  exact ⟨P,hd ▸ hP,hE⟩

#print axioms intrinsic_polytope_series_numerator
end KiwiLean.Wave1_1
