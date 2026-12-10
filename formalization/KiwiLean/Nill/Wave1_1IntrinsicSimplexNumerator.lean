import KiwiLean.Nill.Wave1_1SimplexNumerator
import KiwiLean.Nill.Wave1_1FaceLattice

open Set
open Polynomial
open scoped Pointwise PowerSeries Polynomial
namespace KiwiLean.Wave1_1

/-- The ordinary lattice-point numerator of an arbitrary nonempty lattice
simplex, including simplices in lower-dimensional affine subspaces. -/
theorem intrinsic_simplex_series_numerator {E I K : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [Fintype I]
    [Nonempty I] [Finite K] (v : I → E) (A : Module.Basis K ℝ E)
    (hv : AffineIndependent ℝ v)
    (hA : ∀ i, v i ∈ Submodule.span ℤ (range A)) :
    ∃ P : ℝ[X], P.natDegree < Fintype.card I ∧
      (P : ℝ⟦X⟧) = PowerSeries.mk (fun n =>
        (Nat.card {x : Submodule.span ℤ (range A) //
          (x:E) ∈ (n:ℝ) • convexHull ℝ (range v)} : ℝ)) *
        ((1 - PowerSeries.X)^(Fintype.card I)) := by
  classical
  let a := Classical.choice (inferInstance : Nonempty I)
  let W := faceDirection v a
  let T : W →ᵃ[ℝ] E := W.subtype.toAffineMap + AffineMap.const ℝ W (v a)
  let u := faceShift v a
  have hu : (T : W → E) ∘ u = v := by
    funext i
    change v i - v a + v a = v i
    exact sub_add_cancel _ _
  have huv : AffineIndependent ℝ u := AffineIndependent.of_comp T (hu.symm ▸ hv)
  have hdirection : W = vectorSpan ℝ (range v) := by
    rw [vectorSpan_range_eq_span_range_vsub_right ℝ v a]
    rfl
  have hc : Fintype.card I = Module.finrank ℝ W + 1 := by
    rw [hdirection,hv.finrank_vectorSpan_add_one]
  obtain ⟨B,hBu,hBcnt⟩ := face_lattice_counts A v a hA
  obtain ⟨P,hP,he⟩ := lattice_simplex_series_numerator u B huv hc hBu
  refine ⟨P,hP,he.trans ?_⟩
  congr 1
  congr 1
  funext n
  rw [hBcnt n]

#print axioms intrinsic_simplex_series_numerator
end KiwiLean.Wave1_1
