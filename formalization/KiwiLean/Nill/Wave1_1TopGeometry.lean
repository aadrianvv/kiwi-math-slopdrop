import KiwiLean.Nill.Wave1_1ProperCoeffBound
import Mathlib.Analysis.InnerProductSpace.Dual

open Set MeasureTheory
open scoped Pointwise InnerProductSpace
namespace KiwiLean.Wave1_1

variable {E J : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- Use the given lattice basis at the top, so the original width
bound is carried directly to all primitive facet normals. -/
theorem top_chart_of_width {d : ℕ} [Fintype J] [Nonempty J]
    (A : Module.Basis (Fin d) ℝ E) (v : J → E)
    (hv : ∀ j, v j ∈ Submodule.span ℤ (range A))
    (hs : vectorSpan ℝ (convexHull ℝ (range v)) = ⊤)
    (w : ℝ)
    (hw : ∀ u ∈ integerDual (Submodule.span ℤ (range A)).toAddSubgroup, u ≠ 0 →
      ∃ y ∈ convexHull ℝ (range v), ∃ z ∈ convexHull ℝ (range v), w ≤ ⟪u,y-z⟫_ℝ) :
    ∃ T : StandardFaceChart A (convexHull ℝ (range v)) d,
      ∀ l : (Fin d → ℝ) →ₗ[ℝ] ℝ,
        (∃ u : (Fin d → ℤ) →ₗ[ℤ] ℤ, Function.Surjective u ∧
          ∀ x : Fin d → ℤ, l (fun j => (x j:ℝ)) = (u x:ℝ)) →
        ∃ x ∈ convexHull ℝ (T.V : Set (Fin d → ℝ)),
          ∃ y ∈ convexHull ℝ (T.V : Set (Fin d → ℝ)), w ≤ l x-l y := by
  classical
  let R := A.equivFun
  let V := Finset.univ.image (R ∘ v)
  have hV : (V : Set (Fin d → ℝ)) = R '' range v := by
    rw [Finset.coe_image,Finset.coe_univ,image_univ,range_comp]
  have hP : convexHull ℝ (V : Set (Fin d → ℝ)) = R '' convexHull ℝ (range v) := by
    rw [hV]
    exact (R.toLinearMap.image_convexHull _).symm
  have hInt (x : E) : x ∈ Submodule.span ℤ (range A) ↔ ∀ i, ∃ k : ℤ, R x i = k := by
    rw [A.mem_span_iff_repr_mem ℤ]
    constructor
    · intro H i
      obtain ⟨k,hk⟩ := H i
      exact ⟨k,by simpa [R,algebraMap_int_eq] using hk.symm⟩
    · intro H i
      obtain ⟨k,hk⟩ := H i
      exact ⟨k,by simpa [R,algebraMap_int_eq] using hk.symm⟩
  let T : StandardFaceChart A (convexHull ℝ (range v)) d :=
    { V := V
      nonempty := Finset.univ_nonempty.image _
      verticesIntegral := by
        intro q hq
        obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hq
        exact (hInt _).mp (hv j)
      fullSpan := by
        rw [hP]
        have H := AffineMap.map_vectorSpan R.toLinearMap.toAffineMap (s := convexHull ℝ (range v))
        change (vectorSpan ℝ (convexHull ℝ (range v))).map R.toLinearMap =
          vectorSpan ℝ (R '' convexHull ℝ (range v)) at H
        rw [← H,hs,Submodule.map_top,LinearEquiv.range]
      lift := R.symm.toLinearMap.toAffineMap
      inj := R.symm.injective
      onto := by
        change R.symm '' convexHull ℝ (V : Set (Fin d → ℝ)) = _
        rw [hP,Set.image_image]
        simp
      integral := by
        intro q
        change R.symm q ∈ _ ↔ _
        rw [hInt,R.apply_symm_apply]
      counts := by
        intro U n
        have H := coordinates_preserve_pi_count A (R.symm '' U) n
        have he : R '' (R.symm '' U) = U := by rw [Set.image_image]; simp
        change integerPiCount d (R '' (R.symm '' U)) n = _ at H
        rwa [he] at H }
  refine ⟨T,?_⟩
  intro l H
  obtain ⟨u,hu,hue⟩ := H
  let f := (l.comp R.toLinearMap).toContinuousLinearMap
  let a := (InnerProductSpace.toDual ℝ E).symm f
  have ha (x : E) : ⟪a,x⟫_ℝ = l (R x) := InnerProductSpace.toDual_symm_apply
  have hLat : a ∈ integerDual (Submodule.span ℤ (range A)).toAddSubgroup := by
    intro x hx
    choose z hz using (hInt x).mp hx
    exact ⟨u z,by rw [ha,funext hz,hue]⟩
  have hn : a ≠ 0 := by
    intro hzero
    obtain ⟨z,hz⟩ := hu 1
    let x := R.symm (fun i => (z i:ℝ))
    have H := ha x
    rw [hzero,inner_zero_left,show R x = _ from R.apply_symm_apply _,hue,hz,Int.cast_one] at H
    exact zero_ne_one H
  obtain ⟨x,hx,y,hy,hxy⟩ := hw a hLat hn
  change ∃ x' ∈ convexHull ℝ (V : Set (Fin d → ℝ)), ∃ y' ∈ convexHull ℝ (V : Set (Fin d → ℝ)), w ≤ l x' - l y'
  rw [hP]
  refine ⟨R x,⟨x,hx,rfl⟩,R y,⟨y,hy,rfl⟩,?_⟩
  simpa only [inner_sub_right,ha,map_sub] using hxy

#print axioms top_chart_of_width
end KiwiLean.Wave1_1
