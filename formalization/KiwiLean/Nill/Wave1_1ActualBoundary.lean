import KiwiLean.Nill.Wave1_1FacetLatticeCount
import KiwiLean.Nill.Wave1_1WidthBoundary

open Set MeasureTheory
open scoped ENNReal Pointwise
namespace KiwiLean.Wave1_1

/-- Lattice facet volumes, witnessed in integer coordinates compatible
with every dilation count, are bounded by ambient volume over width. -/
theorem actual_lattice_boundary_charts {d : ℕ} {J : Type*} [Fintype J] [Nonempty J]
    (v : J → Fin (d+1) → ℝ) (hZ : ∀ j i, ∃ k : ℤ, v j i = k)
    (hspan : vectorSpan ℝ (convexHull ℝ (range v)) = ⊤)
    (hdet : ∃ s, (KiwiLean.Wave1_1MaxSimplex.vertexMatrix
      (liftHom (d+1) ∘ v) s).det ≠ 0)
    (w : ℝ) (hw : 0 < w)
    (hwidth : ∀ l : (Fin (d+1) → ℝ) →ₗ[ℝ] ℝ,
      (∃ u : (Fin (d+1) → ℤ) →ₗ[ℤ] ℤ, Function.Surjective u ∧
        ∀ x : Fin (d+1) → ℤ, l (fun j => (x j:ℝ)) = (u x:ℝ)) →
      ∃ x ∈ convexHull ℝ (range v), ∃ y ∈ convexHull ℝ (range v), w ≤ l x-l y) :
    ∃ (I : Type) (_ : Fintype I) (l : I → (Fin (d+1) → ℝ) →ₗ[ℝ] ℝ) (b : I → ℝ)
      (e : I → (Fin (d+1) → ℝ) ≃ₗ[ℝ] ℝ × (Fin d → ℝ)),
      halfspacePolyhedron l b = convexHull ℝ (range v) ∧
      (∀ i, (volumeSupportedFacet l b i).Nonempty ∧
        Module.finrank ℝ (vectorSpan ℝ (volumeSupportedFacet l b i)) + 1 = d+1) ∧
      Function.Injective (volumeSupportedFacet l b) ∧
      (∀ F ∈ facetFamily (convexHull ℝ (range v)), ∃ i, volumeSupportedFacet l b i = F) ∧
      (∀ i x, (e i x).1 = -(l i x)) ∧
      (∀ i, ∃ eZ : (Fin (d+1) → ℤ) ≃ₗ[ℤ] ℤ × (Fin d → ℤ),
        ∀ x : Fin (d+1) → ℤ, e i (fun j => (x j:ℝ)) =
          (((eZ x).1:ℝ),fun j => ((eZ x).2 j:ℝ))) ∧
      (∀ i n, integerPiCount (d+1) (volumeSupportedFacet l b i) n =
        integerPiCount d (Prod.snd '' (e i '' volumeSupportedFacet l b i)) n) ∧
      (∑ i, volume (Prod.snd '' (e i '' volumeSupportedFacet l b i))) ≤
        ENNReal.ofReal (2*(d+1)*(d+2)/w) * volume (convexHull ℝ (range v)) := by
  classical
  obtain ⟨I,_,l,b,u,hP,hF,hDistinct,hAll,hu,hcompat⟩ :=
    lattice_hull_integral_facet_presentation v hZ hspan
  have hk : IsCompact (halfspacePolyhedron l b) := hP ▸ (finite_range v).isCompact_convexHull ℝ
  obtain ⟨c,hc,hCenter⟩ := exists_width_height_center v hdet
  let r := w/(2*((d:ℝ)+2))
  have hr : 0 < r := by dsimp [r]; positivity
  have hheight (i : I) : r ≤ b i-l i c := by
    obtain ⟨x,hx,y,hy,hwxy⟩ := hwidth (l i) ⟨u i,hu i,hcompat i⟩
    have H := hCenter (l i) (b i)
      (fun z => (hP ▸ subset_convexHull ℝ _ ⟨z,rfl⟩ :
        v z ∈ halfspacePolyhedron l b) i) x hx y hy
    dsimp [r]
    apply (div_le_iff₀ (by positivity)).mpr
    push_cast at H
    nlinarith
  have hlt (i : I) : l i c < b i := by linarith [hheight i]
  have hn : ∃ x ∈ halfspacePolyhedron l b, x ≠ c := by
    have h' : (halfspacePolyhedron l b).Nonempty := hP ▸ (range_nonempty v).mono (subset_convexHull ℝ _)
    by_contra! H
    have he : halfspacePolyhedron l b = {c} := by
      ext x
      exact ⟨H x,fun hx => by
        obtain ⟨y,hy⟩ := h'
        exact ((H y hy).trans hx.symm) ▸ hy⟩
    rw [← hP,he,vectorSpan_singleton] at hspan
    have H := congrArg (fun W : Submodule ℝ (Fin (d+1) → ℝ) => Module.finrank ℝ W) hspan
    simp at H
  have hU (i : I) : Function.Surjective (-u i) := fun t => by
    obtain ⟨z,hz⟩ := hu i (-t)
    exact ⟨z,by simp [hz]⟩
  choose eZ e hμ hfst hcast using fun i =>
    exists_integral_height_chart_for_real_form (-u i) (hU i) (-l i)
      (fun x => by simp [hcompat])
  refine ⟨I,inferInstance,l,b,e,hP,hF,hDistinct,hAll,hfst,fun i => ⟨eZ i,hcast i⟩,?_,?_⟩
  · intro i n
    have hb : ∃ k : ℤ, -(b i) = (k:ℝ) := by
      have he : volumeSupportedFacet l b i = convexHull ℝ (range v ∩ {x | l i x=b i}) := by
        change halfspacePolyhedron l b ∩ {x | l i x=b i} = _
        rw [hP]
        exact (convexHull_exposed_eq (range v) (l i) (b i)
          (by rintro _ ⟨j,rfl⟩; exact (hP ▸ subset_convexHull ℝ _ ⟨j,rfl⟩ :
            v j ∈ halfspacePolyhedron l b) i)).symm
      have hne : (range v ∩ {x | l i x=b i}).Nonempty := by
        by_contra! H
        rw [H,convexHull_empty] at he
        exact not_nonempty_empty (he ▸ (hF i).1)
      obtain ⟨x,⟨j,rfl⟩,hx⟩ := hne
      choose z hz using hZ j
      refine ⟨-(u i z),?_⟩
      have a : v j = fun i => (z i:ℝ) := funext hz
      change l i (v j) = b i at hx
      rw [← hx,a,hcompat,Int.cast_neg]
    obtain ⟨k,hk⟩ := hb
    exact facet_chart_preserves_counts (eZ i) (e i) (hcast i) _ k
      (fun x hx => by rw [hfst]; change -(l i x) = _; rw [hx.2,hk]) n
  · let V : I → ℝ≥0∞ := fun i => volume (Prod.snd '' (e i '' volumeSupportedFacet l b i))
    have hCone (i : I) : volume (facetCone l b c i) =
        ENNReal.ofReal ((b i-l i c)/(d+1))*V i :=
      facetCone_volume_for_chart hk (hF i).1 (hlt i) (e i) (hμ i) (by simpa using hfst i)
    have hSum : ENNReal.ofReal (r/(d+1)) * (∑ i,V i) ≤ volume (halfspacePolyhedron l b) := by
      rw [Finset.mul_sum,polyhedron_volume_eq_sum_of_distinct_facets volume hk hlt hn hDistinct]
      apply Finset.sum_le_sum
      intro i _
      rw [hCone i]
      exact mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right (hheight i) (by positivity))) bot_le
    have hFactor : ((d:ℝ)+1)/r = 2*(d+1)*(d+2)/w := by
      dsimp [r]; have h : (d:ℝ)+2 ≠ 0 := by positivity
      field_simp
    change (∑ i,V i) ≤ _
    rw [← hP,← hFactor]
    calc
      _ = ENNReal.ofReal ((d+1)/r) * (ENNReal.ofReal (r/(d+1)) * (∑ i,V i)) := by
        rw [← mul_assoc,← ENNReal.ofReal_mul (by positivity : 0 ≤ ((d:ℝ)+1)/r)]
        have he : ((d:ℝ)+1)/r * (r/((d:ℝ)+1)) = 1 := by
          have hdp : (d:ℝ)+1 ≠ 0 := by positivity
          field_simp
        rw [he,ENNReal.ofReal_one,one_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_left hSum bot_le

#print axioms actual_lattice_boundary_charts
end KiwiLean.Wave1_1
