import KiwiLean.Nill.Wave1_1RealChart
import KiwiLean.Nill.Wave1_1Pyramid
import KiwiLean.Nill.Wave1_1FacetCones

open MeasureTheory Set
open scoped ENNReal Pointwise

noncomputable section
namespace KiwiLean.Wave1_1

variable {d : ℕ} {I : Type*}
variable {v : I → (Fin (d+1) → ℝ) →ₗ[ℝ] ℝ} {a : I → ℝ} {c : (Fin (d+1) → ℝ)}

private theorem convex_supportedFacet (i : I) : Convex ℝ (volumeSupportedFacet v a i) := by
  have he : volumeSupportedFacet v a i =
      (⋂ j, {x | v j x ≤ a j}) ∩ {x | v i x = a i} := by
    ext x; simp [volumeSupportedFacet,halfspacePolyhedron]
  rw [he]
  exact (convex_iInter fun j => convex_halfSpace_le (v j).isLinear (a j)).inter
    (convex_hyperplane (v i).isLinear (a i))

/-- Pyramid volume for a prescribed lattice height chart, so the
same coordinates can be used for lattice-point counting on the facet. -/
theorem facetCone_volume_for_chart {i : I}
    (hk : IsCompact (halfspacePolyhedron v a))
    (hf : (volumeSupportedFacet v a i).Nonempty) (hc : v i c < a i)
    (e : (Fin (d+1) → ℝ) ≃ₗ[ℝ] ℝ × (Fin d → ℝ)) (he : MeasurePreserving e)
    (hfst : ∀ x, (e x).1 = -(v i x)) :
    volume (facetCone v a c i) =
      ENNReal.ofReal ((a i-v i c)/(d+1)) *
        volume (Prod.snd '' (e '' volumeSupportedFacet v a i)) := by
  let g : (Fin (d+1) → ℝ) ≃ᵃ[ℝ] ℝ × (Fin d → ℝ) := e.toAffineEquiv.trans
    (AffineEquiv.constVAdd ℝ (ℝ × (Fin d → ℝ)) (a i,0))
  let F := volumeSupportedFacet v a i
  let B := Prod.snd '' (e '' F)
  have hc' : (g c).1 = a i-v i c := by
    change a i + (e c).1 = _
    rw [hfst]; rfl
  have hbase : g '' F = Prod.mk 0 '' B := by
    ext z
    constructor
    · rintro ⟨y,hy,rfl⟩
      refine ⟨(e y).2, ⟨e y,⟨y,hy,rfl⟩,rfl⟩, ?_⟩
      apply Prod.ext
      · change 0 = a i+(e y).1
        simp [hfst,hy.2]
      · change (e y).2 = 0+(e y).2
        simp
    · rintro ⟨_,⟨_,⟨y,hy,rfl⟩,rfl⟩,rfl⟩
      refine ⟨y,hy,?_⟩
      apply Prod.ext
      · change a i+(e y).1 = 0
        simp [hfst,hy.2]
      · change 0+(e y).2 = (e y).2
        simp
  have hFc : IsCompact F :=
    hk.inter_right (isClosed_eq (v i).continuous_of_finiteDimensional continuous_const)
  have hBc : IsCompact B :=
    (hFc.image e.toLinearMap.continuous_of_finiteDimensional).image continuous_snd
  have hBcv : Convex ℝ B :=
    ((convex_supportedFacet i (v := v) (a := a)).linear_image e.toLinearMap).linear_image
      (LinearMap.snd ℝ ℝ (Fin d → ℝ))
  have hFn : B.Nonempty := (hf.image _).image _
  have hFcv : Convex ℝ (Prod.mk (0:ℝ) '' B) := by
    let l : (Fin d → ℝ) →ₗ[ℝ] ℝ × (Fin d → ℝ) := (0 : (Fin d → ℝ) →ₗ[ℝ] ℝ).prod LinearMap.id
    exact hBcv.linear_image l
  have himg : g '' facetCone v a c i = pyramid B (a i-v i c) (g c).2 := by
    change g '' (⋃ y ∈ F, segment ℝ c y) = _
    simp_rw [Set.image_iUnion]
    have hseg (y : Fin (d+1) → ℝ) : g '' segment ℝ c y = segment ℝ (g c) (g y) :=
      image_segment ℝ g.toAffineMap c y
    simp_rw [hseg]
    rw [pyramid, convexHull_insert ((hFn.image _)), hFcv.convexHull_eq,
        convexJoin_singleton_left, ← hbase]
    have H : ((a i-v i c,(g c).2) : ℝ × (Fin d → ℝ)) = g c := Prod.ext hc'.symm rfl
    rw [H]
    ext z
    simp
  have hmeas : MeasurableSet (e '' facetCone v a c i) :=
    ((isCompact_facetCone hk i).image e.toLinearMap.continuous_of_finiteDimensional).isClosed.measurableSet
  have heq : volume (e '' facetCone v a c i) = volume (facetCone v a c i) := by
    have H := congrArg (fun m : Measure (ℝ × (Fin d → ℝ)) => m (e '' facetCone v a c i)) he.map_eq
    rw [Measure.map_apply he.measurable hmeas, Set.preimage_image_eq _ e.injective] at H
    exact H.symm
  have hgvol : volume (g '' facetCone v a c i) = volume (facetCone v a c i) := by
    have H : g '' facetCone v a c i =
        ((a i,0) : ℝ × (Fin d → ℝ)) +ᵥ (e '' facetCone v a c i) := by
      change ((fun x => (a i,0) + e x) '' facetCone v a c i) = _
      rw [← Set.image_image]
      rfl
    rw [H]
    calc
      _ = volume (e '' facetCone v a c i) := by
        rw [Measure.volume_eq_prod ℝ (Fin d → ℝ), measure_vadd]
      _ = _ := heq
  rw [← hgvol,himg,Measure.volume_eq_prod ℝ (Fin d → ℝ), pyramid_volume volume hBcv hFn hBc (sub_pos.mpr hc)]
  simp [B,F]

theorem exists_normalized_facet_base {i : I}
    (hk : IsCompact (halfspacePolyhedron v a))
    (hf : (volumeSupportedFacet v a i).Nonempty) (hc : v i c < a i)
    (u : (Fin (d+1) → ℤ) →ₗ[ℤ] ℤ) (hu : Function.Surjective u)
    (hv : ∀ x : Fin (d+1) → ℤ, v i (fun j => (x j : ℝ)) = (u x : ℝ)) :
    ∃ (e : (Fin (d+1) → ℝ) ≃ₗ[ℝ] ℝ × (Fin d → ℝ)), MeasurePreserving e ∧
       (∀ x, (e x).1 = -(v i x)) ∧
       volume (facetCone v a c i) =
         ENNReal.ofReal ((a i-v i c)/(d+1)) *
           volume (Prod.snd '' (e '' volumeSupportedFacet v a i)) := by
  have hu' : Function.Surjective (-u) := by
    intro x
    obtain ⟨z,hz⟩ := hu (-x)
    exact ⟨z, by simp [hz]⟩
  obtain ⟨e,he,hfst⟩ := exists_height_chart_for_real_form (-u) hu' (-v i)
    (fun x => by simp [hv])
  refine ⟨e,he,hfst,?_⟩
  exact facetCone_volume_for_chart hk hf hc e he hfst

/-- The measured boundary in lattice coordinates is bounded by the ambient
volume divided by the common lower bound on the centre's lattice heights. -/
theorem lattice_facet_boundary_bound [Fintype I]
    (hk : IsCompact (halfspacePolyhedron v a))
    (hf : ∀ i, (volumeSupportedFacet v a i).Nonempty)
    (hn : ∃ x ∈ halfspacePolyhedron v a, x ≠ c)
    (hdistinct : Function.Injective (volumeSupportedFacet v a))
    (r : ℝ) (hr : 0 < r) (hc : ∀ i, r ≤ a i - v i c)
    (u : I → (Fin (d+1) → ℤ) →ₗ[ℤ] ℤ) (hu : ∀ i, Function.Surjective (u i))
    (hv : ∀ i, ∀ x : Fin (d+1) → ℤ, v i (fun j => (x j : ℝ)) = (u i x : ℝ)) :
    ∃ (e : I → (Fin (d+1) → ℝ) ≃ₗ[ℝ] ℝ × (Fin d → ℝ)),
      (∀ i, MeasurePreserving (e i) ∧ ∀ x, (e i x).1 = -(v i x)) ∧
      (∑ i, volume (Prod.snd '' (e i '' volumeSupportedFacet v a i))) ≤
        ENNReal.ofReal ((d+1)/r) * volume (halfspacePolyhedron v a) := by
  classical
  have hc' (i : I) : v i c < a i := by linarith [hc i]
  choose e he hfst hvol using fun i =>
    exists_normalized_facet_base hk (hf i) (hc' i) (u i) (hu i) (hv i)
  refine ⟨e,fun i => ⟨he i,hfst i⟩,?_⟩
  let V : I → ℝ≥0∞ := fun i => volume (Prod.snd '' (e i '' volumeSupportedFacet v a i))
  have hs : ENNReal.ofReal (r/(d+1)) * (∑ i,V i) ≤ volume (halfspacePolyhedron v a) := by
    rw [Finset.mul_sum, polyhedron_volume_eq_sum_of_distinct_facets volume hk hc' hn hdistinct]
    apply Finset.sum_le_sum
    intro i _
    rw [hvol]
    apply mul_le_mul_of_nonneg_right _ bot_le
    exact ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right (hc i) (by positivity))
  change (∑ i,V i) ≤ _
  calc
    _ = ENNReal.ofReal ((d+1)/r) * (ENNReal.ofReal (r/(d+1)) * (∑ i,V i)) := by
      rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity : 0 ≤ ((d:ℝ)+1)/r)]
      have hp : ((d:ℝ)+1)/r * (r/((d:ℝ)+1)) = 1 := by
        have hdp : (d:ℝ)+1 ≠ 0 := by positivity
        field_simp
      rw [hp, ENNReal.ofReal_one,one_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_left hs bot_le

#print axioms lattice_facet_boundary_bound
#print axioms exists_normalized_facet_base
end KiwiLean.Wave1_1

