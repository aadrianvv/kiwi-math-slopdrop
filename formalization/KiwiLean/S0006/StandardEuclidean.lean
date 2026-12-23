import KiwiLean.S0006.SamplingTransfer
import KiwiLean.S0006.DimensionEndpoint
import KiwiLean.S0006.Starbody

/-! Transport to literal EuclideanSpace ℝ (Fin n): the same analytic hourglass
is selected there, its measure is genuine Euclidean volume, and both iid
sampled-plane events are invariant under the change of orthonormal basis. -/
namespace KiwiLean.S0006
open Set MeasureTheory MeasureTheory.Measure WithLp
open scoped ENNReal InnerProductSpace symmDiff
set_option linter.unusedSectionVars false

variable {E E' : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup E'] [InnerProductSpace ℝ E']

lemma hourglass_preimage (J : E ≃ₗᵢ[ℝ] E') (e : E) :
    J ⁻¹' hourglass (J e) = hourglass e := by
  ext x
  simp [hourglass,gauge,J.inner_map_map]

lemma hourglass_image (J : E ≃ₗᵢ[ℝ] E') (e : E) :
    J '' hourglass e = hourglass (J e) := by
  rw [← hourglass_preimage J e, image_preimage_eq _ J.surjective]

private lemma convex_image_iff (J : E ≃ₗᵢ[ℝ] E') (S : Set E) :
    Convex ℝ (J '' S) ↔ Convex ℝ S := by
  constructor
  · intro h
    have hh := h.linear_preimage J.toLinearEquiv.toLinearMap
    change Convex ℝ (J ⁻¹' (J '' S)) at hh
    rwa [preimage_image_eq _ J.injective] at hh
  · exact fun h => h.linear_image J.toLinearEquiv.toLinearMap

private lemma span_image (J : E ≃ₗᵢ[ℝ] E') (S : Set E) :
    J '' (Submodule.span ℝ S : Set E) = (Submodule.span ℝ (J '' S) : Set E') := by
  exact congrArg SetLike.coe (Submodule.map_span J.toLinearEquiv.toLinearMap S)

private lemma affSpan_image (J : E ≃ₗᵢ[ℝ] E') (S : Set E) :
    J '' (affineSpan ℝ S : Set E) = (affineSpan ℝ (J '' S) : Set E') := by
  exact congrArg SetLike.coe (AffineSubspace.map_span J.toLinearEquiv.toAffineEquiv.toAffineMap S)

lemma centralFailure_preimage (J : E ≃ₗᵢ[ℝ] E') (e : E) :
    (Prod.map J J) ⁻¹' centralFailureFor (hourglass (J e)) = centralFailureFor (hourglass e) := by
  ext ⟨x,y⟩
  have hc := convex_image_iff J (hourglass e ∩ (Submodule.span ℝ ({x,y} : Set E) : Set E))
  rw [image_inter J.injective, hourglass_image, span_image] at hc
  simp only [image_insert_eq, image_singleton] at hc
  exact not_congr hc

lemma affineFailure_preimage (J : E ≃ₗᵢ[ℝ] E') (e : E) :
    (Prod.map J (Prod.map J J)) ⁻¹' affineFailureFor (hourglass (J e)) =
      affineFailureFor (hourglass e) := by
  ext ⟨x,y,z⟩
  have hc := convex_image_iff J (hourglass e ∩ (affineSpan ℝ ({x,y,z} : Set E) : Set E))
  rw [image_inter J.injective, hourglass_image, affSpan_image] at hc
  simp only [image_insert_eq, image_singleton] at hc
  exact not_congr hc

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    [FiniteDimensional ℝ E'] [MeasurableSpace E'] [BorelSpace E']

lemma uniform_isometry (J : E ≃ₗᵢ[ℝ] E') (e : E) :
    MeasurePreserving J (uniformIn (hourglass e)) (uniformIn (hourglass (J e))) := by
  have hp := J.measurePreserving
  have hr := Measure.restrict_map (μ := (volume : Measure E)) hp.measurable
    (hourglass_closed (J e)).measurableSet
  rw [hourglass_preimage, hp.map_eq] at hr
  have hv := hp.measure_preimage_emb J.toMeasurableEquiv.measurableEmbedding (hourglass (J e))
  rw [hourglass_preimage] at hv
  refine ⟨hp.measurable, ?_⟩
  rw [uniformIn, Measure.map_smul _ hp.measurable.aemeasurable, ← hr, hv]
  rfl

theorem uniformIn_probability (e : E) (he : ‖e‖ = 1) :
    IsProbabilityMeasure (uniformIn (hourglass e)) := by
  constructor
  simp [uniformIn, ENNReal.inv_mul_cancel
    (hourglass_mass_pos e).ne' (hourglass_mass_finite e he).ne]

lemma central_isometry (J : E ≃ₗᵢ[ℝ] E') (e : E) (he : ‖e‖=1) :
    (uniformIn (hourglass (J e))).prod (uniformIn (hourglass (J e)))
       (centralFailureFor (hourglass (J e))) =
      (uniformIn (hourglass e)).prod (uniformIn (hourglass e)) (centralFailureFor (hourglass e)) := by
  let _ := uniformIn_probability e he
  have hp := uniform_isometry J e
  have hh := (hp.prod hp).measure_preimage_emb
    (J.toMeasurableEquiv.prodCongr J.toMeasurableEquiv).measurableEmbedding
    (centralFailureFor (hourglass (J e)))
  rw [centralFailure_preimage] at hh
  exact hh.symm

lemma affine_isometry (J : E ≃ₗᵢ[ℝ] E') (e : E) (he : ‖e‖=1) :
    (uniformIn (hourglass (J e))).prod ((uniformIn (hourglass (J e))).prod (uniformIn (hourglass (J e))))
       (affineFailureFor (hourglass (J e))) =
      (uniformIn (hourglass e)).prod ((uniformIn (hourglass e)).prod (uniformIn (hourglass e)))
       (affineFailureFor (hourglass e)) := by
  let _ := uniformIn_probability e he
  have hp := uniform_isometry J e
  have hh := (hp.prod (hp.prod hp)).measure_preimage_emb
    (J.toMeasurableEquiv.prodCongr (J.toMeasurableEquiv.prodCongr J.toMeasurableEquiv)).measurableEmbedding
    (affineFailureFor (hourglass (J e)))
  rw [affineFailure_preimage] at hh
  exact hh.symm

lemma distance_isometry (J : E ≃ₗᵢ[ℝ] E') (e : E)
    (h : ∀ D : Set E, IsCompact D → Convex ℝ D →
      volume.real (hourglass e) / 10 ≤ volume.real (hourglass e ∆ D))
    (D : Set E') (hC : IsCompact D) (hV : Convex ℝ D) :
    volume.real (hourglass (J e))/10 ≤ volume.real (hourglass (J e) ∆ D) := by
  have hD : J ⁻¹' D = J.symm '' D := by
    ext x; constructor
    · exact fun hx => ⟨J x,hx,J.symm_apply_apply _⟩
    · rintro ⟨y,hy,rfl⟩; simpa using hy
  have hC' : IsCompact (J ⁻¹' D) := hD ▸ hC.image J.symm.continuous
  have hV' : Convex ℝ (J ⁻¹' D) := hV.linear_preimage J.toLinearEquiv.toLinearMap
  have h₁ := J.measurePreserving.measure_preimage_emb J.toMeasurableEquiv.measurableEmbedding (hourglass (J e))
  have h₂ := J.measurePreserving.measure_preimage_emb J.toMeasurableEquiv.measurableEmbedding (hourglass (J e) ∆ D)
  rw [hourglass_preimage] at h₁
  rw [preimage_symmDiff,hourglass_preimage] at h₂
  simpa only [measureReal_def,h₁,h₂] using h (J ⁻¹' D) hC' hV'

/-- Literal standard-coordinate form of the ranked theorem, for every
sufficiently large n.  The section failure events use the span of the points,
not a substitute parameterization of the Grassmannian. -/
theorem standard_euclidean_counterexample :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∃ N : ℕ, ∀ n ≥ N,
      ∃ (e : EuclideanSpace ℝ (Fin n)) (T : Set (EuclideanSpace ℝ (Fin n))),
        ‖e‖ = 1 ∧ T = hourglass e ∧ IsCompact T ∧
        (0 < (volume : Measure (EuclideanSpace ℝ (Fin n))) T ∧ volume T < ⊤) ∧
        (∀ x, x ∈ T ↔ -x ∈ T) ∧ StarConvex ℝ (0 : EuclideanSpace ℝ (Fin n)) T ∧
        (⨍ x in T, x) = 0 ∧
        (∃ r : Metric.sphere (0:EuclideanSpace ℝ (Fin n)) 1 → ℝ, Continuous r ∧
          (∀ u, 0 < r u) ∧
          (∀ u : Metric.sphere (0:EuclideanSpace ℝ (Fin n)) 1, ∀ t : ℝ,
            0 ≤ t → (t • (u : EuclideanSpace ℝ (Fin n)) ∈ T ↔ t ≤ r u)) ∧
          ∃ g : EuclideanSpace ℝ (Fin n) → ℝ, (∀ u : Metric.sphere (0:EuclideanSpace ℝ (Fin n)) 1, g (u:EuclideanSpace ℝ (Fin n)) = r u) ∧
            ∀ u : Metric.sphere (0:EuclideanSpace ℝ (Fin n)) 1, AnalyticAt ℝ g (u:EuclideanSpace ℝ (Fin n))) ∧
        (∃ U : Set (EuclideanSpace ℝ (Fin n)), ∃ f : EuclideanSpace ℝ (Fin n) → ℝ,
          IsOpen U ∧ frontier T = U ∩ f ⁻¹' ({0} : Set ℝ) ∧
          ∀ x ∈ frontier T, AnalyticAt ℝ f x ∧ Function.Surjective (fderiv ℝ f x)) ∧
        (∀ D : Set (EuclideanSpace ℝ (Fin n)), IsCompact D → Convex ℝ D →
          volume.real (T ∆ D)/volume.real T ≥ 1/10) ∧
        IsProbabilityMeasure (uniformIn T) ∧
        (uniformIn T).prod (uniformIn T) (centralFailureFor T) ≤
          ENNReal.ofReal (C * Real.exp (-c*n)) ∧
        (uniformIn T).prod ((uniformIn T).prod (uniformIn T)) (affineFailureFor T) ≤
          ENNReal.ofReal (C * Real.exp (-c*n)) := by
  obtain ⟨N,hN⟩ := dimension_threshold
  refine ⟨expFactor,expRate,expFactor_pos,expRate_pos,N,?_⟩
  intro n hn
  obtain ⟨hm,hthreshold⟩ := hN n hn
  have hn' : 1 ≤ n := by rw [dimension_transverse] at hm; omega
  have hdim := dimension_ambient n hn'
  have heq : Module.finrank ℝ (TransverseSpace n)+1 = n := by rw [dimension_transverse]; omega
  let J : AmbientSpace n ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n) :=
    ((stdOrthonormalBasis ℝ (AmbientSpace n)).reindex (finCongr hdim)).repr
  let v := axis (TransverseSpace n)
  have hv : ‖v‖ = 1 := axis_unit
  let e := J v
  have he : ‖e‖ = 1 := (J.norm_map v).trans hv
  refine ⟨e, hourglass e, he, rfl, hourglass_compact e he,
    ⟨hourglass_mass_pos e,hourglass_mass_finite e he⟩,hourglass_symmetric e,
    hourglass_star e,hourglass_centroid e,
    ⟨radialRadius e,radialRadius_continuous e he,radialRadius_pos e he,
      radial_hourglass e he, analytic_radial_extension e he⟩,
    ⟨{0}ᶜ, boundaryPoly e, analytic_regular_boundary e he⟩, ?_,
    uniformIn_probability e he, ?_, ?_⟩
  · intro D hC hV
    have hl := distance_isometry J v (fun D' hC' hV' =>
      euclidean_body_distance (F := TransverseSpace n) hthreshold hC' hV') D hC hV
    have hpos : 0 < volume.real (hourglass e) :=
      ENNReal.toReal_pos (hourglass_mass_pos e).ne' (hourglass_mass_finite e he).ne
    apply (le_div_iff₀ hpos).2
    change volume.real (hourglass e)/10 ≤ volume.real (hourglass e ∆ D) at hl
    linarith
  · rw [central_isometry J v hv, ambient_central_eq]
    simpa only [heq] using central_failure_exponential (F := TransverseSpace n) hm
  · rw [affine_isometry J v hv, ambient_affine_eq]
    simpa only [heq] using affine_failure_exponential (F := TransverseSpace n) hm

end KiwiLean.S0006
#print axioms KiwiLean.S0006.standard_euclidean_counterexample
