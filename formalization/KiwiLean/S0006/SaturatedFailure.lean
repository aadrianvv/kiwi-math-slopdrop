import KiwiLean.S0006.SaturatedSection
import KiwiLean.S0006.Dec23TupleRotate

/-! Transfer from the measurable near-span event to all sampled sections. -/
namespace KiwiLean.S0006
open KiwiLean.S0006.Proportional
open scoped ENNReal symmDiff InnerProductSpace
open Set MeasureTheory MeasureTheory.Measure Metric WithLp

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Failure of either the sampled linear section or any subset's linear
or affine section. The single good event proves all of these are convex. -/
def proportionalFailure {k : ℕ} (T : Set E) : Set (Fin k → E) :=
  {x | ¬ (∀ A ⊆ Set.range x, Convex ℝ (T ∩ (Submodule.span ℝ A : Set E)) ∧
    Convex ℝ (T ∩ (affineSpan ℝ A : Set E)))}

theorem proportionalFailure_subset (α : ℝ) (ha : 0≤α) (δ : ℝ) (hδ : 0<δ) (hδ' : δ≤1)
    (m k : ℕ) (hm : 0<m) (hbudget : 2*(α*(1-δ^2))+α/(m:ℝ)≤1)
    (e : E) (he : ‖e‖=1) :
    proportionalFailure (k:=k) (satBody α m e) ⊆ nearEvent k δ e := by
  intro x hbad
  by_contra hnear
  let S := Submodule.span ℝ (Set.range x)
  have hfar : ∀ w∈S, δ≤‖e-w‖ := by
    intro w hw
    by_contra! h
    obtain ⟨a,ha⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).mp hw
    apply hnear
    refine ⟨a,?_⟩
    rwa [ha,he,mul_one]
  have hβ : 0≤α*(1-δ^2) := mul_nonneg ha (by nlinarith [pow_le_pow_left₀ hδ.le hδ' 2])
  have hc := satBody_section_convex α (α*(1-δ^2)) ha hβ m hm hbudget e he S
    (satBody_good_projection δ hδ hδ' α ha e he S hfar)
  apply hbad
  intro A hA
  have hsub : ((Submodule.span ℝ A : Submodule ℝ E):Set E) ⊆ (S:Set E) := Submodule.span_mono hA
  have hass : (affineSpan ℝ A : Set E) ⊆ (S:Set E) := affineSpan_subset_span.trans hsub
  have heq : satBody α m e ∩ (Submodule.span ℝ A : Set E) =
      (satBody α m e ∩ (S:Set E)) ∩ (Submodule.span ℝ A : Set E) := by
    ext z; constructor
    · exact fun hz => ⟨⟨hz.1,hsub hz.2⟩,hz.2⟩
    · exact fun hz => ⟨hz.1.1,hz.2⟩
  have heq' : satBody α m e ∩ (affineSpan ℝ A : Set E) =
      (satBody α m e ∩ (S:Set E)) ∩ (affineSpan ℝ A : Set E) := by
    ext z; constructor
    · exact fun hz => ⟨⟨hz.1,hass hz.2⟩,hz.2⟩
    · exact fun hz => ⟨hz.1.1,hz.2⟩
  constructor
  · rw [heq]; exact hc.inter (Submodule.span ℝ A).convex
  · rw [heq']; exact hc.inter (affineSpan ℝ A).convex

lemma satBody_isometry_preimage {E' : Type*} [NormedAddCommGroup E'] [InnerProductSpace ℝ E']
    (J : E ≃ₗᵢ[ℝ] E') (α : ℝ) (m : ℕ) (e : E) :
    J ⁻¹' satBody α m (J e) = satBody α m e := by
  ext x
  simp [satBody,satGauge,J.inner_map_map]

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

lemma satBody_distance_isometry {E' : Type*} [NormedAddCommGroup E'] [InnerProductSpace ℝ E']
    [FiniteDimensional ℝ E'] [MeasurableSpace E'] [BorelSpace E']
    (J : E ≃ₗᵢ[ℝ] E') (α c : ℝ) (m : ℕ) (e : E)
    (h : ∀ D : Set E, Convex ℝ D → ENNReal.ofReal (c*volume.real (satBody α m e)) ≤ volume (satBody α m e ∆ D))
    {D : Set E'} (hD : Convex ℝ D) :
    ENNReal.ofReal (c*volume.real (satBody α m (J e))) ≤ volume (satBody α m (J e) ∆ D) := by
  have h₁ := J.measurePreserving.measure_preimage_emb J.toMeasurableEquiv.measurableEmbedding (satBody α m (J e))
  have h₂ := J.measurePreserving.measure_preimage_emb J.toMeasurableEquiv.measurableEmbedding (satBody α m (J e) ∆ D)
  rw [satBody_isometry_preimage] at h₁
  rw [preimage_symmDiff,satBody_isometry_preimage] at h₂
  simpa only [measureReal_def,h₁,h₂] using h (J ⁻¹' D) (hD.linear_preimage J.toLinearEquiv.toLinearMap)


end KiwiLean.S0006
