import KiwiLean.S0006.CrossoverSlices
import KiwiLean.S0006.Coordinates
import Mathlib.Analysis.Convex.Hull

/-! Relative distance from convexity, including arbitrary unbounded or
nonmeasurable competitors. Take the infimum in the extended nonnegative
reals *before* converting to a real number: an infinite competitor must
never masquerade as zero distance. The upper witness is the actual convex hull.
The literal ℝⁿ theorem allows any chosen unit axis, not only one selected by
an unspecified orthonormal basis. -/
namespace KiwiLean.S0006
open Set MeasureTheory MeasureTheory.Measure Metric WithLp
open scoped ENNReal symmDiff InnerProductSpace
set_option linter.unusedSectionVars false

variable {E E' : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [NormedAddCommGroup E'] [InnerProductSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E']

/-- Relative symmetric-difference distance to the class of all convex sets.
The conclusions below are for sets of finite positive volume. -/
noncomputable def crossNearestDistance (K : Set E) : ℝ :=
  (⨅ D : {s : Set E // Convex ℝ s}, (volume : Measure E) (K ∆ D.val)).toReal / volume.real K

lemma crossNearest_bounds {K : Set E} {a b : ℝ} (ha : 0≤a) (hb : 0≤b)
    (hm : 0<volume.real K)
    (hl : ∀ D : Set E, Convex ℝ D → ENNReal.ofReal (a*volume.real K) ≤ volume (K ∆ D))
    (hu : volume (K ∆ convexHull ℝ K) ≤ ENNReal.ofReal (b*volume.real K)) :
    a≤crossNearestDistance K ∧ crossNearestDistance K≤b := by
  let I := ⨅ D : {s : Set E // Convex ℝ s}, (volume : Measure E) (K ∆ D.val)
  have hL : ENNReal.ofReal (a*volume.real K)≤I := le_iInf (fun D => hl D.val D.property)
  have hU : I≤ENNReal.ofReal (b*volume.real K) :=
    (iInf_le (fun D : {s : Set E // Convex ℝ s} => (volume : Measure E) (K ∆ D.val))
      ⟨convexHull ℝ K,convex_convexHull ℝ K⟩).trans hu
  have hfin : I≠⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hU
  have hlo := ENNReal.toReal_mono hfin hL
  have hhi := ENNReal.toReal_mono ENNReal.ofReal_ne_top hU
  rw [ENNReal.toReal_ofReal (mul_nonneg ha hm.le)] at hlo
  rw [ENNReal.toReal_ofReal (mul_nonneg hb hm.le)] at hhi
  exact ⟨(le_div_iff₀ hm).mpr hlo,(div_le_iff₀ hm).mpr hhi⟩

lemma crossNearest_isometry (J : E ≃ₗᵢ[ℝ] E') (K : Set E) :
    crossNearestDistance (J '' K) = crossNearestDistance K := by
  let hp := J.measurePreserving
  have hmeasure (U : Set E') : (volume : Measure E) (J ⁻¹' U)=volume U :=
    hp.measure_preimage_emb J.toMeasurableEquiv.measurableEmbedding U
  have hpre : J ⁻¹' (J '' K)=K := preimage_image_eq _ J.injective
  have hK := hmeasure (J '' K)
  rw [hpre] at hK
  unfold crossNearestDistance
  rw [measureReal_def,measureReal_def,hK]
  congr 2
  apply le_antisymm
  · apply le_iInf
    intro D
    let D' : {s : Set E' // Convex ℝ s} := ⟨J '' D.val,D.property.linear_image J.toLinearEquiv.toLinearMap⟩
    have he := hmeasure ((J '' K) ∆ D'.val)
    rw [preimage_symmDiff,hpre] at he
    change volume (K ∆ (J ⁻¹' (J '' D.val))) = _ at he
    rw [preimage_image_eq _ J.injective] at he
    exact (iInf_le (fun B : {s : Set E' // Convex ℝ s} => (volume : Measure E') ((J '' K) ∆ B.val)) D').trans_eq he.symm
  · apply le_iInf
    intro D
    let D' : {s : Set E // Convex ℝ s} := ⟨J ⁻¹' D.val,D.property.linear_preimage J.toLinearEquiv.toLinearMap⟩
    have he := hmeasure ((J '' K) ∆ D.val)
    rw [preimage_symmDiff,hpre] at he
    exact (iInf_le (fun B : {s : Set E // Convex ℝ s} => (volume : Measure E) (K ∆ B.val)) D').trans_eq he

noncomputable def crossAxisBody (e : E) (α : ℝ) : Set E := {x | paramGauge α (axial e) x ≤ 1}

lemma crossAxisBody_image (J : E ≃ₗᵢ[ℝ] E') (e : E) (α : ℝ) :
    J '' crossAxisBody e α=crossAxisBody (J e) α := by
  have he : J ⁻¹' crossAxisBody (J e) α=crossAxisBody e α := by
    ext x
    simp [crossAxisBody,paramGauge,J.inner_map_map]
  rw [←he,image_preimage_eq _ J.surjective]

end KiwiLean.S0006
#print axioms KiwiLean.S0006.crossNearest_isometry
