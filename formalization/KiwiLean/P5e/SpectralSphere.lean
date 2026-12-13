import KiwiLean.P5e.SpectralCaps
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.Analysis.InnerProductSpace.Projection.Reflection
import Mathlib.Analysis.Normed.Module.RCLike.Real

/-! Identify an invariant spherical law with normalized surface measure.
Only individual orthogonal reflections are used. -/
namespace KiwiLean.P5e.Cone.Caps
open MeasureTheory Metric Set
open scoped ENNReal Pointwise
noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]

abbrev Surface (E : Type*) [NormedAddCommGroup E] := sphere (0:E) 1

omit [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] in
theorem turn (x y : Surface E) : ∃ T : E ≃ₗᵢ[ℝ] E, T x.val = y.val := by
  have he := (mem_sphere_zero_iff_norm.mp x.property).trans
    (mem_sphere_zero_iff_norm.mp y.property).symm
  exact ⟨_,Submodule.reflection_sub he⟩

private theorem angular_cap (x y : Surface E) (r : ℝ) :
    (volume : Measure E).toSphere (ball x r) =
      (volume : Measure E).toSphere (ball y r) := by
  obtain ⟨T,ht⟩ := turn x y
  let C := fun z : Surface E ↦ Ioo (0:ℝ) 1 • (Subtype.val '' ball z r)
  have he : C x = T ⁻¹' C y := by
    ext z
    constructor
    · rintro ⟨s,hs,_,⟨a,ha,rfl⟩,rfl⟩
      let b : Surface E := ⟨T a.val,mem_sphere_zero_iff_norm.mpr
        ((T.norm_map _).trans (mem_sphere_zero_iff_norm.mp a.property))⟩
      have hb : b ∈ ball y r := by
        change dist (T a.val) y.val < r
        rw [← ht,T.isometry.dist_eq]
        exact ha
      exact ⟨s,hs,_,⟨b,hb,rfl⟩,(map_smul T s a.val).symm⟩
    · intro hz
      change T z ∈ C y at hz
      obtain ⟨s,hs,_,⟨b,hb,rfl⟩,hh⟩ := hz
      let a : Surface E := ⟨T.symm b.val,mem_sphere_zero_iff_norm.mpr
        ((T.symm.norm_map _).trans (mem_sphere_zero_iff_norm.mp b.property))⟩
      have ha : a ∈ ball x r := by
        change dist (T.symm b.val) x.val < r
        rw [← T.isometry.dist_eq,T.apply_symm_apply,ht]
        exact hb
      refine ⟨s,hs,_,⟨a,ha,rfl⟩,T.injective ?_⟩
      rw [map_smul,show T a.val = b.val from T.apply_symm_apply _]
      exact hh
  rw [Measure.toSphere_apply' _ measurableSet_ball,
    Measure.toSphere_apply' _ measurableSet_ball]
  exact congrArg (fun c : ℝ≥0∞ ↦ (Module.finrank ℝ E : ℝ≥0∞) * c)
    ((congrArg (volume : Measure E) he).trans
      (T.measurePreserving.measure_preimage_emb T.toHomeomorph.measurableEmbedding (C y)))

def angle (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] : Measure (Surface E) :=
  ((volume : Measure E).toSphere univ)⁻¹ • (volume : Measure E).toSphere

variable [Nontrivial E]

instance angle_prob : IsProbabilityMeasure (angle E) := by
  constructor
  rw [angle,Measure.smul_apply,smul_eq_mul,ENNReal.inv_mul_cancel
    (Measure.measure_univ_ne_zero.mpr (Measure.toSphere_ne_zero _)) (measure_ne_top _ _)]

omit [Nontrivial E] in
instance angle_pos : (angle E).IsOpenPosMeasure :=
  Measure.isOpenPosMeasure_smul _ (ENNReal.inv_ne_zero.mpr (measure_ne_top _ _))

theorem identify {ρ : Measure (Surface E)} [IsProbabilityMeasure ρ]
    (h : ∀ T : E ≃ₗᵢ[ℝ] E, ∀ x y : Surface E, T x.val = y.val →
      ∀ r > 0, ρ (ball x r) = ρ (ball y r)) : ρ = angle E := by
  obtain ⟨z,hz⟩ := NormedSpace.sphere_nonempty (x := (0:E)) |>.mpr zero_le_one
  apply unique ⟨z,hz⟩
  · intro r hr x y
    obtain ⟨T,ht⟩ := turn x y
    exact h T x y ht r hr
  · intro r _ x y
    rw [angle,Measure.smul_apply,Measure.smul_apply,angular_cap x y]

#print axioms identify
end
end KiwiLean.P5e.Cone.Caps
