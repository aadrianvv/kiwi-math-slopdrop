import KiwiLean.S0005.Occupation

/-! # Decoding spatial occupation up to reflection

Mixing a law and its reflection in equal proportions retains exactly
the information needed for occupation in the two coordinates (x, |y|).
The resulting mixed moments are the even parts of the angular modes. -/
noncomputable section
namespace KiwiLean.S0005.Fold
open MeasureTheory Set
open scoped ENNReal
set_option autoImplicit false

variable {E F : Type*} [MeasurableSpace E] [MeasurableSpace F]

def blend (μ ν : ProbabilityMeasure E) : ProbabilityMeasure E :=
  ⟨(2:ℝ≥0∞)⁻¹ • ((μ : Measure E) + ν),by
    constructor
    simpa [div_eq_mul_inv] using ENNReal.add_halves 1⟩

theorem measure_blend (μ ν : ProbabilityMeasure E) :
    (blend μ ν : Measure E) = (2:ℝ≥0∞)⁻¹ • ((μ : Measure E) + ν) := rfl

theorem map_blend (μ ν : ProbabilityMeasure E) {f : E → F} (m : Measurable f) :
    (blend μ ν).map f = blend (μ.map f) (ν.map f) := by
  apply ProbabilityMeasure.toMeasure_injective
  simp only [ProbabilityMeasure.toMeasure_map,measure_blend]
  rw [Measure.map_smul _ m.aemeasurable, Measure.map_add _ _ m]

theorem blend_self (μ : ProbabilityMeasure E) : blend μ μ = μ := by
  apply ProbabilityMeasure.toMeasure_injective
  change (2:ℝ≥0∞)⁻¹ • ((μ : Measure E) + μ) = _
  rw [← two_smul ℝ≥0∞,smul_smul,ENNReal.inv_mul_cancel (by norm_num) (by simp),one_smul]

theorem blend_bounded {μ ν : PlaneLaw} (h : μ ∈ ⋃ n, range (forget n))
    (g : ν ∈ ⋃ n, range (forget n)) : blend μ ν ∈ ⋃ n, range (forget n) := by
  obtain ⟨m,hm⟩ := mem_iUnion.mp h
  obtain ⟨n,hn⟩ := mem_iUnion.mp g
  obtain ⟨μ,rfl⟩ := range_mono (le_max_left m n) hm
  obtain ⟨ν,rfl⟩ := range_mono (le_max_right m n) hn
  exact mem_iUnion.mpr ⟨max m n,blend μ ν,map_blend μ ν measurable_subtype_coe⟩

def axes (z : ℂ) : ℝ × ℝ := (z.re,|z.im|)

theorem axes_continuous : Continuous axes := by unfold axes; fun_prop

def mirror (w : ℝ → ℂ) := blend (occupation w) (occupation (fun s => star (w s)))

theorem axes_mirror {w : ℝ → ℂ} (m : Measurable w) :
    (mirror w).map axes = unitTime.map (axes ∘ w) := by
  rw [mirror,map_blend _ _ axes_continuous.measurable]
  have e : (occupation w).map axes = unitTime.map (axes ∘ w) := by
    apply ProbabilityMeasure.toMeasure_injective
    simp only [occupation,ProbabilityMeasure.toMeasure_map,Measure.map_map axes_continuous.measurable m]
  have f : (occupation fun s => star (w s)).map axes = unitTime.map (axes ∘ w) := by
    apply ProbabilityMeasure.toMeasure_injective
    simp only [occupation,ProbabilityMeasure.toMeasure_map,Measure.map_map axes_continuous.measurable (show Measurable (fun s => star (w s)) from continuous_star.measurable.comp m)]
    congr 1
    funext x
    simp [axes]
  rw [e,f,blend_self]

theorem moment_integrable {μ : PlaneLaw} (h : μ ∈ ⋃ n, range (forget n)) (i : ℕ × ℕ) :
    Integrable (fun z : ℂ => radial z ^ i.1 * star (radial z) ^ i.2) (μ : Measure ℂ) := by
  obtain ⟨n,μ,rfl⟩ := mem_iUnion.mp h
  rw [forget,ProbabilityMeasure.toMeasure_map]
  apply (integrable_map_measure (by apply Continuous.aestronglyMeasurable; unfold radial; fun_prop)
    measurable_subtype_coe.aemeasurable).mpr
  exact ((coord n)^i.1 * (star (coord n))^i.2).integrable _

theorem blend_moment {μ ν : PlaneLaw} (h : μ ∈ ⋃ n, range (forget n))
    (g : ν ∈ ⋃ n, range (forget n)) (i : ℕ × ℕ) :
    moments (blend μ ν) i = (moments μ i + moments ν i) / 2 := by
  simp only [moments,measure_blend,integral_smul_measure,integral_add_measure (moment_integrable h i)
    (moment_integrable g i),ENNReal.toReal_inv,ENNReal.toReal_ofNat,Complex.real_smul,
    Complex.ofReal_inv,Complex.ofReal_ofNat]
  ring

#print axioms blend_moment
end KiwiLean.S0005.Fold
