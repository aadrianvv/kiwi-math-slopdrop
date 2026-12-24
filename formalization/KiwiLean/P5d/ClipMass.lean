import KiwiLean.P5d.GaussianClip

/-! Uniform exponential bound for the discarded part of a clipped
Haar letter. The constant depends only on the unit-time law. -/
namespace KiwiLean.P5d
open MeasureTheory ProbabilityTheory Real
noncomputable section

variable {d : ℕ} {μ : Measure (VectorD d)} [IsProbabilityMeasure μ]
    {U : VectorD d →L[ℝ] ℝ} {s T : ℝ}

theorem CenteredLaw.projection_tail (h : CenteredLaw μ) (L : VectorD d →L[ℝ] ℝ) (r : ℝ) :
    μ.real {x | r ≤ |L x|} ≤ 2 * exp (variance L μ / 2 - r) := by
  have hh : HasLaw L (gaussianReal 0 (variance L μ).toNNReal) μ :=
    ⟨L.continuous.measurable.aemeasurable,h.projection L⟩
  have h₁ := gaussian_abs_tail hh r
  rwa [Real.coe_toNNReal _ (variance_nonneg _ _)] at h₁

def clipCost (μ : Measure (VectorD d)) (U : VectorD d →L[ℝ] ℝ) :=
  2 * exp (variance U μ / 2) + 2 * exp (variance (total d) μ / 2)

theorem GaussianLine.mass (h : GaussianLine μ U) (hg : CenteredLaw μ)
    (hs : 0 ≤ s) (hs' : s ≤ 1) (hsd : s*d ≤ 1) :
    (μ.map (shear s)).real (clip U T)ᶜ ≤ clipCost μ U * exp (-T/2) := by
  rw [map_measureReal_apply (Haar.shear_measurable s) (measurable_clip U T).compl]
  have hi : shear s ⁻¹' (clip U T)ᶜ ⊆
      {x | T/2 ≤ |U x|} ∪ {x | T/2 ≤ |total d x|} := by
    intro x hx
    by_contra hn
    simp only [Set.mem_union,Set.mem_ofPred_eq,not_or,not_le] at hn
    apply hx
    change |U (shear s x)| ≤ T ∧ |total d (shear s x)| ≤ T
    rw [shear_apply_total,map_add,map_add,map_smul,map_smul,h.unit,total_one,
      smul_eq_mul,smul_eq_mul,mul_one]
    constructor
    · refine (abs_add_le _ _).trans ?_
      rw [abs_mul,abs_of_nonneg hs]
      have hh := mul_le_mul hs' hn.2.le (abs_nonneg _) zero_le_one
      linarith only [hn.1,hh]
    · refine (abs_add_le _ _).trans ?_
      rw [abs_mul,abs_mul,abs_of_nonneg hs,abs_of_nonneg (Nat.cast_nonneg (α := ℝ) d)]
      have hh := mul_le_mul hsd hn.2.le (abs_nonneg _) zero_le_one
      nlinarith only [hn.2,hh]
  refine (measureReal_mono hi (measure_ne_top _ _)).trans
    ((measureReal_union_le _ _).trans ((add_le_add (hg.projection_tail U _)
      (hg.projection_tail (total d) _)).trans_eq ?_))
  rw [clipCost,add_mul,mul_assoc,mul_assoc,← exp_add,← exp_add]
  congr 3 <;> ring

#print axioms GaussianLine.mass
end
end KiwiLean.P5d
