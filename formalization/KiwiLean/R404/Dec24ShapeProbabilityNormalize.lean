import KiwiLean.R404.Dec24ShapeEmpiricalLaw

/-! K1613, §5. At the physical scale n^(1/d), the exact conditioned
empirical measure is already a probability measure. No random rescaling
or unnormalized barycenter is needed. -/
noncomputable section
namespace KiwiLean.R404.Triangular
open Set MeasureTheory Filter
open scoped ENNReal NNReal Classical

def shapeNaturalScale (n : ℕ) : ℝ := (n:ℝ)^(1/volumeExponent)

theorem shapeNaturalScale_pos {n : ℕ} (hn : 0<n) : 0<shapeNaturalScale n :=
  Real.rpow_pos_of_pos (by exact_mod_cast hn) _

theorem shapeNaturalScale_density {n : ℕ} (_hn : 0<n) :
    (shapeNaturalScale n)^(-volumeExponent)=(n:ℝ)⁻¹ := by
  have hd : volumeExponent≠0 := by norm_num [volumeExponent]
  unfold shapeNaturalScale
  rw [←Real.rpow_mul (Nat.cast_nonneg n)]
  have he : (1/volumeExponent)*(-volumeExponent) = -1 := by field_simp [hd]
  rw [he,Real.rpow_neg_one]

theorem shapeNaturalScale_mass {n : ℕ} (hn : 0<n) {ω : Config}
    (hω : clusterVolume ω=(n:ℕ∞)) :
    (exactShapeEmpirical (shapeNaturalScale n) ω).mass=1 := by
  rw [exactShapeEmpirical_mass hω,shapeNaturalScale_density hn]
  apply NNReal.coe_injective
  push_cast
  rw [Real.coe_toNNReal _ (by positivity)]
  exact inv_mul_cancel₀ (by exact_mod_cast (Nat.ne_of_gt hn))

def exactShapeProbability {n : ℕ} (hn : 0<n) {ω : Config}
    (hω : clusterVolume ω=(n:ℕ∞)) : ProbabilityMeasure (ℝ×ℝ) :=
  ⟨exactShapeEmpirical (shapeNaturalScale n) ω, ⟨by
    have H := congrArg (fun r : ℝ≥0 => (r:ℝ≥0∞)) (shapeNaturalScale_mass hn hω)
    simpa only [FiniteMeasure.ennreal_mass, ENNReal.coe_one] using H⟩⟩

#print axioms exactShapeProbability
end KiwiLean.R404.Triangular
end
