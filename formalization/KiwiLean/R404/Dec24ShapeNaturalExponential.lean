import KiwiLean.R404.Dec24ShapeWeakLawTails
/-! Remove the harmless k=0,1 switch, giving the all-k exponential
bound required for uniform integrability of Euclidean gyration. -/
noncomputable section
namespace KiwiLean.R404.Triangular.Shape
open Set Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology
attribute [local instance] shapeWeakMeasurable shapeWeakBorel
private theorem one_le_exp' {x:ℝ}(x0:0≤x):1≤Real.exp x:=by simpa only [Real.exp_zero] using Real.exp_le_exp.mpr x0
theorem compactEnvelope_exp {A γ:ℝ}(g:0≤γ)(k:ℕ):
    ((compactEnvelope A γ k:ℝ≥0):ℝ≥0∞)≤ENNReal.ofReal (max A (Real.exp γ)*Real.exp (-γ*(k:ℝ))):=by
  by_cases sm:k<2
  · rw [compactEnvelope,ite_eq_left sm,ENNReal.coe_one,←ENNReal.ofReal_one]
    apply ENNReal.ofReal_le_ofReal
    have le:(k:ℝ)≤1:=by exact_mod_cast (show k≤1 by omega)
    calc
      1 ≤ Real.exp (γ+(-γ*(k:ℝ))):=one_le_exp' (by nlinarith only [mul_le_mul_of_nonneg_left le g])
      _ = Real.exp γ*Real.exp (-γ*(k:ℝ)):=Real.exp_add _ _
      _ ≤ _:=mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.exp_pos _).le
  · rw [compactEnvelope,ite_eq_right sm]
    apply ENNReal.ofReal_le_ofReal
    rw [neg_mul]
    exact mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le
theorem actual_natural_exponential {Λ:ℝ}(t:CompactRadiusTail Λ 1 1):
    ∃A:ℝ,1≤A ∧ ∀ᶠ n:ℕ in atTop,∀p:Set.Icc (0:ℝ) 1,
      |((p:ℝ)-1/2)*(n:ℝ)^(36/91:ℝ)|≤Λ→∀pos:0<fullVolumeMass p n,∀k:ℕ,
      (exactShapeWeakLaw p n (shapeNaturalScale n) pos:Measure (FiniteMeasure (ℝ×ℝ))) (shapeGood k)ᶜ≤
        ENNReal.ofReal (A*Real.exp (-(shapeRate/4)*(k:ℝ))):=by
  obtain ⟨C,_,_,tail⟩:=actual_natural_shape_tail t
  have g:0≤shapeRate/4:=by have :=shapeRate_pos;linarith
  refine ⟨max C (Real.exp (shapeRate/4)),(one_le_exp' g).trans (le_max_right _ _),?_⟩
  filter_upwards [tail] with n H p b pos k
  have Z:= (ENNReal.coe_le_coe.mpr (H p b pos k)).trans (compactEnvelope_exp g k)
  rwa [ProbabilityMeasure.ennreal_coeFn_eq_coeFn_toMeasure] at Z
#print axioms actual_natural_exponential
end KiwiLean.R404.Triangular.Shape
