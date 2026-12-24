import KiwiLean.P4a.FiniteRatio

/-! Exact χ² identity for complementary covariance matrices. Under the
first tilted law, transform back by its square root: the remaining
density is an ordinary Gaussian with covariance the inverse complement. -/
namespace KiwiLean.P4a.Finite
open MeasureTheory ProbabilityTheory Matrix Finset Real
open scoped ENNReal MatrixOrder Matrix.Norms.L2Operator
noncomputable section

variable {ι : Type} [Fintype ι] [DecidableEq ι] {S P : Matrix ι ι ℝ}

theorem reflected_density (hs : S.PosDef) (hp : P.PosDef)
    (hu : S + P = 1 + 1) (hd : P.det = S.det) (x : ι → ℝ) :
    normal x * ratio S (CFC.sqrt S *ᵥ x) = S.det⁻¹ * gaussianWeight P⁻¹ x := by
  have he : x ⬝ᵥ S *ᵥ x + x ⬝ᵥ P *ᵥ x = x ⬝ᵥ x + x ⬝ᵥ x := by
    rw [← dotProduct_add,← add_mulVec,hu,add_mulVec,one_mulVec,dotProduct_add]
  rw [normal,ratio,root_square hs,root_energy hs,gaussianWeight,
    nonsing_inv_nonsing_inv _ (isUnit_iff_ne_zero.mpr hp.det_pos.ne'),
    det_nonsing_inv,Ring.inverse_eq_inv,hd,log_inv,mul_assoc,← exp_add,
    show S.det⁻¹ = exp (-log S.det) by rw [exp_neg,exp_log hs.det_pos],
    mul_left_comm (exp (-log S.det)),← exp_add]
  congr 2
  linarith only [he]

theorem gaussianWeight_measurable (S : Matrix ι ι ℝ) :
    Measurable (fun x ↦ ENNReal.ofReal (gaussianWeight S x)) := by
  have ht : Continuous (fun x : ι → ℝ ↦ x ⬝ᵥ S⁻¹ *ᵥ x) :=
    continuous_id.dotProduct (continuous_const.matrix_mulVec continuous_id)
  exact (continuous_const.mul
    ((continuous_const.add ht).neg.div_const _).rexp).measurable.ennreal_ofReal

theorem gaussianWeight_unit (hs : S.PosDef) :
    (∫⁻ x, ENNReal.ofReal (gaussianWeight S x)) = 1 := by
  simpa only [measure_univ,Measure.restrict_univ] using
    (law_density hs MeasurableSet.univ).symm

theorem likelihood_l2 (hs : S.PosDef) (hp : P.PosDef)
    (hu : S + P = 1 + 1) (hd : P.det = S.det) :
    (∫⁻ x, (likelihood S x)^2 ∂base ι) = ENNReal.ofReal S.det⁻¹ := by
  have hm := likelihood_measurable S
  have hf := (toLin' (CFC.sqrt S)).continuous_of_finiteDimensional.measurable
  calc
    _ = ∫⁻ x, likelihood S x ∂law S := by
      rw [law_withDensity hs,lintegral_withDensity_eq_lintegral_mul _ hm hm]
      simp only [Pi.mul_apply,sq]
    _ = ∫⁻ x, likelihood S (toLin' (CFC.sqrt S) x) ∂base ι := by
      rw [law_as_map,lintegral_map hm hf]
    _ = ∫⁻ x, ENNReal.ofReal S.det⁻¹ * ENNReal.ofReal (gaussianWeight P⁻¹ x) := by
      have hg : Measurable (fun x ↦ likelihood S (toLin' (CFC.sqrt S) x)) := hm.comp hf
      rw [base_density,lintegral_withDensity_eq_lintegral_mul _ normal_measurable hg]
      refine lintegral_congr fun x ↦ ?_
      change ENNReal.ofReal (normal x) * ENNReal.ofReal (ratio S (CFC.sqrt S *ᵥ x)) = _
      rw [← ENNReal.ofReal_mul (show 0 ≤ normal x by unfold normal; positivity),
        reflected_density hs hp hu hd,ENNReal.ofReal_mul (inv_nonneg.mpr hs.det_pos.le)]
    _ = _ := by
      rw [lintegral_const_mul _ (gaussianWeight_measurable _),gaussianWeight_unit hp.inv,mul_one]

#print axioms reflected_density
#print axioms likelihood_l2
end
end KiwiLean.P4a.Finite
