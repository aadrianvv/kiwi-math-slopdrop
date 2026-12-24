import KiwiLean.P4a.JointLikelihood
import KiwiLean.P4a.PositiveLimit

/-! A negative moment identity for finite Gaussian likelihoods.
Increasing off-diagonal correlations by c>1 produces a positive
covariance P. Its determinant controls a moment of order 1−c. -/
namespace KiwiLean.P4a.Finite
open MeasureTheory ProbabilityTheory Matrix Finset Real
open scoped ENNReal MatrixOrder Matrix.Norms.L2Operator
noncomputable section

variable {ι : Type} [Fintype ι] [DecidableEq ι] {S P : Matrix ι ι ℝ} {c : ℝ}

theorem tilt_back (c : ℝ) {y : ℝ} (hy : 0 < y) :
    negMoment (c-1) y = ENNReal.ofReal y * negMoment c y := by
  unfold negMoment
  rw [← ENNReal.ofReal_mul hy.le,show -(c-1)*log y = log y + -c*log y by ring,exp_add,exp_log hy]

theorem tilt_identity (hs : S.PosDef) (hp : P.PosDef) (he : P = 1 + c • (S - 1))
    (x : ι → ℝ) :
    ENNReal.ofReal (normal x) * negMoment c (ratio S (CFC.sqrt S *ᵥ x)) =
      ENNReal.ofReal (exp ((c*log S.det-log P.det)/2)) *
        ENNReal.ofReal (gaussianWeight P⁻¹ x) := by
  have hh : x ⬝ᵥ P *ᵥ x = x ⬝ᵥ x + c * (x ⬝ᵥ S *ᵥ x - x ⬝ᵥ x) := by
    rw [he,add_mulVec,smul_mulVec,sub_mulVec,one_mulVec,dotProduct_add,
      dotProduct_smul,dotProduct_sub,smul_eq_mul]
  rw [negMoment,← ENNReal.ofReal_mul (show 0 ≤ normal x by unfold normal; positivity),
    ← ENNReal.ofReal_mul (exp_pos _).le,ratio,log_exp,root_square hs,root_energy hs,normal,
    gaussianWeight,nonsing_inv_nonsing_inv _ (isUnit_iff_ne_zero.mpr hp.det_pos.ne'),
    det_nonsing_inv,Ring.inverse_eq_inv,log_inv,hh,mul_assoc,← exp_add,
    mul_left_comm (exp ((c*log S.det-log P.det)/2)),← exp_add]
  congr 3
  ring

theorem likelihood_negative (hs : S.PosDef) (hp : P.PosDef) (he : P = 1 + c • (S - 1)) :
    (∫⁻ x, negMoment (c-1) (ratio S x) ∂base ι) =
      ENNReal.ofReal (exp ((c*log S.det-log P.det)/2)) := by
  have hm : Measurable (fun x ↦ negMoment c (ratio S x)) :=
    (measurable_negMoment _).comp (ratio_continuous S).measurable
  have hf := (toLin' (CFC.sqrt S)).continuous_of_finiteDimensional.measurable
  calc
    _ = ∫⁻ x, negMoment c (ratio S x) ∂law S := by
      rw [law_withDensity hs,lintegral_withDensity_eq_lintegral_mul _ (likelihood_measurable S) hm]
      exact lintegral_congr (fun _ ↦ tilt_back c (exp_pos _))
    _ = ∫⁻ x, negMoment c (ratio S (toLin' (CFC.sqrt S) x)) ∂base ι := by
      rw [law_as_map,lintegral_map hm hf]
    _ = ∫⁻ x, ENNReal.ofReal (exp ((c*log S.det-log P.det)/2)) *
        ENNReal.ofReal (gaussianWeight P⁻¹ x) := by
      have hg : Measurable (fun x ↦ negMoment c (ratio S (toLin' (CFC.sqrt S) x))) := hm.comp hf
      rw [base_density,lintegral_withDensity_eq_lintegral_mul _ normal_measurable hg]
      exact lintegral_congr (tilt_identity hs hp he)
    _ = _ := by
      rw [lintegral_const_mul _ (gaussianWeight_measurable _),gaussianWeight_unit hp.inv,mul_one]

omit [Fintype ι] in
theorem joint_scale (c : ℝ) (A : Matrix ι ι ℝ) :
    joint (c • A) = 1 + c • (joint A - 1) := by
  ext i j
  rcases i with i|i <;> rcases j with j|j <;> simp [joint,one_apply]

theorem joint_negative_bound {A : Matrix ι ι ℝ} {δ : ℝ} (hc : 1 < c)
    (hs : (joint A).PosDef) (hu : (joint A).det ≤ 1) (hp : (joint (c • A)).PosDef)
    (hd : 0 < δ) (hb : δ ≤ (joint (c • A)).det) :
    (∫⁻ x, negMoment (c-1) (ratio (joint A) x) ∂base _) ≤
      ENNReal.ofReal (exp (-log δ / 2)) := by
  rw [likelihood_negative hs hp (joint_scale c A)]
  apply ENNReal.ofReal_le_ofReal
  apply exp_le_exp.mpr
  have h₁ := mul_nonpos_of_nonneg_of_nonpos (zero_le_one.trans hc.le)
    (log_nonpos hs.det_pos.le hu)
  linarith only [h₁,log_le_log hd hb]

#print axioms likelihood_negative
#print axioms joint_negative_bound
end
end KiwiLean.P4a.Finite
