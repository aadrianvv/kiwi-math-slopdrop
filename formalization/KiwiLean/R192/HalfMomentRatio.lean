import KiwiLean.R192.StrictOppositeMoments

/-! # Exact determinant ratio and the two marginal half moments -/
namespace KiwiLean.R192.HalfMomentRatio
open MeasureTheory ProbabilityTheory
open R192.ResolventMonotonicity R192.OppositeMomentTonelli
open scoped ENNReal MatrixOrder Matrix.Norms.L2Operator
noncomputable section
variable {n : ℕ} {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {S T : Ω → Mat n}

theorem halfMoment_ratio
    (pS : ∀ᵐ w ∂μ, (S w).PosDef) (pT : ∀ᵐ w ∂μ, (T w).PosDef) :
    (∫⁻ w, ENNReal.ofReal (Real.sqrt ((S w).det / (T w).det)) ∂μ) =
      ∫⁻ w, ENNReal.ofReal ((S w).det ^ (1 / 2 : ℝ) * (T w).det ^ (-(1 / 2) : ℝ)) ∂μ := by
  apply lintegral_congr_ae
  filter_upwards [pS, pT] with w hs ht
  rw [Real.sqrt_div hs.det_pos.le, Real.rpow_neg ht.det_pos.le,
    ← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow, div_eq_mul_inv]

theorem halfMoment_ratio_eq_product
    (mS : Measurable S) (mT : Measurable T)
    (pS : ∀ᵐ w ∂μ, (S w).PosDef) (pT : ∀ᵐ w ∂μ, (T w).PosDef)
    (independent : IndepFun S T μ) (sameLaw : IdentDistrib S T μ μ) :
    (∫⁻ w, ENNReal.ofReal (Real.sqrt ((S w).det / (T w).det)) ∂μ) =
      (∫⁻ w, ENNReal.ofReal (Real.sqrt (S w).det) ∂μ) *
      (∫⁻ w, ENNReal.ofReal (1 / Real.sqrt (S w).det) ∂μ) := by
  rw [halfMoment_ratio pS pT, opposite_sample_expectation_eq_product mS mT pS independent sameLaw]
  simp_rw [← Real.sqrt_eq_rpow]
  congr 1
  apply lintegral_congr_ae
  filter_upwards [pS] with w hs
  rw [Real.rpow_neg hs.det_pos.le, ← Real.sqrt_eq_rpow, one_div]

end
end KiwiLean.R192.HalfMomentRatio
