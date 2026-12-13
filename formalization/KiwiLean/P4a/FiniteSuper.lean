import KiwiLean.P4a.NegativeIdentity

/-! Flipping the second block of coordinates turns the enlarged-correlation
negative-moment formula into the positive moment with exponent c+1 > 2. -/
namespace KiwiLean.P4a.Finite
open MeasureTheory ProbabilityTheory Matrix Finset Real
open scoped ENNReal
noncomputable section

variable {ι : Type} [Fintype ι] [DecidableEq ι] {A : Matrix ι ι ℝ} {c δ d : ℝ}

theorem joint_positive_moment (hs : (joint A).PosDef) (hp : (joint (c • A)).PosDef) :
    (∫⁻ x, (likelihood (joint A) x)^(c+1) ∂base (ι ⊕ ι)) =
      ENNReal.ofReal (exp ((-c*log (joint A).det-log (joint (c • A)).det)/2)) := by
  have hm : (joint ((-c) • A)).PosDef := by
    rw [neg_smul]
    exact joint_neg_posDef hp
  have hh := likelihood_negative hs hm (joint_scale (-c) A)
  rw [neg_smul,joint_neg_det] at hh
  refine Eq.trans (lintegral_congr (fun x ↦ ?_)) hh
  have hx : 0 < ratio (joint A) x := exp_pos _
  rw [likelihood,negMoment,ENNReal.ofReal_rpow_of_pos hx,Real.rpow_def_of_pos hx,
    show -(-c-1)*log (ratio (joint A) x) = log (ratio (joint A) x)*(c+1) by ring]

theorem joint_positive_bound (hc : 1 < c)
    (hs : (joint A).PosDef) (hd : 0 < d) (hu : d ≤ (joint A).det)
    (hp : (joint (c • A)).PosDef) (hδ : 0 < δ) (hb : δ ≤ (joint (c • A)).det) :
    (∫⁻ x, (likelihood (joint A) x)^(c+1) ∂base (ι ⊕ ι)) ≤
      ENNReal.ofReal (exp ((-c*log d-log δ)/2)) := by
  rw [joint_positive_moment hs hp]
  apply ENNReal.ofReal_le_ofReal
  apply exp_le_exp.mpr
  have hc' : 0 ≤ c := zero_le_one.trans hc.le
  linarith only [mul_le_mul_of_nonneg_left (log_le_log hd hu) hc',log_le_log hδ hb]

#print axioms joint_positive_moment
#print axioms joint_positive_bound
end
end KiwiLean.P4a.Finite
