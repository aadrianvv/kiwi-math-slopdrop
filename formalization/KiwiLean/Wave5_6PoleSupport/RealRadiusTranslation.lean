module

public import KiwiLean.Wave5_6PoleSupport.RealShiftCoefficients

@[expose] public section

open scoped ENNReal NNReal Topology
open FormalMultilinearSeries
namespace KiwiLean.Wave5_6

theorem coeff_ofReal_le_nnnorm (p : FormalMultilinearSeries ℝ ℝ ℝ) (k : ℕ) :
    ENNReal.ofReal (p.coeff k) ≤ (‖p k‖₊:ℝ≥0∞) := by
  have H := (p k).le_opNNNorm (1 : Fin k → ℝ)
  have HH : ‖p.coeff k‖₊ ≤ ‖p k‖₊ := by
    simpa only [FormalMultilinearSeries.coeff,Pi.one_apply,nnnorm_one,Finset.prod_const_one,mul_one] using H
  calc
    _ ≤ ENNReal.ofReal |p.coeff k| := ENNReal.ofReal_le_ofReal (le_abs_self _)
    _ = (‖p.coeff k‖₊:ℝ≥0∞) := by rw [← Real.norm_eq_abs,ofReal_norm]; rfl
    _ ≤ _ := ENNReal.coe_le_coe.mpr HH

theorem scalar_nnnorm_nonnegative (a : ℕ → ℝ≥0) (n : ℕ) :
    ‖(ofScalars ℝ (fun i => (a i:ℝ))) n‖₊ = a n := by
  apply NNReal.eq
  rw [coe_nnnorm,ofScalars_norm]
  simp

/-- A nonnegative series cannot acquire additional convergence radius
along the positive real direction by translation inside its disc.
The converse lower bound is the usual general change-origin inequality. -/
theorem real_translation_no_extra_radius (a : ℕ → ℝ≥0) (u v : ℝ≥0)
    (hu : (u:ℝ≥0∞) < (ofScalars ℝ (fun n => (a n:ℝ))).radius)
    (hv : (v:ℝ≥0∞) <
      ((ofScalars ℝ (fun n => (a n:ℝ))).changeOrigin (u:ℝ)).radius) :
    ((u+v:ℝ≥0):ℝ≥0∞) ≤ (ofScalars ℝ (fun n => (a n:ℝ))).radius := by
  let p := ofScalars ℝ (fun n => (a n:ℝ))
  let q := p.changeOrigin (u:ℝ)
  let c (k : ℕ) : ℝ≥0∞ := (‖q k‖₊:ℝ≥0∞)
  have hc : ∀ k, binomialShift (fun n => (a n:ℝ≥0∞)) (u:ℝ≥0∞) k ≤ c k := by
    intro k
    rw [coe_binomialShift_eq_coeff a u k hu]
    exact coeff_ofReal_le_nnnorm q k
  have hV : (∑' k : ℕ, c k*(v:ℝ≥0∞)^k) < ∞ := by
    apply lt_top_iff_ne_top.mpr
    simp only [c,← ENNReal.coe_mul,← ENNReal.coe_pow]
    exact ENNReal.tsum_coe_ne_top_iff_summable.mpr (q.summable_nnnorm_mul_pow hv)
  have HH := original_finite_of_shift_majorant (fun n => (a n:ℝ≥0∞)) c
    (u:ℝ≥0∞) (v:ℝ≥0∞) hc hV
  apply p.le_radius_of_summable_nnnorm
  simp only [p,scalar_nnnorm_nonnegative]
  apply ENNReal.tsum_coe_ne_top_iff_summable.mp
  simpa only [ENNReal.coe_mul,ENNReal.coe_pow,ENNReal.coe_add] using HH.ne

#print axioms real_translation_no_extra_radius
end KiwiLean.Wave5_6
