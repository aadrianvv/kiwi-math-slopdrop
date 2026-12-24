module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring

@[expose] public section

/-! Small phase comparisons for FIXED-COUNTS.md §4. The proof
works on the circle, with no choice of principal logarithm. -/

namespace KiwiLean.R400.FixedCriticalPhase

noncomputable section

def unitPhase (z : ℂ) : ℂ := z / (‖z‖ : ℂ)

theorem unitPhase_norm {z : ℂ} (nz : z ≠ 0) : ‖unitPhase z‖ = 1 := by
  rw [unitPhase, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _),
    div_self (norm_pos_iff.mpr nz).ne']

theorem unitPhase_of_unit {z : ℂ} (unit : ‖z‖ = 1) : unitPhase z = z := by
  simp [unitPhase, unit]

theorem unitPhase_pos {t : ℝ} (h : 0 < t) : unitPhase (t : ℂ) = 1 := by
  rw [unitPhase, Complex.norm_real, Real.norm_eq_abs, abs_of_pos h,
    div_self (by exact_mod_cast h.ne')]

theorem unitPhase_mul (z w : ℂ) : unitPhase (z*w) = unitPhase z * unitPhase w := by
  simp only [unitPhase, norm_mul, Complex.ofReal_mul, div_mul_div_comm]

theorem unitPhase_exp (z : ℂ) : unitPhase (Complex.exp z) = Complex.exp (Complex.I * (z.im : ℂ)) := by
  rw [unitPhase, Complex.norm_exp, Complex.ofReal_exp]
  apply (div_eq_iff (Complex.exp_ne_zero _)).2
  rw [mul_comm, ← Complex.exp_add]
  congr 1
  simpa [mul_comm] using (Complex.re_add_im z).symm

/-- The chord bound for phases of actual complex exponentials. -/
theorem exp_phase_chord_le (z w : ℂ) :
    ‖unitPhase (Complex.exp z) - unitPhase (Complex.exp w)‖ ≤ ‖z-w‖ := by
  rw [unitPhase_exp, unitPhase_exp]
  have rewrite : Complex.exp (Complex.I * (z.im : ℂ)) - Complex.exp (Complex.I * (w.im : ℂ)) =
      (Complex.exp (Complex.I * ((z.im-w.im : ℝ) : ℂ)) - 1) * Complex.exp (Complex.I * (w.im : ℂ)) := by
    rw [Complex.ofReal_sub, mul_sub, Complex.exp_sub, sub_mul,
      div_mul_cancel₀ _ (Complex.exp_ne_zero _), one_mul]
  rw [rewrite, norm_mul, Complex.norm_exp_I_mul_ofReal, mul_one]
  apply (Real.norm_exp_I_mul_ofReal_sub_one_le (x := z.im-w.im)).trans
  rw [Real.norm_eq_abs, ← Complex.sub_im]
  exact Complex.abs_im_le_norm _

/-- Normalizing two nonzero complex numbers to the circle amplifies
their discrepancy by no more than 2/|z|. -/
theorem unitPhase_sub_le {z w : ℂ} (znz : z ≠ 0) (wnz : w ≠ 0) :
    ‖unitPhase z - unitPhase w‖ ≤ 2 * ‖z-w‖ / ‖z‖ := by
  have zn : (‖z‖ : ℂ) ≠ 0 := by exact_mod_cast (norm_pos_iff.mpr znz).ne'
  have wn : (‖w‖ : ℂ) ≠ 0 := by exact_mod_cast (norm_pos_iff.mpr wnz).ne'
  have scaled : unitPhase z - unitPhase w =
      (z-w + ((‖w‖-‖z‖ : ℝ) : ℂ) * unitPhase w) / (‖z‖ : ℂ) := by
    rw [unitPhase, unitPhase, Complex.ofReal_sub]
    field_simp [zn, wn]
    ring
  rw [scaled, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (norm_pos_iff.mpr znz)]
  apply (div_le_div_iff_of_pos_right (norm_pos_iff.mpr znz)).2
  calc
    _ ≤ ‖z-w‖ + ‖((‖w‖-‖z‖ : ℝ) : ℂ) * unitPhase w‖ := norm_add_le _ _
    _ = ‖z-w‖ + |‖w‖-‖z‖| := by
      rw [norm_mul, unitPhase_norm wnz, mul_one, Complex.norm_real, Real.norm_eq_abs]
    _ ≤ _ := by linarith [abs_norm_sub_norm_le w z, norm_sub_rev w z]

/-- If small corrections multiply two unit marks, their normalized
exponential chord controls the original chord up to the correction
phase difference. Positive real residue weights disappear. -/
theorem mark_chord_le_of_phase {a b A B ea eb : ℂ}
    (unitA : ‖a‖ = 1) (unitB : ‖b‖ = 1)
    (eaNZ : ea ≠ 0) (ebNZ : eb ≠ 0) {aw bw : ℝ} (ap : 0 < aw) (bp : 0 < bw)
    (rA : Complex.exp A * (aw:ℂ) = a*ea) (rB : Complex.exp B * (bw:ℂ) = b*eb) :
    ‖a-b‖ ≤ ‖A-B‖ + 2*‖ea-eb‖/‖ea‖ := by
  have pA : unitPhase (Complex.exp A) = a * unitPhase ea := by
    have eq := congrArg unitPhase rA
    simpa only [unitPhase_mul, unitPhase_pos ap, unitPhase_of_unit unitA, mul_one] using eq
  have pB : unitPhase (Complex.exp B) = b * unitPhase eb := by
    have eq := congrArg unitPhase rB
    simpa only [unitPhase_mul, unitPhase_pos bp, unitPhase_of_unit unitB, mul_one] using eq
  have chord := exp_phase_chord_le A B
  rw [pA, pB] at chord
  have rotate : ‖a-b‖ = ‖a*unitPhase ea - b*unitPhase ea‖ := by
    rw [← sub_mul, norm_mul, unitPhase_norm eaNZ, mul_one]
  have insert : a*unitPhase ea - b*unitPhase ea =
      (a*unitPhase ea - b*unitPhase eb) + b*(unitPhase eb-unitPhase ea) := by ring
  rw [rotate, insert]
  calc
    _ ≤ ‖a * unitPhase ea - b * unitPhase eb‖ + ‖b * (unitPhase eb - unitPhase ea)‖ :=
      norm_add_le _ _
    _ = ‖a * unitPhase ea - b * unitPhase eb‖ + ‖unitPhase ea - unitPhase eb‖ := by
      rw [norm_mul, unitB, one_mul, norm_sub_rev (unitPhase eb)]
    _ ≤ _ := add_le_add chord (unitPhase_sub_le eaNZ ebNZ)

end
end KiwiLean.R400.FixedCriticalPhase
