module

public import KiwiLean.Audit1_1Constants
public import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Absolute convergence and leading-frequency comparisons for the shifted Fourier sums. -/

@[expose] public section
namespace KiwiLean.Audit1_1

/-- A summable nonnegative envelope controls both absolute convergence and the norm of the sum. -/
theorem norm_tsum_le_of_weight_bounds {ι E : Type*} [NormedAddCommGroup E] [CompleteSpace E]
    {f : ι → E} {w : ι → ℝ} {a B : ℝ} (ha : 0 ≤ a)
    (hw : Summable w) (hws : (∑' i, w i) ≤ B) (hterm : ∀ i, ‖f i‖ ≤ a*w i) :
    (Summable fun i => ‖f i‖) ∧ ‖∑' i, f i‖ ≤ a*B := by
  have hscale := hw.mul_left a
  have hnorm := hscale.of_nonneg_of_le (fun i => norm_nonneg (f i)) hterm
  refine ⟨hnorm, (norm_tsum_le_tsum_norm hnorm).trans ?_⟩
  calc
    _ ≤ ∑' i, a*w i := hnorm.tsum_le_tsum hterm hscale
    _ = a*∑' i, w i := hw.tsum_mul_left a
    _ ≤ _ := mul_le_mul_of_nonneg_left hws ha

/-- Bound the remainder after removing one frequency, retaining absolute convergence. -/
theorem norm_tsum_sub_le_of_off_bounds {ι E : Type*} [DecidableEq ι]
    [NormedAddCommGroup E] [CompleteSpace E] (i : ι)
    {f : ι → E} {w : ι → ℝ} {a B : ℝ} (ha : 0 ≤ a)
    (hw : Summable fun j => if j = i then 0 else w j)
    (hws : (∑' j, if j = i then 0 else w j) ≤ B)
    (hterm : ∀ j, j ≠ i → ‖f j‖ ≤ a*w j) :
    (Summable fun j => ‖f j‖) ∧ ‖(∑' j, f j) - f i‖ ≤ a*B := by
  let tail : ι → E := fun j => if j = i then 0 else f j
  have htail : ∀ j, ‖tail j‖ ≤ a*(if j = i then 0 else w j) := by
    intro j
    by_cases hj : j = i
    · simp [tail, hj]
    · simpa [tail, hj] using hterm j hj
  obtain ⟨ht, hb⟩ := norm_tsum_le_of_weight_bounds ha hw hws htail
  have hn : Summable fun j => ‖f j‖ := by
    have hi := (hasSum_ite_eq i ‖f i‖).summable
    refine (hi.add ht).congr fun j => ?_
    by_cases hj : j = i <;> simp [tail, hj]
  refine ⟨hn, ?_⟩
  rw [hn.of_norm.tsum_eq_add_tsum_ite i, add_sub_cancel_left]
  exact hb

/-- The source's three upper bounds for the real shifted-lattice Fourier sums. -/
theorem minus_one_envelope {j : ℕ} (hj : 1 ≤ j) (hj' : j ≤ 3)
    {s : ℝ} (hs : 0 ≤ s) {f w : ℤ × ℤ → ℝ}
    (hw : Summable fun a => if a = (0,0) then 0 else w a)
    (hws : (∑' a, if a = (0,0) then 0 else w a) ≤ shell j)
    (hmain : |f (0,0)| ≤ (1.1*fourierC j*s)*closest j)
    (hoff : ∀ a, a ≠ (0,0) → |f a| ≤ (1.1*fourierC j*s)*w a) :
    |∑' a, f a| ≤ (if j=1 then 3 else if j=2 then 1.6 else 2.2)*s := by
  have hc := (fourierC_pos j).le
  have hA : 0 ≤ 1.1*fourierC j*s := by positivity
  have hterms : ∀ a, a ≠ (0,0) → ‖f a‖ ≤ (1.1*fourierC j*s)*w a := by
    simpa only [Real.norm_eq_abs] using hoff
  have htail := (norm_tsum_sub_le_of_off_bounds (0,0) hA hw hws hterms).2
  rw [Real.norm_eq_abs] at htail
  calc
    |∑' a, f a| ≤ |(∑' a, f a)-f (0,0)|+|f (0,0)| := by
      simpa only [sub_add_cancel] using abs_add_le ((∑' a, f a)-f (0,0)) (f (0,0))
    _ ≤ (1.1*fourierC j*s)*shell j + (1.1*fourierC j*s)*closest j :=
      add_le_add htail hmain
    _ = (1.1*fourierC j*(closest j+shell j))*s := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (minus_one_prefactor hj hj') hs

/-- From the positive dominant cosine and its error, the normalized fourth
shifted-lattice Fourier sum has the source's positive lower bound. -/
theorem fourth_envelope {s phase : ℝ} (hs : 0 ≤ s) (hphase : 0.99 ≤ phase)
    {f w : ℤ × ℤ → ℝ}
    (hw : Summable fun a => if a = (0,0) then 0 else w a)
    (hws : (∑' a, if a = (0,0) then 0 else w a) ≤ shell 4)
    (hmain : |f (0,0)-(fourierC 4*s*closest 4)*phase| ≤ 0.1*(fourierC 4*s*closest 4))
    (hoff : ∀ a, a ≠ (0,0) → |f a| ≤ (1.1*fourierC 4*s)*w a) :
    0.0043*s ≤ (∑' a, f a)/576 := by
  have hc := (fourierC_pos 4).le
  have hcl := (closest_pos 4).le
  have hA : 0 ≤ 1.1*fourierC 4*s := by positivity
  have hterms : ∀ a, a ≠ (0,0) → ‖f a‖ ≤ (1.1*fourierC 4*s)*w a := by
    simpa only [Real.norm_eq_abs] using hoff
  have htail := (norm_tsum_sub_le_of_off_bounds (0,0) hA hw hws hterms).2
  rw [Real.norm_eq_abs] at htail
  have htail' := (abs_le.mp (htail.trans (mul_le_mul_of_nonneg_left fourth_shell hA))).1
  have hphase' := mul_le_mul_of_nonneg_left hphase
    (show 0 ≤ fourierC 4*s*closest 4 by positivity)
  have hlead := (abs_sub_le_iff.mp hmain).2
  have hfull : (0.99-0.1)*(fourierC 4*s*closest 4) -
      (1.1*fourierC 4*s)*(0.165*closest 4) ≤ ∑' a, f a := by
    linarith only [hphase', hlead, htail']
  let d : ℝ := 0.99-0.1-1.1*0.165
  have hd : 0 ≤ d := by norm_num [d]
  calc
    0.0043*s ≤ 0.0061*d*s :=
      mul_le_mul_of_nonneg_right (by norm_num [d]) hs
    _ ≤ (fourierC 4*closest 4/576)*d*s := by
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right fourth_main hd) hs
    _ = ((0.99-0.1)*(fourierC 4*s*closest 4) -
          (1.1*fourierC 4*s)*(0.165*closest 4))/576 := by
      unfold d
      ring
    _ ≤ _ := (div_le_div_iff_of_pos_right (by norm_num)).mpr hfull

/-- The eighth-shift envelope controls the imaginary-phase Fourier sum. The coefficients
of the finite Fourier expansion are absorbed in the per-frequency norm bound. -/
theorem imaginary_envelope {s : ℝ} (hs : 0 ≤ s) {f : ℤ × ℤ → ℂ} {w : ℤ × ℤ → ℝ}
    (hw : Summable w) (hws : (∑' a, w a) ≤ 32*34)
    (hterm : ∀ a, ‖f a‖ ≤ (1.1*z₂^3/(8*Real.pi^2)*s)*w a) :
    ‖∑' a, f a‖ ≤ 30*s := by
  have hz : 0 ≤ z₂ := by unfold z₂; positivity
  have hA : 0 ≤ 1.1*z₂^3/(8*Real.pi^2)*s := by positivity
  calc
    _ ≤ (1.1*z₂^3/(8*Real.pi^2)*s)*(32*34) :=
      (norm_tsum_le_of_weight_bounds hA hw hws hterm).2
    _ = (1.1*(32*34)*z₂^3/(8*Real.pi^2))*s := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right imag_prefactor hs

#print axioms norm_tsum_sub_le_of_off_bounds
#print axioms minus_one_envelope
#print axioms fourth_envelope
#print axioms imaginary_envelope

end KiwiLean.Audit1_1
