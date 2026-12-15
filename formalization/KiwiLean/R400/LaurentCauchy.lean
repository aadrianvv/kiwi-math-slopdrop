import KiwiLean.R400.CyclicMajorant
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import KiwiLean.R400.FourierStrip
import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# R400 §6: absolute Laurent series on the circle

The two-sided Cauchy product uses the exact integer bijection
`(n,i) ↔ (i,n-i)`. Absolute summability justifies the change of
order; the same nonnegative convolution as in the numerical check gives
a mode-by-mode coefficient bound, before folding modulo 20.
-/

set_option autoImplicit false

open ENNReal
open scoped MeasureTheory

namespace KiwiLean.R400.LaurentCauchy

noncomputable section

/-- The total extended absolute mass of a two-sided row. -/
def mass (a : ℤ → ℂ) : ℝ≥0∞ := ∑' n : ℤ, ‖a n‖ₑ

theorem mass_ne_top_iff (a : ℤ → ℂ) :
    mass a ≠ ∞ ↔ Summable (fun n : ℤ => ‖a n‖) :=
  tsum_enorm_ne_top_iff_summable_norm

/-- Cauchy product at a signed output frequency. -/
def convolution (a b : ℤ → ℂ) (n : ℤ) : ℂ := ∑' i : ℤ, a i * b (n - i)

private def regroup : (ℤ × ℤ) ≃ (ℤ × ℤ) where
  toFun p := (p.2, p.1 - p.2)
  invFun p := (p.1 + p.2, p.1)
  left_inv p := by simp
  right_inv p := by simp

/-- Total mass of the nonnegative product is exactly the product of masses. -/
theorem sum_laurentConvolution (A B : ℤ → ℝ≥0∞) :
    (∑' n : ℤ, laurentConvolution A B n) = (∑' i : ℤ, A i) * (∑' j : ℤ, B j) := by
  let grouped (p : ℤ × ℤ) := A p.2 * B (p.1 - p.2)
  let input (p : ℤ × ℤ) := A p.1 * B p.2
  calc
    (∑' n : ℤ, laurentConvolution A B n) = ∑' p : ℤ × ℤ, grouped p :=
      (ENNReal.tsum_prod' (f := grouped)).symm
    _ =
        ∑' p : ℤ × ℤ, A p.1 * B p.2 := by
      exact regroup.tsum_eq input
    _ = ∑' i : ℤ, ∑' j : ℤ, A i * B j :=
      ENNReal.tsum_prod (f := fun i j : ℤ => A i * B j)
    _ = ∑' i : ℤ, A i * (∑' j : ℤ, B j) :=
      tsum_congr fun _ => ENNReal.tsum_mul_left
    _ = _ := ENNReal.tsum_mul_right

/-- Comparison of each Cauchy coefficient with the exact nonnegative majorant. -/
theorem enorm_convolution_le {a b : ℤ → ℂ} {A B : ℤ → ℝ≥0∞}
    (majorA : ∀ n, ‖a n‖ₑ ≤ A n) (majorB : ∀ n, ‖b n‖ₑ ≤ B n) (n : ℤ) :
    ‖convolution a b n‖ₑ ≤ laurentConvolution A B n := by
  unfold convolution laurentConvolution
  refine enorm_tsum_le_tsum_enorm.trans (ENNReal.tsum_le_tsum fun i => ?_)
  rw [enorm_mul]
  exact mul_le_mul' (majorA i) (majorB (n - i))

theorem mass_convolution_le (a b : ℤ → ℂ) :
    mass (convolution a b) ≤ mass a * mass b := by
  calc
    _ ≤ ∑' n : ℤ, laurentConvolution (fun i => ‖a i‖ₑ) (fun j => ‖b j‖ₑ) n :=
      ENNReal.tsum_le_tsum (enorm_convolution_le (fun _ => le_rfl) (fun _ => le_rfl))
    _ = _ := sum_laurentConvolution _ _

theorem mass_convolution_finite {a b : ℤ → ℂ} (ha : mass a ≠ ∞) (hb : mass b ≠ ∞) :
    mass (convolution a b) ≠ ∞ :=
  ne_top_of_le_ne_top (ENNReal.mul_ne_top ha hb) (mass_convolution_le a b)


/-- Evaluate against any multiplicative character on the signed exponents. -/
def evaluate (a char : ℤ → ℂ) : ℂ := ∑' n : ℤ, a n * char n

theorem normEvaluate_summable {a char : ℤ → ℂ} (ha : mass a ≠ ∞)
    (normChar : ∀ n, ‖char n‖ = 1) : Summable (fun n : ℤ => ‖a n * char n‖) := by
  simpa only [norm_mul, normChar, mul_one] using (mass_ne_top_iff a).mp ha

/-- The Cauchy product computes multiplication of the actual absolute sums. -/
theorem evaluate_convolution {a b char : ℤ → ℂ} (ha : mass a ≠ ∞) (hb : mass b ≠ ∞)
    (normChar : ∀ n, ‖char n‖ = 1) (mulChar : ∀ i j, char (i + j) = char i * char j) :
    evaluate (convolution a b) char = evaluate a char * evaluate b char := by
  let X (i : ℤ) := a i * char i
  let Y (j : ℤ) := b j * char j
  let term (p : ℤ × ℤ) := X p.1 * Y p.2
  let grouped (p : ℤ × ℤ) := a p.2 * b (p.1 - p.2) * char p.1
  have regrouped (p : ℤ × ℤ) : term (regroup p) = grouped p := by
    obtain ⟨n, i⟩ := p
    change a i * char i * (b (n - i) * char (n - i)) = a i * b (n - i) * char n
    have same : i + (n - i) = n := by omega
    have chars := mulChar i (n - i)
    rw [same] at chars
    rw [chars]
    ring
  have hs₁ : Summable (fun n : ℤ => ‖X n‖) := normEvaluate_summable ha normChar
  have hs₂ : Summable (fun n : ℤ => ‖Y n‖) := normEvaluate_summable hb normChar
  have hs : Summable term := summable_mul_of_summable_norm (f := X) (g := Y) hs₁ hs₂
  have hc : Summable (fun p : ℤ × ℤ => term (regroup p)) := hs.comp_injective regroup.injective
  have hg : Summable grouped := hc.congr regrouped
  change (∑' n : ℤ, convolution a b n * char n) = _
  calc
    _ = ∑' n : ℤ, ∑' i : ℤ, grouped (n, i) := by
      refine tsum_congr fun n => ?_
      have h : Summable (fun i : ℤ => a i * b (n - i)) :=
        (summable_mul_of_summable_norm
          ((mass_ne_top_iff a).mp ha) ((mass_ne_top_iff b).mp hb)).comp_injective
            (i := fun i : ℤ => (i, n - i)) (fun _ _ eq => congrArg Prod.fst eq)
      exact (h.tsum_mul_right (char n)).symm
    _ = ∑' p : ℤ × ℤ, grouped p := hg.tsum_prod.symm
    _ = ∑' p : ℤ × ℤ, term p :=
      (tsum_congr regrouped).symm.trans (regroup.tsum_eq term)
    _ = _ := (tsum_mul_tsum_of_summable_norm (f := X) (g := Y) hs₁ hs₂).symm

variable {T : ℝ}

private theorem character_norm (n : ℤ) (x : AddCircle T) : ‖fourier n x‖ = 1 :=
  Circle.norm_coe _

/-- Evaluate the signed Laurent row on the actual circle. -/
def value (a : ℤ → ℂ) (x : AddCircle T) : ℂ := evaluate a (fun n => fourier n x)

theorem normValue_summable {a : ℤ → ℂ} (ha : mass a ≠ ∞) (x : AddCircle T) :
    Summable (fun n : ℤ => ‖a n * fourier n x‖) :=
  normEvaluate_summable ha (fun n => character_norm n x)

/-- The Cauchy product gives multiplication on the actual Fourier circle. -/
theorem value_convolution {a b : ℤ → ℂ} (ha : mass a ≠ ∞) (hb : mass b ≠ ∞)
    (x : AddCircle T) :
    value (convolution a b) x = value a x * value b x :=
  evaluate_convolution ha hb (fun n => character_norm n x) (fun _ _ => fourier_add)



private theorem character_enorm (n : ℤ) (x : AddCircle T) : ‖fourier n x‖ₑ = 1 := by
  rw [← ofReal_norm, character_norm, ofReal_one]

/-- Absolute Laurent coefficients are the actual Fourier coefficients of
their circle function. Uniform domination by the absolute coefficient mass
is what licences termwise integration. -/
theorem fourierCoeff_value [Fact (0 < T)] {a : ℤ → ℂ} (ha : mass a ≠ ∞) (m : ℤ) :
    fourierCoeff (value (T := T) a) m = a m := by
  let μ : MeasureTheory.Measure (AddCircle T) := AddCircle.haarAddCircle
  let term (k : ℤ) (x : AddCircle T) := fourier (-m) x * (a k * fourier k x)
  have normTerm (k : ℤ) (x : AddCircle T) : ‖term k x‖ₑ = ‖a k‖ₑ := by
    simp only [term, enorm_mul, character_enorm, mul_one, one_mul]
  have meas (k : ℤ) : MeasureTheory.AEStronglyMeasurable (term k) μ :=
    ((fourier (-m) : C(AddCircle T, ℂ)).continuous.mul
      (continuous_const.mul (fourier k : C(AddCircle T, ℂ)).continuous)).aestronglyMeasurable
  have massTerm : (∑' k : ℤ, ∫⁻ x : AddCircle T, ‖term k x‖ₑ ∂μ) ≠ ∞ := by
    simpa only [normTerm, MeasureTheory.lintegral_const, μ, MeasureTheory.measure_univ,
      mul_one, mass] using ha
  have pointwise (x : AddCircle T) :
      fourier (-m) x • value a x = ∑' k : ℤ, term k x := by
    change fourier (-m) x * (∑' k : ℤ, a k * fourier k x) = _
    exact ((normValue_summable ha x).of_norm.tsum_mul_left _).symm
  have termIntegral (k : ℤ) :
      (∫ x : AddCircle T, term k x ∂μ) = a k * (fourierCoeff (fourier (T := T) k) m) := by
    rw [← fourierCoeff.const_mul]
    unfold fourierCoeff
    refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    simp only [term, smul_eq_mul]
  change (∫ x : AddCircle T, fourier (-m) x • value a x ∂μ) = _
  simp_rw [pointwise]
  rw [MeasureTheory.integral_tsum meas massTerm]
  simp_rw [termIntegral, fourierCoeff_fourier]
  rw [tsum_eq_single m]
  · simp
  · intro k hk
    rw [Pi.single_eq_of_ne hk.symm, mul_zero]


/-- Exact Cauchy-product correspondence for two genuine circle expansions,
not just a comparison between preassigned arrays. -/
theorem fourierCoeff_mul_of_hasSum [Fact (0 < T)] {a b : ℤ → ℂ}
    {f g : AddCircle T → ℂ} (ha : mass a ≠ ∞) (hb : mass b ≠ ∞)
    (hf : ∀ x, HasSum (fun n : ℤ => a n * fourier n x) (f x))
    (hg : ∀ x, HasSum (fun n : ℤ => b n * fourier n x) (g x)) (m : ℤ) :
    fourierCoeff (fun x => f x * g x) m = convolution a b m := by
  have pointwise : (fun x => f x * g x) = value (convolution a b) := by
    funext x
    calc
      f x * g x = value a x * value b x := by exact congrArg₂ (· * ·) (hf x).tsum_eq.symm (hg x).tsum_eq.symm
      _ = _ := (value_convolution ha hb x).symm
  rw [pointwise, fourierCoeff_value (mass_convolution_finite ha hb)]

/-- The analytic product satisfies the same coefficientwise inequality
whose right side the existing numerical module folds modulo 20. -/
theorem fourierCoeff_mul_majorized [Fact (0 < T)] {a b : ℤ → ℂ}
    {f g : AddCircle T → ℂ} {A B : ℤ → ℝ≥0∞}
    (ha : mass a ≠ ∞) (hb : mass b ≠ ∞)
    (hf : ∀ x, HasSum (fun n : ℤ => a n * fourier n x) (f x))
    (hg : ∀ x, HasSum (fun n : ℤ => b n * fourier n x) (g x))
    (aBound : ∀ n, ‖a n‖ₑ ≤ A n) (bBound : ∀ n, ‖b n‖ₑ ≤ B n) (m : ℤ) :
    ‖fourierCoeff (fun x => f x * g x) m‖ₑ ≤ laurentConvolution A B m := by
  rw [fourierCoeff_mul_of_hasSum ha hb hf hg m]
  exact enorm_convolution_le aBound bBound m


/-- If the checked residue row is finite in each of its twenty bins,
the absolute series feeding the residue row has a finite total mass.
This will justify analytic changes of order without an independent
summability assumption on the full expression (11). -/
theorem finite_mass_of_finite_fold {A : ℤ → ℝ≥0∞}
    (foldedFinite : ∀ r : ZMod 20, foldLaurent 20 A r ≠ ∞) :
    (∑' n : ℤ, A n) ≠ ∞ := by
  have total :
      (∑' n : ℤ, A n) = ∑ r : ZMod 20, foldLaurent 20 A r := by
    rw [← ENNReal.tsum_fiberwise A (fun n : ℤ => (n : ZMod 20)), tsum_fintype]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [_root_.tsum_subtype]
    simp [foldLaurent, Set.indicator]
  rw [total]
  exact ENNReal.sum_ne_top.mpr fun r _ => foldedFinite r


end
end KiwiLean.R400.LaurentCauchy

namespace KiwiLean.R400.LaurentCauchy

open StripFourier (period point)
open scoped Interval

local instance : Fact (0 < period) := ⟨mul_pos (by norm_num) Real.pi_pos⟩

/-- The period is exactly (2π), with no missing radius or phase weight. -/
private theorem character_at_angle (theta : ℝ) (n : ℤ) :
    (@fourier period n) (theta : AddCircle period) =
      Complex.exp ((theta : ℂ) * Complex.I * (n : ℂ)) := by
  rw [fourier_coe_apply]
  unfold period
  push_cast
  congr 1
  have piNonzero : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  field_simp

/-- Exact identification with the existing integral used in §5–6. The
central-line representation is its only analytic input. -/
theorem stripCoefficient_of_hasLaurent {D : ℂ → ℂ} {a : ℤ → ℂ}
    (absolute : mass a ≠ ∞)
    (represents : ∀ theta : ℝ, HasSum
      (fun n : ℤ => a n * Complex.exp ((theta : ℂ) * Complex.I * (n : ℂ)))
      (D (point 0 theta))) (n : ℤ) :
    StripFourier.coefficient D n = a n := by
  rw [← fourierCoeff_value (T := period) absolute n]
  rw [fourierCoeff_eq_intervalIntegral _ _ 0, zero_add]
  unfold StripFourier.coefficient StripFourier.coefficientAt StripFourier.verticalIntegral
  have integral :
      (∫ theta in 0..period, @fourier period (-n) (theta : AddCircle period) •
        value a (theta : AddCircle period)) =
      ∫ theta in 0..period, StripFourier.demodulate D n (point 0 theta) := by
    apply intervalIntegral.integral_congr fun theta _ => ?_
    have val : value a (theta : AddCircle period) = D (point 0 theta) := by
      change (∑' k : ℤ, a k * @fourier period k (theta : AddCircle period)) = _
      simpa only [character_at_angle] using (represents theta).tsum_eq
    rw [character_at_angle, val, smul_eq_mul]
    unfold StripFourier.demodulate
    have phase : (theta : ℂ) * Complex.I * ((-n : ℤ) : ℂ) = -(n : ℂ) * point 0 theta := by
      simp only [Int.cast_neg, point, Complex.ofReal_zero, zero_add]
      ring
    rw [phase, mul_comm]
  rw [integral]
  simp [Complex.real_smul, div_eq_mul_inv, mul_comm]

end KiwiLean.R400.LaurentCauchy
