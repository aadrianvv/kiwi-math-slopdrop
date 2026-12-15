import KiwiLean.R400.LaurentCauchy
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Analysis.Normed.Algebra.Exponential

/-!
# R400 §6: absolute Taylor series in the Laurent algebra

Each power below uses the same signed Cauchy product as the circle
expansion. The nonnegative companion is the actual divided recurrence
used by the arithmetic checker, not an unrelated coefficient sequence.
-/

set_option autoImplicit false

open ENNReal

namespace KiwiLean.R400.LaurentCauchy

noncomputable section

variable {T : ℝ}

private theorem fourier_enorm_one (n : ℤ) (x : AddCircle T) : ‖fourier n x‖ₑ = 1 := by
  rw [← ofReal_norm, show ‖fourier n x‖ = 1 from Circle.norm_coe _, ofReal_one]

/-- Pointwise size never exceeds total absolute coefficient mass. -/
theorem enorm_value_le (a : ℤ → ℂ) (x : AddCircle T) : ‖value a x‖ₑ ≤ mass a := by
  unfold value evaluate mass
  refine enorm_tsum_le_tsum_enorm.trans_eq ?_
  simp only [enorm_mul, fourier_enorm_one, mul_one]

/-- Summing series cannot increase absolute mass beyond the sum of masses. -/
theorem mass_tsum_le {ι : Type*} (f : ι → ℤ → ℂ) :
    mass (fun n => ∑' i, f i n) ≤ ∑' i, mass (f i) := by
  unfold mass
  calc
    _ ≤ ∑' n : ℤ, ∑' i, ‖f i n‖ₑ := ENNReal.tsum_le_tsum fun _ => enorm_tsum_le_tsum_enorm
    _ = _ := ENNReal.tsum_comm

set_option maxHeartbeats 900000 in
/-- The coefficientwise sum and circle evaluation commute under a finite
aggregate absolute mass bound. No conditional rearrangement is used. -/
theorem value_tsum {ι : Type*} (f : ι → ℤ → ℂ) (total : (∑' i, mass (f i)) ≠ ∞)
    (x : AddCircle T) : value (fun n => ∑' i, f i n) x = ∑' i, value (f i) x := by
  let term (p : ι × ℤ) := f p.1 p.2 * fourier p.2 x
  have abs : (∑' p : ι × ℤ, ‖term p‖ₑ) ≠ ∞ := by
    rw [ENNReal.tsum_prod' (f := fun p : ι × ℤ => ‖term p‖ₑ)]
    simpa only [term, enorm_mul, fourier_enorm_one, mul_one, mass] using total
  have hsv : Summable term := (tsum_enorm_ne_top_iff_summable_norm.mp abs).of_norm
  have colFinite (n : ℤ) : (∑' i : ι, ‖f i n‖ₑ) ≠ ∞ :=
    ne_top_of_le_ne_top total (ENNReal.tsum_le_tsum fun i => ENNReal.le_tsum (f := fun k => ‖f i k‖ₑ) n)
  have col (n : ℤ) : Summable (fun i : ι => f i n) :=
    (tsum_enorm_ne_top_iff_summable_norm.mp (colFinite n)).of_norm
  have order :
      (∑' i : ι, ∑' n : ℤ, term (i, n)) = ∑' n : ℤ, ∑' i : ι, term (i, n) :=
    (Summable.tsum_comm (f := fun i n => term (i, n)) hsv).symm
  unfold value evaluate
  calc
    _ = ∑' n : ℤ, ∑' i, term (i, n) := tsum_congr fun n => ((col n).tsum_mul_right (fourier n x)).symm
    _ = _ := order.symm

/-- The coefficient row of a single monomial, used in particular for the unit. -/
def monomial (k : ℤ) (c : ℂ) (n : ℤ) : ℂ := if n = k then c else 0

@[simp] theorem mass_monomial (k : ℤ) (c : ℂ) : mass (monomial k c) = ‖c‖ₑ := by
  unfold mass
  rw [tsum_eq_single k]
  · simp [monomial]
  · intro n hn
    simp [monomial, hn]

@[simp] theorem value_monomial (k : ℤ) (c : ℂ) (x : AddCircle T) :
    value (monomial k c) x = c * fourier k x := by
  unfold value evaluate
  rw [tsum_eq_single k]
  · simp [monomial]
  · intro n hn
    simp [monomial, hn]

@[simp] theorem mass_scale (c : ℂ) (f : ℤ → ℂ) :
    mass (fun n => c * f n) = ‖c‖ₑ * mass f := by
  unfold mass
  simp_rw [enorm_mul, ENNReal.tsum_mul_left]

theorem value_scale (c : ℂ) {f : ℤ → ℂ} (hf : mass f ≠ ∞) (x : AddCircle T) :
    value (fun n => c * f n) x = c * value f x := by
  unfold value evaluate
  simpa only [mul_assoc] using (normValue_summable hf x).of_norm.tsum_mul_left c

theorem mass_add_le (f g : ℤ → ℂ) : mass (fun n => f n + g n) ≤ mass f + mass g := by
  unfold mass
  rw [← ENNReal.tsum_add]
  exact ENNReal.tsum_le_tsum fun n => enorm_add_le _ _

theorem value_add {f g : ℤ → ℂ} (hf : mass f ≠ ∞) (hg : mass g ≠ ∞) (x : AddCircle T) :
    value (fun n => f n + g n) x = value f x + value g x := by
  unfold value evaluate
  simp only [add_mul]
  exact (normValue_summable hf x).of_norm.tsum_add (normValue_summable hg x).of_norm

/-- Translation of a row by a signed frequency preserves mass. -/
theorem mass_shift (f : ℤ → ℂ) (j : ℤ) : mass (fun n => f (n - j)) = mass f := by
  unfold mass
  simpa only [Equiv.coe_addRight, sub_eq_add_neg] using
    (Equiv.addRight (-j)).tsum_eq (fun n => ‖f n‖ₑ)

/-- Translation of a row multiplies its evaluation by the corresponding character. -/
theorem value_shift {f : ℤ → ℂ} (hf : mass f ≠ ∞) (j : ℤ) (x : AddCircle T) :
    value (fun n => f (n - j)) x = fourier j x * value f x := by
  unfold value evaluate
  rw [← (Equiv.addRight j).tsum_eq (fun n => f (n - j) * fourier n x)]
  simp only [Equiv.coe_addRight, add_sub_cancel_right, fourier_add]
  simpa only [mul_left_comm, mul_comm] using
    ((normValue_summable hf x).of_norm.tsum_mul_left (fourier j x))

private theorem enorm_natComplex (k : ℕ) : ‖(k : ℂ)‖ₑ = (k : ℝ≥0∞) := by
  rw [← ofReal_norm, Complex.norm_natCast, ENNReal.ofReal_natCast]

private theorem enorm_intComplex (j : ℤ) : ‖(j : ℂ)‖ₑ = (j.natAbs : ℝ≥0∞) := by
  rw [← ofReal_norm, Complex.norm_intCast, ← Int.cast_abs, ← Nat.cast_natAbs, ENNReal.ofReal_natCast]

/-- The analytic Cauchy-product recurrence. The numerical counterpart is
exactly `dividedLaurentPower`, with divisor sequence 1 or k. -/
def dividedPower (a : ℤ → ℂ) (d : ℕ → ℕ) : ℕ → ℤ → ℂ
  | 0 => monomial 0 1
  | k + 1 => fun n => convolution (dividedPower a d k) a n / (d (k + 1) : ℂ)

theorem dividedPower_finite {a : ℤ → ℂ} (ha : mass a ≠ ∞) (d : ℕ → ℕ) (k : ℕ) :
    mass (dividedPower a d k) ≠ ∞ := by
  induction k with
  | zero => simp [dividedPower]
  | succ k ih =>
    simp only [dividedPower, div_eq_mul_inv, mul_comm _ ((d (k + 1) : ℂ)⁻¹), mass_scale]
    exact ENNReal.mul_ne_top (enorm_ne_top) (mass_convolution_finite ih ha)

theorem value_dividedPower_succ {a : ℤ → ℂ} (ha : mass a ≠ ∞) (d : ℕ → ℕ) (k : ℕ)
    (x : AddCircle T) :
    value (dividedPower a d (k + 1)) x =
      value (dividedPower a d k) x * value a x / (d (k + 1) : ℂ) := by
  change value (fun n => convolution (dividedPower a d k) a n / (d (k + 1) : ℂ)) x = _
  let c : ℂ := (d (k + 1) : ℂ)⁻¹
  have row : (fun n => convolution (dividedPower a d k) a n / (d (k + 1) : ℂ)) =
      fun n => c * convolution (dividedPower a d k) a n := by
    funext n
    rw [div_eq_mul_inv, mul_comm]
  rw [row, value_scale _ (mass_convolution_finite (dividedPower_finite ha d k) ha),
      value_convolution (dividedPower_finite ha d k) ha, div_eq_mul_inv, mul_comm]

theorem value_power {a : ℤ → ℂ} (ha : mass a ≠ ∞) (k : ℕ) (x : AddCircle T) :
    value (dividedPower a (fun _ => 1) k) x = value a x ^ k := by
  induction k with
  | zero => simp [dividedPower, fourier_zero, -fourier_apply]
  | succ k ih => simp [value_dividedPower_succ ha, ih, pow_succ]

theorem value_factorialPower {a : ℤ → ℂ} (ha : mass a ≠ ∞) (k : ℕ) (x : AddCircle T) :
    value (dividedPower a id k) x = value a x ^ k / (k.factorial : ℂ) := by
  induction k with
  | zero => simp [dividedPower, fourier_zero, -fourier_apply]
  | succ k ih =>
    simp only [value_dividedPower_succ ha, ih, id_eq, pow_succ, Nat.factorial_succ, Nat.cast_mul]
    rw [div_mul_eq_mul_div, div_div, mul_comm (k.factorial : ℂ)]

/-- Every coefficient of the actual analytic recurrence has the exact
nonnegative recurrence as a majorant, including each factorial division. -/
theorem enorm_dividedPower_le {a : ℤ → ℂ} {A : ℤ → ℝ≥0∞}
    (dom : ∀ n, ‖a n‖ₑ ≤ A n) (d : ℕ → ℕ) (dPos : ∀ k, 0 < d (k + 1)) (k : ℕ) (n : ℤ) :
    ‖dividedPower a d k n‖ₑ ≤ dividedLaurentPower A d k n := by
  induction k generalizing n with
  | zero =>
    by_cases hz : n = 0 <;> simp [dividedPower, dividedLaurentPower, monomial, hz]
  | succ k ih =>
    have nonzero : (d (k + 1) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (dPos k).ne'
    simp only [dividedPower, dividedLaurentPower, div_eq_mul_inv, enorm_mul,
      enorm_inv nonzero, enorm_natComplex]
    exact mul_le_mul' (enorm_convolution_le ih dom n) le_rfl

/-- The linear part of log(1+p′) cancels part of -t p before taking absolute
values, leaving precisely the signed coefficient (n - t) p_n. -/
theorem value_linearCancellation {a : ℤ → ℂ} (t : ℕ)
    (ha : mass a ≠ ∞) (hq : mass (fun n : ℤ => (n : ℂ) * a n) ≠ ∞)
    (x : AddCircle T) :
    value (fun n : ℤ => ((n - (t : ℤ) : ℤ) : ℂ) * a n) x =
      -(t : ℂ) * value a x + value (fun n : ℤ => (n : ℂ) * a n) x := by
  have coefficient (n : ℤ) :
      ((n - (t : ℤ) : ℤ) : ℂ) * a n = -(t : ℂ) * a n + (n : ℂ) * a n := by
    push_cast
    ring
  simp_rw [coefficient]
  rw [value_add (by rw [mass_scale]; exact ENNReal.mul_ne_top enorm_ne_top ha) hq x,
    value_scale _ ha]

/-- The exact first summand of charge (11) majorizes the cancelled linear term. -/
theorem enorm_linearCancellation_le {a : ℤ → ℂ} {A : ℤ → ℝ≥0∞}
    (dom : ∀ n, ‖a n‖ₑ ≤ A n) (t : ℕ) (n : ℤ) :
    ‖((n - (t : ℤ) : ℤ) : ℂ) * a n‖ₑ ≤ ((n - (t : ℤ)).natAbs : ℝ≥0∞) * A n := by
  rw [enorm_mul, enorm_intComplex]
  exact mul_le_mul' le_rfl (dom n)


/-- A retained Taylor summand of log(1+q), starting at power two. -/
def logTailTerm (q : ℤ → ℂ) (k : ℕ) (n : ℤ) : ℂ :=
  ((-1 : ℂ) ^ (k + 3) / ((k + 2 : ℕ) : ℂ)) * dividedPower q (fun _ => 1) (k + 2) n

def logTailCap (Q : ℤ → ℝ≥0∞) (k : ℕ) (n : ℤ) : ℝ≥0∞ :=
  dividedLaurentPower Q (fun _ => 1) (k + 2) n / ((k + 2 : ℕ) : ℝ≥0∞)

theorem enorm_logTailTerm_le {q : ℤ → ℂ} {Q : ℤ → ℝ≥0∞}
    (major : ∀ n, ‖q n‖ₑ ≤ Q n) (k : ℕ) (n : ℤ) :
    ‖logTailTerm q k n‖ₑ ≤ logTailCap Q k n := by
  have nz : ((k + 2 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  unfold logTailTerm logTailCap
  simp only [div_eq_mul_inv, enorm_mul, enorm_pow, enorm_neg, enorm_one, one_pow, one_mul,
    enorm_inv nz, enorm_natComplex]
  rw [mul_comm]
  exact mul_le_mul' (enorm_dividedPower_le major (fun _ => 1) (fun _ => Nat.one_pos) _ _) le_rfl

/-- One weighted Taylor power of the shifted harmonic
w·chi_j·exp(j p); its output reads the actual Laurent index n-j. -/
def harmonicTerm (a : ℤ → ℂ) (j : ℤ) (w : ℂ) (k : ℕ) (n : ℤ) : ℂ :=
  (w * (j : ℂ) ^ k) * dividedPower a id k (n - j)

def harmonicCap (A : ℤ → ℝ≥0∞) (j : ℤ) (W : ℝ≥0∞) (k : ℕ) (n : ℤ) : ℝ≥0∞ :=
  W * ((j.natAbs : ℝ≥0∞) ^ k * dividedLaurentPower A id k (n - j))

theorem enorm_harmonicTerm_le {a : ℤ → ℂ} {A : ℤ → ℝ≥0∞}
    (major : ∀ n, ‖a n‖ₑ ≤ A n) (j : ℤ) {w : ℂ} {W : ℝ≥0∞}
    (weight : ‖w‖ₑ ≤ W) (k : ℕ) (n : ℤ) :
    ‖harmonicTerm a j w k n‖ₑ ≤ harmonicCap A j W k n := by
  simp only [harmonicTerm, harmonicCap, enorm_mul, enorm_pow, enorm_intComplex, mul_assoc]
  exact mul_le_mul' weight (mul_le_mul' le_rfl
    (enorm_dividedPower_le major id (fun i => Nat.succ_pos i) _ _))

/-- The actual logarithm remainder is recovered by summing the Cauchy
powers. Finite total charge justifies the double-series interchange. -/
theorem value_logTail {q : ℤ → ℂ} {Q : ℤ → ℝ≥0∞} (hq : mass q ≠ ∞)
    (major : ∀ n, ‖q n‖ₑ ≤ Q n) (x : AddCircle T)
    (small : ‖value q x‖ < 1)
    (finite : (∑' n : ℤ, ∑' k : ℕ, logTailCap Q k n) ≠ ∞) :
    value (fun n => ∑' k : ℕ, logTailTerm q k n) x = Complex.log (1 + value q x) - value q x := by
  have total : (∑' k : ℕ, mass (logTailTerm q k)) ≠ ∞ := by
    apply ne_top_of_le_ne_top finite
    change (∑' k : ℕ, ∑' n : ℤ, ‖logTailTerm q k n‖ₑ) ≤ _
    rw [ENNReal.tsum_comm (f := fun (k : ℕ) (n : ℤ) => ‖logTailTerm q k n‖ₑ)]
    exact ENNReal.tsum_le_tsum fun n => ENNReal.tsum_le_tsum fun k =>
      enorm_logTailTerm_le major k n
  rw [value_tsum _ total]
  have termValue (k : ℕ) :
      value (logTailTerm q k) x =
      (-1 : ℂ) ^ (k + 3) * value q x ^ (k + 2) / ((k + 2 : ℕ) : ℂ) := by
    unfold logTailTerm
    rw [value_scale _ (dividedPower_finite hq _ _) x, value_power hq]
    ring
  simp_rw [termValue]
  let z := value q x
  let t (k : ℕ) := (-1 : ℂ) ^ (k + 1) * z ^ k / (k : ℂ)
  have sumTaylor : HasSum t (Complex.log (1 + z)) := Complex.hasSum_taylorSeries_log small
  have cutoff := sumTaylor.summable.sum_add_tsum_nat_add 2
  rw [sumTaylor.tsum_eq] at cutoff
  have initial : ∑ k ∈ Finset.range 2, t k = z := by
    rw [Finset.sum_range_succ, Finset.sum_range_one]
    norm_num [t]
  rw [initial] at cutoff
  have tail : (∑' k : ℕ, t (k + 2)) = Complex.log (1 + z) - z :=
    eq_sub_of_add_eq (by simpa only [add_comm] using cutoff)
  exact tail

/-- One actual signed harmonic evaluates its weighted exponential. The
weight is included inside the finite-mass hypothesis, so a zero harmonic
does not require an artificial independent positive bound. -/
theorem value_expHarmonic {a : ℤ → ℂ} {A : ℤ → ℝ≥0∞}
    (ha : mass a ≠ ∞) (major : ∀ n, ‖a n‖ₑ ≤ A n) (j : ℤ) {w : ℂ} {W : ℝ≥0∞}
    (weight : ‖w‖ₑ ≤ W) (x : AddCircle T)
    (finite : (∑' n : ℤ, ∑' k : ℕ, harmonicCap A j W k n) ≠ ∞) :
    value (fun n => ∑' k : ℕ, harmonicTerm a j w k n) x =
      w * fourier j x * Complex.exp ((j : ℂ) * value a x) := by
  have total : (∑' k : ℕ, mass (harmonicTerm a j w k)) ≠ ∞ := by
    apply ne_top_of_le_ne_top finite
    change (∑' k : ℕ, ∑' n : ℤ, ‖harmonicTerm a j w k n‖ₑ) ≤ _
    rw [ENNReal.tsum_comm (f := fun (k : ℕ) (n : ℤ) => ‖harmonicTerm a j w k n‖ₑ)]
    exact ENNReal.tsum_le_tsum fun n => ENNReal.tsum_le_tsum fun k =>
      enorm_harmonicTerm_le major j weight k n
  rw [value_tsum _ total]
  let z := (j : ℂ) * value a x
  have termValue (k : ℕ) :
      value (harmonicTerm a j w k) x = (w * fourier j x) * (z ^ k / (k.factorial : ℂ)) := by
    let F := dividedPower a id k
    have fFinite : mass F ≠ ∞ := dividedPower_finite ha _ _
    have shiftedFinite : mass (fun n => F (n - j)) ≠ ∞ := by rwa [mass_shift]
    unfold harmonicTerm
    rw [value_scale _ shiftedFinite x, value_shift fFinite j x, value_factorialPower ha]
    dsimp [z]
    rw [mul_pow]
    ring
  simp_rw [termValue]
  have expSum := NormedSpace.expSeries_div_hasSum_exp z
  rw [← Complex.exp_eq_exp_ℂ] at expSum
  exact (expSum.mul_left (w * fourier j x)).tsum_eq


end
end KiwiLean.R400.LaurentCauchy
