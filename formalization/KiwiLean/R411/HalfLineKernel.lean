import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! # The finite trigonometric kernel of the Karlin half-line test

This file proves the coefficient recurrence behind (14) of R411's finite-order
completion, with the actual coefficients on the half-quadrant Chebyshev grid.
These are finite algebraic statements, not an assertion of the endpoint theorem.
-/

namespace KiwiLean.R411

open Finset
open scoped BigOperators

/-- The angular grid, indexed from zero through `n`. -/
noncomputable def ang (n j : ℕ) : ℝ := (j : ℝ) * (Real.pi / (2 * n))

private theorem ang_strict {n : ℕ} (hn : 0 < n) : StrictMono (ang n) := by
  intro i j hij
  have ha : 0 < Real.pi / (2 * (n : ℝ)) := by positivity
  exact mul_lt_mul_of_pos_right (by exact_mod_cast hij) ha

private theorem ang_nonneg (n j : ℕ) : 0 ≤ ang n j := by unfold ang; positivity

@[simp] theorem ang_zero (n : ℕ) : ang n 0 = 0 := by simp [ang]

theorem ang_self {n : ℕ} (hn : 0 < n) : ang n n = Real.pi / 2 := by
  unfold ang
  have h : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  field_simp

private theorem cos_ang_pos {n i : ℕ} (hi : i < n) : 0 < Real.cos (ang n i) := by
  have hn : 0 < n := by omega
  apply Real.cos_pos_of_mem_Ioo
  constructor
  · linarith [ang_nonneg n i, Real.pi_pos]
  · simpa only [ang_self hn] using ang_strict hn hi

private theorem sin_ang_pos {n j : ℕ} (hj : 0 < j) (hjn : j ≤ n) :
    0 < Real.sin (ang n j) := by
  have hn : 0 < n := by omega
  apply Real.sin_pos_of_pos_of_lt_pi
  · simpa only [ang_zero] using ang_strict hn hj
  · have h := (ang_strict hn).monotone hjn
    rw [ang_self hn] at h
    linarith [Real.pi_pos]

/-- The positive trigonometric coefficients of the half-line test. -/
noncomputable def coeff (n i : ℕ) : ℝ :=
  ∏ j ∈ range i, Real.cos (ang n j) / Real.sin (ang n (j+1))

@[simp] theorem coeff_zero (n : ℕ) : coeff n 0 = 1 := by simp [coeff]

theorem coeff_pos {n i : ℕ} (hi : i ≤ n) : 0 < coeff n i := by
  apply Finset.prod_pos
  intro j hj
  have hj' := Finset.mem_range.mp hj
  exact div_pos (cos_ang_pos (by omega)) (sin_ang_pos (by omega) (by omega))

theorem coeff_step {n i : ℕ} (hi : i < n) :
    coeff n (i+1) * Real.sin (ang n (i+1)) = coeff n i * Real.cos (ang n i) := by
  have h := (sin_ang_pos (by omega : 0 < i + 1) (by omega : i + 1 ≤ n)).ne'
  simp only [coeff, prod_range_succ]
  field_simp

theorem coeff_self {n : ℕ} (hn : 0 < n) : coeff n n = 1 := by
  have hprod :
      (∏ j ∈ range n, Real.cos (ang n j)) =
        ∏ j ∈ range n, Real.sin (ang n (j+1)) := by
    conv_rhs => rw [← prod_range_reflect (fun j => Real.sin (ang n (j+1))) n]
    apply Finset.prod_congr rfl
    intro j hj
    have hj' := Finset.mem_range.mp hj
    have hid : n - 1 - j + 1 = n - j := by omega
    rw [hid]
    have heq : ang n (n-j) = Real.pi/2 - ang n j := by
      conv_rhs => rw [← ang_self hn]
      simp only [ang, Nat.cast_sub (by omega : j ≤ n)]
      ring
    rw [heq, Real.sin_pi_div_two_sub]
  have hpos : 0 < ∏ j ∈ range n, Real.sin (ang n (j+1)) := by
    apply Finset.prod_pos
    intro j hj
    have := Finset.mem_range.mp hj
    exact sin_ang_pos (by omega) (by omega)
  simp only [coeff, Finset.prod_div_distrib, hprod, div_self hpos.ne']

/-- Kernel in (14). Its last column vanishes, including the corner `(0,n)`. -/
noncomputable def kernel (n i j : ℕ) : ℝ :=
  Real.cos (ang n i) * Real.cos (ang n j) / Real.cos (ang n i - ang n j)

@[simp] theorem kernel_last {n : ℕ} (hn : 0 < n) (i : ℕ) : kernel n i n = 0 := by
  simp [kernel, ang_self hn]

@[simp] theorem kernel_row0 {n j : ℕ} (hj : j < n) : kernel n 0 j = 1 := by
  simp [kernel, (cos_ang_pos hj).ne']

@[simp] theorem kernel_col0 {n i : ℕ} (hi : i < n) : kernel n i 0 = 1 := by
  simp [kernel, (cos_ang_pos hi).ne']

/-- The coefficient cancellation `Nᵢ₊₁,ⱼ₊₁ + Nᵢⱼ = bᵢ₊₁ bⱼ₊₁`. -/
theorem kernel_step {n i j : ℕ} (hi : i+1 < n) (hj : j < n) :
    coeff n (i+1) * coeff n (j+1) * kernel n (i+1) (j+1) +
      coeff n i * coeff n j * kernel n i j = coeff n (i+1) * coeff n (j+1) := by
  have hn : 0 < n := by omega
  have hd : 0 < Real.cos (ang n i - ang n j) := by
    apply Real.cos_pos_of_mem_Ioo
    have h1 := ang_strict hn (show i < n by omega)
    have h2 := ang_strict hn hj
    rw [ang_self hn] at h1 h2
    constructor <;> linarith [ang_nonneg n i, ang_nonneg n j]
  have shift : ang n (i+1) - ang n (j+1) = ang n i - ang n j := by
    simp only [ang, Nat.cast_add, Nat.cast_one]; ring
  have hs : (coeff n (i+1) * Real.sin (ang n (i+1))) *
            (coeff n (j+1) * Real.sin (ang n (j+1))) =
            (coeff n i * Real.cos (ang n i)) * (coeff n j * Real.cos (ang n j)) := by
    rw [coeff_step (by omega : i < n), coeff_step hj]
  have ht := Real.cos_sub (ang n (i+1)) (ang n (j+1))
  rw [shift] at ht
  simp only [kernel, shift]
  field_simp [hd.ne']
  rw [ht]
  linear_combination -hs


/-- The non-normalized coefficients in the numerator of (14). -/
noncomputable def numCoeff (n i j : ℕ) : ℝ := coeff n i * coeff n j * kernel n i j

/-- The polynomial denominator evaluated at a real Laplace argument. -/
noncomputable def denom (n : ℕ) (z : ℝ) := ∑ j ∈ range (n+1), coeff n j * z^j

noncomputable def numer (n i : ℕ) (z : ℝ) := ∑ j ∈ range (n+1), numCoeff n i j * z^j

theorem denom_pos {n : ℕ} {z : ℝ} (hz : 0 ≤ z) : 0 < denom n z := by
  apply Finset.sum_pos'
  · intro j hj
    have := Finset.mem_range.mp hj
    exact mul_nonneg (coeff_pos (by omega)).le (pow_nonneg hz _)
  · refine ⟨0, Finset.mem_range.mpr (by omega), ?_⟩
    simp

theorem numer_zero {n : ℕ} (hn : 0 < n) (z : ℝ) : numer n 0 z = denom n z - z^n := by
  unfold numer denom
  rw [sum_range_succ, sum_range_succ]
  simp only [numCoeff, coeff_zero, one_mul, kernel_last hn, mul_zero, zero_mul,
    add_zero, coeff_self hn, add_sub_cancel_right]
  apply Finset.sum_congr rfl
  intro j hj
  rw [kernel_row0 (Finset.mem_range.mp hj), mul_one]

theorem numer_recurrence {n i : ℕ} (hi : i+1 < n) (z : ℝ) :
    numer n (i+1) z + z * numer n i z = coeff n (i+1) * denom n z := by
  have hn : 0 < n := by omega
  have hs : (∑ j ∈ range n, (numCoeff n (i+1) (j+1) * z^(j+1) +
               z * (numCoeff n i j * z^j))) =
             ∑ j ∈ range n, coeff n (i+1) * (coeff n (j+1) * z^(j+1)) := by
    apply Finset.sum_congr rfl
    intro j hj
    have h := kernel_step hi (Finset.mem_range.mp hj)
    change numCoeff n (i+1) (j+1) + numCoeff n i j = _ at h
    linear_combination z^(j+1) * h
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at hs
  have hleft := Finset.sum_range_succ' (fun j => numCoeff n (i+1) j * z^j) n
  have hmid := Finset.sum_range_succ (fun j => numCoeff n i j * z^j) n
  have hright := Finset.sum_range_succ' (fun j => coeff n j * z^j) n
  change _ = _ at hleft hmid hright
  unfold numer denom
  rw [hleft, hmid, hright]
  have hz0 : numCoeff n (i+1) 0 = coeff n (i+1) := by simp [numCoeff, kernel_col0 hi]
  have hzn : numCoeff n i n = 0 := by simp [numCoeff, hn]
  simp only [hz0, hzn, zero_mul, pow_zero, coeff_zero, mul_one, add_zero, mul_add]
  linarith only [hs]

/-- Algebraic Laplace jets of the extremal half-line modes, specified by their
initial Laplace transform and the integration-by-parts recurrence of the draft. -/
noncomputable def laplaceJet (n : ℕ) (z : ℝ) : ℕ → ℝ
  | 0 => 1 - z^n / denom n z
  | i+1 => coeff n (i+1) - z * laplaceJet n z i

theorem laplaceJet_mul_denom {n i : ℕ} (hi : i < n) {z : ℝ} (hz : 0 ≤ z) :
    laplaceJet n z i * denom n z = numer n i z := by
  induction i with
  | zero =>
    rw [numer_zero hi, laplaceJet, sub_mul, one_mul, div_mul_cancel₀ _ (denom_pos hz).ne']
  | succ i ih =>
    rw [laplaceJet, sub_mul, mul_assoc, ih (by omega)]
    linarith only [numer_recurrence hi z]

/-- Finite coefficient identity, (14), including the removable last column. -/
theorem normalized_laplaceJet {n i : ℕ} (hi : i < n) {z : ℝ} (hz : 0 ≤ z) :
    laplaceJet n z i / coeff n i =
      (∑ j ∈ range (n+1), (coeff n j * z^j) * kernel n i j) / denom n z := by
  apply (div_eq_div_iff (coeff_pos hi.le).ne' (denom_pos hz).ne').2
  rw [laplaceJet_mul_denom hi hz, numer, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro j _
  unfold numCoeff
  ring

private theorem ang_mem {n i : ℕ} (hi : i < n) :
    ang n i ∈ Set.Ioo (-(Real.pi/2)) (Real.pi/2) := by
  have hn : 0 < n := by omega
  constructor
  · linarith [ang_nonneg n i, Real.pi_pos]
  · simpa only [ang_self hn] using ang_strict hn hi

private theorem tan_ang_nonneg {n i : ℕ} (hi : i < n) : 0 ≤ Real.tan (ang n i) :=
  Real.tan_nonneg_of_nonneg_of_le_pi_div_two (ang_nonneg n i) (ang_mem hi).2.le

theorem kernel_tan {n i j : ℕ} (hi : i < n) (hj : j < n) :
    kernel n i j = 1 / (1 + Real.tan (ang n i) * Real.tan (ang n j)) := by
  have hx := tan_ang_nonneg hi
  have hy := tan_ang_nonneg hj
  have hd : 0 < Real.cos (ang n i - ang n j) := by
    apply Real.cos_pos_of_mem_Ioo
    constructor <;> linarith [(ang_mem hi).2, (ang_mem hj).2, ang_nonneg n i, ang_nonneg n j]
  unfold kernel
  apply (div_eq_div_iff hd.ne' (by positivity)).2
  simp only [Real.tan_eq_sin_div_cos, Real.cos_sub]
  field_simp [(cos_ang_pos hi).ne', (cos_ang_pos hj).ne']

theorem kernel_antitone {n i k j : ℕ} (hik : i ≤ k) (hk : k < n) (hj : j ≤ n) :
    kernel n k j ≤ kernel n i j := by
  have hn : 0 < n := by omega
  have hi : i < n := by omega
  rcases hj.eq_or_lt with rfl | hj
  · simp [hn]
  · rw [kernel_tan hk hj, kernel_tan hi hj]
    apply one_div_le_one_div_of_le
    · have h := mul_nonneg (tan_ang_nonneg hi) (tan_ang_nonneg hj)
      linarith
    · have h := Real.strictMonoOn_tan.monotoneOn (ang_mem hi) (ang_mem hk)
          ((ang_strict hn).monotone hik)
      exact add_le_add_right (mul_le_mul_of_nonneg_right h (tan_ang_nonneg hj)) 1

/-- The normalized jets decrease as the derivative index increases. -/
theorem laplaceJet_antitone_index {n i k : ℕ} (hik : i ≤ k) (hk : k < n)
    {z : ℝ} (hz : 0 ≤ z) :
    laplaceJet n z k / coeff n k ≤ laplaceJet n z i / coeff n i := by
  have hi : i < n := by omega
  rw [normalized_laplaceJet hk hz, normalized_laplaceJet hi hz]
  apply div_le_div_of_nonneg_right _ (denom_pos hz).le
  apply Finset.sum_le_sum
  intro j hj
  have hjn : j ≤ n := by have := Finset.mem_range.mp hj; omega
  exact mul_le_mul_of_nonneg_left (kernel_antitone hik hk hjn)
    (mul_nonneg (coeff_pos hjn).le (pow_nonneg hz _))

/-- The two-sided rational squeeze (15) with its actual sine-ratio coefficients.
No monotonicity of the test jets or unproved coefficient identities are inputs. -/
theorem laplaceJet_squeeze {n i : ℕ} (hi : i+2 < n) {z : ℝ} (hz : 0 ≤ z) :
    1 / (1 + z * (coeff n (i+1) / coeff n (i+2))) ≤
        laplaceJet n z (i+1) / coeff n (i+1) ∧
    laplaceJet n z (i+1) / coeff n (i+1) ≤
        1 / (1 + z * (coeff n i / coeff n (i+1))) := by
  let f (j : ℕ) := laplaceJet n z j / coeff n j
  have fc (j : ℕ) (hj : j+1 < n) :
      f (j+1) = 1 - (z * (coeff n j / coeff n (j+1))) * f j := by
    dsimp [f]
    rw [laplaceJet]
    field_simp [(coeff_pos (show j ≤ n by omega)).ne', (coeff_pos hj.le).ne']
  have hb (j : ℕ) (hj : j+1 < n) : f (j+1) ≤ f j :=
    laplaceJet_antitone_index (by omega) hj hz
  have rnn : 0 ≤ z * (coeff n i / coeff n (i+1)) :=
    mul_nonneg hz (div_nonneg (coeff_pos (by omega)).le (coeff_pos (by omega)).le)
  have snn : 0 ≤ z * (coeff n (i+1) / coeff n (i+2)) :=
    mul_nonneg hz (div_nonneg (coeff_pos (by omega)).le (coeff_pos (by omega)).le)
  change 1 / _ ≤ f (i+1) ∧ f (i+1) ≤ 1 / _
  constructor
  · apply (div_le_iff₀ (by linarith only [snn])).2
    nlinarith only [fc (i+1) hi, hb (i+1) hi]
  · apply (le_div_iff₀ (by linarith only [rnn])).2
    nlinarith only [fc i (by omega), mul_le_mul_of_nonneg_left (hb i (by omega)) rnn]

#print axioms normalized_laplaceJet
#print axioms laplaceJet_squeeze

end KiwiLean.R411
