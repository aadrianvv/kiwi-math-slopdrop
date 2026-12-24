module

public import Mathlib.MeasureTheory.Function.L2Space

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Occupation clocks for centered walks

The expected gain in absolute value is the expectation of a nonnegative
remainder supported on increments long enough to cross the origin.
Counting the integer translates that can be crossed by a fixed increment
gives a uniform bound using just its first two moments.
-/

@[expose] public section
namespace KiwiLean.P5a

open MeasureTheory

/-- Remainder after subtracting a supporting line to absolute value at `x`. -/
noncomputable def clockRemainder (x y : ℝ) : ℝ :=
  |x + y| - |x| - (if 0 ≤ x then 1 else -1) * y

theorem clockRemainder_nonneg (x y : ℝ) : 0 ≤ clockRemainder x y := by
  unfold clockRemainder
  split
  next hx => rw [abs_of_nonneg hx]; linarith [le_abs_self (x + y)]
  next hx => rw [abs_of_nonpos (le_of_not_ge hx)]; linarith [neg_le_abs (x + y)]

theorem clockRemainder_le (x y : ℝ) : clockRemainder x y ≤ 2 * |y| := by
  unfold clockRemainder
  split <;> linarith [abs_add_le x y, le_abs_self y, neg_le_abs y]

theorem clockRemainder_eq_zero {x y : ℝ} (h : |y| ≤ |x|) :
    clockRemainder x y = 0 := by
  unfold clockRemainder
  split
  next hx =>
    rw [abs_of_nonneg hx] at h ⊢
    rw [abs_of_nonneg (show 0 ≤ x + y by linarith [neg_le_abs y])]
    ring
  next hx =>
    rw [abs_of_nonpos (le_of_not_ge hx)] at h ⊢
    rw [abs_of_nonpos (show x + y ≤ 0 by linarith [le_abs_self y])]
    ring

private theorem card_crossings_le (x y : ℝ) (s : Finset ℤ) :
    ((s.filter fun a : ℤ => |x - a| < |y|).card : ℝ) ≤ 2 * |y| + 1 := by
  have hs : (s.filter fun a : ℤ => |x - a| < |y|) ⊆ Finset.Icc ⌈x - |y|⌉ ⌊x + |y|⌋ := by
    intro a ha
    obtain ⟨h₁, h₂⟩ := abs_lt.mp (Finset.mem_filter.mp ha).2
    exact Finset.mem_Icc.mpr ⟨Int.ceil_le.mpr (by linarith), Int.le_floor.mpr (by linarith)⟩
  refine le_trans (Nat.cast_le.mpr (Finset.card_le_card hs)) ?_
  rw [Int.card_Icc]
  rcases le_total 0 (⌊x + |y|⌋ + 1 - ⌈x - |y|⌉) with h | h
  · rw [← Int.cast_natCast, Int.toNat_of_nonneg h, Int.cast_sub, Int.cast_add, Int.cast_one]
    linarith [Int.floor_le (x + |y|), Int.le_ceil (x - |y|)]
  · rw [Int.toNat_of_nonpos h, Nat.cast_zero]
    linarith [abs_nonneg y]

/-- At most `2|y| + 1` integer translates can contribute, each at cost at most `2|y|`. -/
theorem sum_clockRemainder_le (x y : ℝ) (s : Finset ℤ) :
    ∑ a ∈ s, clockRemainder (x - a) y ≤ 4 * y ^ 2 + 2 * |y| := by
  let t := s.filter fun a : ℤ => |x - a| < |y|
  calc
    _ = ∑ a ∈ t, clockRemainder (x - a) y := by
      symm
      apply Finset.sum_filter_of_ne
      exact fun _ _ h => lt_of_not_ge (fun h' => h (clockRemainder_eq_zero h'))
    _ ≤ ∑ _a ∈ t, 2 * |y| := Finset.sum_le_sum (fun _ _ => clockRemainder_le _ _)
    _ = (t.card : ℝ) * (2 * |y|) := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (2 * |y| + 1) * (2 * |y|) :=
      mul_le_mul_of_nonneg_right (card_crossings_le x y s) (by positivity)
    _ = _ := by rw [← sq_abs y]; ring

variable {Ω : Type*} [MeasurableSpace Ω]

/-- Expected gain in absolute value for an increment `X` from position `x`. -/
noncomputable def clock (μ : Measure Ω) (X : Ω → ℝ) (x : ℝ) : ℝ :=
  (∫ ω, |x + X ω| ∂μ) - |x|

variable {μ : Measure Ω} [IsProbabilityMeasure μ] {X : Ω → ℝ}

private theorem integrable_shift_abs (hX : Integrable X μ) (x : ℝ) :
    Integrable (fun ω => |x + X ω|) μ :=
  ((integrable_const x).add hX).abs

theorem integrable_clockRemainder (hX : Integrable X μ) (x : ℝ) :
    Integrable (fun ω => clockRemainder x (X ω)) μ :=
  ((integrable_shift_abs hX x).sub (integrable_const |x|)).sub (hX.const_mul _)

theorem clock_eq_integral_remainder (hX : Integrable X μ) (hμ : ∫ ω, X ω ∂μ = 0) (x : ℝ) :
    clock μ X x = ∫ ω, clockRemainder x (X ω) ∂μ := by
  unfold clock clockRemainder
  rw [integral_sub (f := fun ω => |x + X ω| - |x|)
    ((integrable_shift_abs hX x).sub (integrable_const |x|)) (hX.const_mul _),
    integral_sub (integrable_shift_abs hX x) (integrable_const |x|), integral_const_mul, hμ]
  simp

theorem clock_nonneg (hX : Integrable X μ) (hμ : ∫ ω, X ω ∂μ = 0) (x : ℝ) :
    0 ≤ clock μ X x := by
  rw [clock_eq_integral_remainder hX hμ]
  exact integral_nonneg (fun _ => clockRemainder_nonneg _ _)

theorem clock_le (hX : Integrable X μ) (x : ℝ) :
    clock μ X x ≤ ∫ ω, |X ω| ∂μ := by
  have h := integral_mono (g := fun ω => |x| + |X ω|) (integrable_shift_abs hX x)
    ((integrable_const |x|).add hX.abs)
    (fun ω => abs_add_le x (X ω))
  rw [integral_add (integrable_const |x|) hX.abs] at h
  simp only [integral_const, probReal_univ, one_smul] at h
  unfold clock
  linarith

/-- Uniform bound for every finite set of integer translates. -/
theorem sum_clock_le (hX : MemLp X 2 μ) (hμ : ∫ ω, X ω ∂μ = 0) (x : ℝ) (s : Finset ℤ) :
    ∑ a ∈ s, clock μ X (x - a) ≤ 4 * (∫ ω, X ω ^ 2 ∂μ) + 2 * ∫ ω, |X ω| ∂μ := by
  have h := hX.integrable (by norm_num)
  have hi : ∀ a ∈ s, Integrable (fun ω => clockRemainder (x - a) (X ω)) μ :=
    fun a _ => integrable_clockRemainder h _
  simp_rw [clock_eq_integral_remainder h hμ]
  rw [← integral_finsetSum s hi, ← integral_const_mul, ← integral_const_mul,
    ← integral_add (hX.integrable_sq.const_mul 4) (h.abs.const_mul 2)]
  exact integral_mono (integrable_finsetSum s hi)
    ((hX.integrable_sq.const_mul 4).add (h.abs.const_mul 2))
    (fun ω => sum_clockRemainder_le x (X ω) s)

theorem summable_clock (hX : MemLp X 2 μ) (hμ : ∫ ω, X ω ∂μ = 0) (x : ℝ) :
    Summable (fun a : ℤ => clock μ X (x - a)) :=
  summable_of_sum_le (fun _ => clock_nonneg (hX.integrable (by norm_num)) hμ _)
    (sum_clock_le hX hμ x)

theorem tsum_clock_le (hX : MemLp X 2 μ) (hμ : ∫ ω, X ω ∂μ = 0) (x : ℝ) :
    ∑' a : ℤ, clock μ X (x - a) ≤
      4 * (∫ ω, X ω ^ 2 ∂μ) + 2 * ∫ ω, |X ω| ∂μ :=
  (summable_clock hX hμ x).tsum_le_of_sum_le (sum_clock_le hX hμ x)

theorem clock_add_bound (hX : Integrable X μ) (x y : ℝ) :
    clock μ X x ≤ clock μ X y + 2 * |x - y| := by
  have h := integral_mono (g := fun ω => |y + X ω| + |x - y|)
    (integrable_shift_abs hX x) ((integrable_shift_abs hX y).add (integrable_const |x - y|))
    (fun ω => by
      change |x + X ω| ≤ |y + X ω| + |x - y|
      have hu := abs_sub_abs_le_abs_sub (x + X ω) (y + X ω)
      rw [add_sub_add_right_eq_sub] at hu
      linarith)
  rw [integral_add (integrable_shift_abs hX y) (integrable_const |x - y|)] at h
  simp only [integral_const, probReal_univ, one_smul] at h
  have hy := abs_sub_abs_le_abs_sub y x
  rw [abs_sub_comm y x] at hy
  unfold clock
  linarith

theorem lipschitzWith_clock (hX : Integrable X μ) : LipschitzWith 2 (clock μ X) := by
  apply LipschitzWith.of_le_add_mul
  intro x y
  simpa [Real.dist_eq] using clock_add_bound hX x y

theorem clock_zero (μ : Measure Ω) (X : Ω → ℝ) :
    clock μ X 0 = ∫ ω, |X ω| ∂μ := by simp [clock]

theorem clock_zero_pos (hX : MemLp X 2 μ) (hpos : 0 < ∫ ω, X ω ^ 2 ∂μ) :
    0 < clock μ X 0 := by
  rw [clock_zero]
  refine lt_of_le_of_ne (integral_nonneg (fun _ => abs_nonneg _)) fun h => ?_
  have ha := (integral_eq_zero_iff_of_nonneg (fun _ => abs_nonneg _)
    (hX.integrable (by norm_num)).abs).mp h.symm
  apply hpos.ne'
  apply integral_eq_zero_of_ae
  filter_upwards [ha] with ω hω
  change |X ω| = 0 at hω
  simp [abs_eq_zero.mp hω]

/-- A single positive dilation of a nondegenerate increment gives a clock
bounded below by one on the entire interval `[-2,2]`. -/
theorem exists_clock_scale (hX : MemLp X 2 μ) (hμ : ∫ ω, X ω ∂μ = 0)
    (hpos : 0 < ∫ ω, X ω ^ 2 ∂μ) :
    ∃ c : ℝ, 0 < c ∧ MemLp (fun ω => c * X ω) 2 μ ∧
      (∫ ω, c * X ω ∂μ) = 0 ∧ (0 < ∫ ω, (c * X ω) ^ 2 ∂μ) ∧
      ∀ x : ℝ, |x| ≤ 2 → 1 ≤ clock μ (fun ω => c * X ω) x := by
  let c := 5 / clock μ X 0
  have h₀ := clock_zero_pos hX hpos
  have hc : 0 < c := div_pos (by norm_num) h₀
  refine ⟨c, hc, hX.const_mul c, ?_, ?_, ?_⟩
  · rw [integral_const_mul, hμ, mul_zero]
  · simp_rw [mul_pow, integral_const_mul]
    exact mul_pos (pow_pos hc _) hpos
  · intro x hx
    have h : clock μ (fun ω => c * X ω) 0 = 5 := by
      rw [clock_zero]
      simp_rw [abs_mul, abs_of_pos hc, integral_const_mul]
      rw [← clock_zero, div_mul_cancel₀ _ h₀.ne']
    have hl := clock_add_bound ((hX.const_mul c).integrable (by norm_num)) 0 x
    rw [h, zero_sub, abs_neg] at hl
    linarith

/-- A pointwise bound used to localize the optimizing path. -/
theorem abs_mul_clock_le (hX : MemLp X 2 μ) (hμ : ∫ ω, X ω ∂μ = 0) (x : ℝ) :
    |x| * clock μ X x ≤ 2 * ∫ ω, X ω ^ 2 ∂μ := by
  have h := hX.integrable (by norm_num)
  rw [clock_eq_integral_remainder h hμ, ← integral_const_mul, ← integral_const_mul]
  apply integral_mono ((integrable_clockRemainder h x).const_mul |x|)
    (hX.integrable_sq.const_mul 2)
  intro ω
  change |x| * clockRemainder x (X ω) ≤ 2 * X ω ^ 2
  rcases le_total |X ω| |x| with hle | hle
  · rw [clockRemainder_eq_zero hle, mul_zero]
    positivity
  · calc
      _ ≤ |X ω| * (2 * |X ω|) :=
        mul_le_mul hle (clockRemainder_le _ _) (clockRemainder_nonneg _ _) (abs_nonneg _)
      _ = _ := by rw [← sq_abs (X ω)]; ring

end KiwiLean.P5a
