import KiwiLean.R400.CyclicMajorant

/-!
# Ordered rational exponential bounds on the original thousandth grid

The outward Taylor polynomial need not be treated as transparently
monotone. Its error is much smaller than the growth of the real
exponential across one nonzero step on the grid. This proves that
widening an original shift interval only increases its harmonic factors.
-/
set_option autoImplicit false

namespace KiwiLean.R400.MajorantEnvelope

private theorem sum_range_list_eq (f : ℕ → ℚ) (n : ℕ) :
    ((List.range n).map f).sum = ∑ j ∈ Finset.range n, f j := by
  induction n with
  | zero => simp
  | succ n ih => rw [List.range_succ, List.map_append, List.sum_append, ih, Finset.sum_range_succ]; simp

/-- The actual rational exponential enclosure overshoots by a fixed
tiny margin on the whole certified range. -/
theorem expUpperRational_overshoot {x : ℚ} (bounded : |x| ≤ 4) :
    (expUpperRational x : ℝ) ≤ Real.exp (x : ℝ) + 1 / 256000 := by
  let realX : ℝ := x
  let polynomial : ℝ := ∑ j ∈ Finset.range 36, realX ^ j / (j.factorial : ℝ)
  have realBound : |realX| ≤ 4 := by
    change |(x : ℝ)| ≤ _
    exact_mod_cast bounded
  have taylorInput : ‖(realX : ℂ)‖ / ((36 : ℕ).succ : ℝ) ≤ 1 / 2 := by
    rw [Complex.norm_real, Real.norm_eq_abs]
    norm_num
    linarith
  have taylor := Complex.exp_bound' (x := (realX : ℂ)) (n := 36) taylorInput
  have polynomialCast : (polynomial : ℂ) =
      ∑ j ∈ Finset.range 36, (realX : ℂ) ^ j / (j.factorial : ℂ) := by
    change Complex.ofRealHom (∑ j ∈ Finset.range 36, realX ^ j / (j.factorial : ℝ)) = _
    rw [map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    change ((realX ^ j / (j.factorial : ℝ) : ℝ) : ℂ) = _
    push_cast
    rfl
  rw [← polynomialCast, ← Complex.ofReal_exp, ← Complex.ofReal_sub, Complex.norm_real,
    Real.norm_eq_abs] at taylor
  simp only [Complex.norm_real, Real.norm_eq_abs] at taylor
  have errorEq : |realX| ^ 36 / ((36 : ℕ).factorial : ℝ) * 2 =
      2 * |realX| ^ 36 / ((36 : ℕ).factorial : ℝ) := by ring
  rw [errorEq] at taylor
  have errorBound : 2 * |realX| ^ 36 / ((36 : ℕ).factorial : ℝ) ≤ 1 / 512000 := by
    calc
      _ ≤ 2 * (4 : ℝ) ^ 36 / ((36 : ℕ).factorial : ℝ) :=
        div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) realBound _) (by norm_num))
          (by positivity)
      _ ≤ _ := by norm_num [Nat.factorial]
  have castExact : (expUpperRational x : ℝ) =
      polynomial + 2 * |realX| ^ 36 / ((36 : ℕ).factorial : ℝ) := by
    unfold expUpperRational polynomial realX
    rw [sum_range_list_eq]
    push_cast
    ring
  have diff := (neg_le_abs (Real.exp realX - polynomial)).trans taylor
  rw [castExact]
  change _ ≤ Real.exp realX + _
  linarith

private theorem exp_neg_four_lower : (1 / 256 : ℝ) ≤ Real.exp (-4) := by
  have half : (1 / 2 : ℝ) ≤ Real.exp (-1 / 2) := by
    linarith [Real.add_one_le_exp (-1 / 2 : ℝ)]
  calc
    _ = (1 / 2 : ℝ) ^ 8 := by norm_num
    _ ≤ Real.exp (-1 / 2) ^ 8 := pow_le_pow_left₀ (by norm_num) half _
    _ = _ := by
      rw [← Real.exp_nat_mul]
      congr 1
      norm_num

/-- One nonzero grid step dominates the certified enclosure overshoot. -/
theorem expUpperRational_mono_of_gap {x y : ℚ} (hx : |x| ≤ 4) (hy : |y| ≤ 4)
    (gap : x + 1 / 1000 ≤ y) : expUpperRational x ≤ expUpperRational y := by
  have hxreal : |(x : ℝ)| ≤ 4 := by exact_mod_cast hx
  have gapReal : (x : ℝ) + 1 / 1000 ≤ (y : ℝ) := by
    have castGap : ((x + (1 : ℚ) / 1000 : ℚ) : ℝ) ≤ (y : ℝ) := by exact_mod_cast gap
    push_cast at castGap
    exact castGap
  have expLower : (1 / 256 : ℝ) ≤ Real.exp (x : ℝ) :=
    exp_neg_four_lower.trans (Real.exp_le_exp.mpr (abs_le.mp hxreal).1)
  have step : (1 / 256000 : ℝ) ≤ Real.exp (x : ℝ) * ((y : ℝ) - (x : ℝ)) := by
    calc
      _ = (1 / 256 : ℝ) * (1 / 1000) := by norm_num
      _ ≤ _ := mul_le_mul expLower (by linarith) (by norm_num) (Real.exp_nonneg _)
  have grow : Real.exp (x : ℝ) + Real.exp (x : ℝ) * ((y : ℝ) - (x : ℝ)) ≤ Real.exp (y : ℝ) := by
    calc
      _ = Real.exp (x : ℝ) * (((y : ℝ) - (x : ℝ)) + 1) := by ring
      _ ≤ Real.exp (x : ℝ) * Real.exp ((y : ℝ) - (x : ℝ)) :=
        mul_le_mul_of_nonneg_left (Real.add_one_le_exp _) (Real.exp_nonneg _)
      _ = _ := by
        rw [← Real.exp_add]
        congr 1
        ring
  have bound : (expUpperRational x : ℝ) ≤ (expUpperRational y : ℝ) := by
    calc
      _ ≤ Real.exp (x : ℝ) + 1 / 256000 := expUpperRational_overshoot hx
      _ ≤ Real.exp (y : ℝ) := by linarith only [step, grow]
      _ ≤ _ := expUpperRational_sound hy
  exact_mod_cast bound

/-- Monotonicity on the exact integer-over-1000 grid, with no claim
about evaluating intermediate rational points by the old polynomial. -/
theorem expUpperRational_mono_on_grid {a b : ℤ} (ordered : a ≤ b)
    (ha : |(a : ℚ) / 1000| ≤ 4) (hb : |(b : ℚ) / 1000| ≤ 4) :
    expUpperRational ((a : ℚ) / 1000) ≤ expUpperRational ((b : ℚ) / 1000) := by
  by_cases equal : a = b
  · rw [equal]
  · have diff : a + 1 ≤ b := by omega
    have diffQ : (a : ℚ) + 1 ≤ (b : ℚ) := by exact_mod_cast diff
    exact expUpperRational_mono_of_gap ha hb (by linarith)

theorem scaledCeil_mono : Monotone scaledCeil := by
  intro x y h
  apply Int.toNat_le_toNat
  apply Rat.ceil_le_iff.mpr
  exact (mul_le_mul_of_nonneg_left h (show (0 : ℚ) ≤ majorantScale from Nat.cast_nonneg _)).trans
    Rat.le_ceil

/-- Every harmonic argument in a window within the source range remains
in the polynomial's certified interval. -/
theorem expArgument_abs_le {lo hi : ℤ} (lower : -323 ≤ lo) (ordered : lo ≤ hi)
    (upper : hi ≤ 323) {n : ℕ} (small : n ≤ 10) (negative : Bool) :
    |expArgument lo hi n negative| ≤ 4 := by
  have ends : |((if negative then -lo else hi : ℤ) : ℚ)| ≤ 323 := by
    have bound : |(if negative then -lo else hi : ℤ)| ≤ 323 := by
      cases negative <;> simp only [Bool.false_eq_true, ↓reduceIte, abs_le] <;> omega
    exact_mod_cast bound
  have count : (n : ℚ) ≤ 10 := by exact_mod_cast small
  have estimate : (n : ℚ) * |((if negative then -lo else hi : ℤ) : ℚ)| ≤ (10 : ℚ) * 323 :=
    mul_le_mul count ends (abs_nonneg _) (by norm_num)
  unfold expArgument
  rw [abs_div, abs_mul, abs_of_nonneg (Nat.cast_nonneg _), abs_of_nonneg (by norm_num : (0 : ℚ) ≤ 1000)]
  apply (div_le_iff₀ (by norm_num : (0 : ℚ) < 1000)).2
  linarith

private theorem expArgument_eq_grid (lo hi : ℤ) (n : ℕ) (negative : Bool) :
    expArgument lo hi n negative = (((n : ℤ) * (if negative then -lo else hi) : ℤ) : ℚ) / 1000 := by
  simp [expArgument]

/-- Outward integer rounding preserves the monotonic harmonic factor
under widening. The positivity/ordering assumptions are exact endpoints. -/
theorem exponentialFactor_le_of_widen {L lo hi H : ℤ}
    (lowEnd : -323 ≤ L) (low : L ≤ lo) (ordered : lo ≤ hi) (high : hi ≤ H) (highEnd : H ≤ 323)
    {n : ℕ} (small : n ≤ 10) (negative : Bool) :
    scaledCeil (expUpperRational (expArgument lo hi n negative)) ≤
      scaledCeil (expUpperRational (expArgument L H n negative)) := by
  have innerBound := expArgument_abs_le (lowEnd.trans low) ordered (high.trans highEnd) small negative
  have outerBound := expArgument_abs_le lowEnd (low.trans (ordered.trans high)) highEnd small negative
  rw [expArgument_eq_grid lo hi n negative] at innerBound ⊢
  rw [expArgument_eq_grid L H n negative] at outerBound ⊢
  apply scaledCeil_mono
  apply expUpperRational_mono_on_grid _ innerBound outerBound
  apply mul_le_mul_of_nonneg_left _ (Int.natCast_nonneg n)
  cases negative
  · simpa using high
  · simpa using neg_le_neg low

end KiwiLean.R400.MajorantEnvelope

#print axioms KiwiLean.R400.MajorantEnvelope.exponentialFactor_le_of_widen
