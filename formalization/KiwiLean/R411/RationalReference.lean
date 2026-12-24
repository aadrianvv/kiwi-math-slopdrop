import KiwiLean.R411.RationalSine
import KiwiLean.R411.KernelEnergy
import KiwiLean.R411.FirstTestTheorem

/-! # A rational alternative for the common factor in the two tests

The rational lower bound on `reference^n` can be used without Stirling
or quadrature. By reflection it requires only `min k (n-k)` factors.
-/

namespace KiwiLean.R411

open Real Finset Spline

variable {n k : ℕ}

def dRatio (n k : ℕ) : ℚ :=
  (n : ℚ) / (n+k : ℚ) *
    ((n+k).factorial * (2:ℚ)^k * k.factorial / ((n-k).factorial * ((2*k).factorial:ℚ)))

def sigmaRatio (n : ℕ) : ℚ := 2^(n-1) * n.factorial

def coeffFloor (m n k : ℕ) : ℚ :=
  ∏ j ∈ range (min k (n-k)), sineLower m n (n-j) / sineUpper m n (j+1)

def referencePowerFloor (m n k : ℕ) : ℚ :=
  (coeffFloor m n k / dRatio n k)^n * sigmaRatio n ^ k

theorem grid_sine_positive (hn : 0 < n) (hk : k ≤ n) (hk' : 0 < k) :
    0 < Real.sin (ang n k) := by
  apply Real.sin_pos_of_pos_of_lt_pi
  · unfold ang; positivity
  · have hh : ang n k ≤ ang n n := by unfold ang; gcongr
    rw [ang_self hn] at hh
    linarith [Real.pi_pos]

theorem coeffFloor_bounds (hn : 0 < n) (hk : k ≤ n) (m : ℕ) :
    0 ≤ (coeffFloor m n k : ℝ) ∧ (coeffFloor m n k : ℝ) ≤ coeff n k := by
  have he : coeff n k = coeff n (min k (n-k)) := by
    rcases le_total k (n-k) with h | h
    · rw [min_eq_left h]
    · rw [min_eq_right h, coeff_reflect hn hk]
  rw [he, coeffFloor, Rat.cast_prod, coeff]
  have hb (j : ℕ) (hj : j ∈ range (min k (n-k))) :
      0 ≤ ((sineLower m n (n-j) / sineUpper m n (j+1) : ℚ) : ℝ) ∧
      ((sineLower m n (n-j) / sineUpper m n (j+1) : ℚ) : ℝ) ≤
        Real.cos (ang n j) / Real.sin (ang n (j+1)) := by
    have := mem_range.mp hj
    have hu := (grid_sine_bounds hn (show j+1 ≤ n by omega) m).2
    have hs := grid_sine_positive hn (show j+1 ≤ n by omega) (by omega)
    have hl := (grid_sine_bounds hn (show n-j ≤ n by omega) m).1
    have hf : 0 ≤ (sineLower m n (n-j) : ℝ) := by unfold sineLower; positivity
    have ha : ang n (n-j) = π/2-ang n j := by
      rw [← ang_self hn]
      unfold ang
      rw [Nat.cast_sub (by omega : j ≤ n), sub_mul]
    rw [ha, Real.sin_pi_div_two_sub] at hl
    rw [Rat.cast_div]
    exact ⟨div_nonneg hf (hs.le.trans hu), (div_le_div_of_nonneg_left hf hs hu).trans
      (div_le_div_of_nonneg_right hl hs.le)⟩
  exact ⟨Finset.prod_nonneg (fun j hj => (hb j hj).1),
    Finset.prod_le_prod₀ (fun j hj => (hb j hj).1) (fun j hj => (hb j hj).2)⟩

theorem referencePowerFloor_le (hn : 0 < n) (hk : k ≤ n) (m : ℕ) :
    (referencePowerFloor m n k : ℝ) ≤ reference n k ^ n := by
  have hd : (dRatio n k : ℝ) = D n k := by unfold dRatio D; push_cast; rfl
  have hs : (sigmaRatio n : ℝ) = sigma n := by unfold sigmaRatio sigma; push_cast; rfl
  have hp : 0 < sigma n := by unfold sigma; positivity
  have hq : 0 < D n k := by unfold D; positivity
  have hb := coeffFloor_bounds hn hk m
  rw [referencePowerFloor, Rat.cast_mul, Rat.cast_pow, Rat.cast_div, Rat.cast_pow, hd, hs,
    reference, mul_div_right_comm, mul_pow, ← Real.rpow_mul_natCast hp.le,
    div_mul_cancel₀ _ (by positivity : (n : ℝ) ≠ 0), Real.rpow_natCast]
  exact mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (div_nonneg hb.1 hq.le) (div_le_div_of_nonneg_right hb.2 hq.le) n)
    (pow_nonneg hp.le _)

/-- A finite certificate for a strict endpoint lower bound from (17).
The only numerical premise involving the target is an inequality in ℚ. -/
theorem first_test_certificate {m : ℕ} (hk : 0 < k) (hn : k+1 < n) {q : ℚ}
    (hfactor : 0 ≤ rationalFactor k (n-k))
    (hcheck : q^n < referencePowerFloor m n k * rationalFactor k (n-k)^n) :
    ∃ f : ℝ → ℝ, Admissible n f ∧ (q : ℝ) < |iteratedDeriv k f 0| / D n k := by
  obtain ⟨f, hf, he⟩ := first_test_rational hk hn
  refine ⟨f, hf, lt_of_lt_of_le ?_ he⟩
  have h0 : 0 < n := by omega
  have hk' : k ≤ n := by omega
  have hc : 0 ≤ (rationalFactor k (n-k) : ℝ) := by exact_mod_cast hfactor
  by_contra! h
  have hu := pow_le_pow_left₀ (mul_nonneg (reference_pos hk' h0).le hc) h n
  rw [mul_pow] at hu
  have ht := (mul_le_mul_of_nonneg_right (referencePowerFloor_le h0 hk' m)
    (pow_nonneg hc n)).trans hu
  exact hcheck.not_ge (by exact_mod_cast ht)

#print axioms referencePowerFloor_le
#print axioms first_test_certificate

end KiwiLean.R411
