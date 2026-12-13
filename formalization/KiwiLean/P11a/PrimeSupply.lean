import KiwiLean.P11a.PrimeReciprocal
import KiwiLean.P16a.SharpTheta
import PrimeNumberTheoremAnd.MediumPNT

/-! Prime supply for the last factor in the two lower-bound constructions. -/

namespace KiwiLean.P11a

open Filter Finset

/-- The dyadic prime count is bounded below by (X/(4\log X)) for
all sufficiently large real (X). -/
theorem dyadic_primeSupply :
    ∀ᶠ X : ℝ in atTop, X / (4 * Real.log X) ≤
      ((intervalPrimes (X / 2) X).card : ℝ) := by
  have ht := KiwiLean.P16a.theta_of_medium_pnt MediumPNT 1
  have ht' := (tendsto_id.atTop_mul_const (by norm_num : (0 : ℝ) < 1 / 2)).eventually ht
  have hlog := Real.tendsto_log_atTop.eventually (eventually_ge_atTop (8 : ℝ))
  have hlog' := (Real.tendsto_log_atTop.comp
    (tendsto_id.atTop_mul_const (by norm_num : (0 : ℝ) < 1 / 2))).eventually
    (eventually_ge_atTop (8 : ℝ))
  filter_upwards [ht, ht', hlog, hlog', eventually_ge_atTop (2 : ℝ)] with X hX hX' hL hL' hpos
  have hLog : 0 < Real.log X := by linarith
  simp only [pow_one] at hX hX'
  change 8 ≤ Real.log (id X * (1/2)) at hL'
  have he : |Chebyshev.theta X - X| ≤ X / 8 :=
    hX.trans (div_le_div_of_nonneg_left (by linarith) (by norm_num) hL)
  have he' : |Chebyshev.theta (X / 2) - X / 2| ≤ X / 2 / 8 := by
    have H := hX'.trans (div_le_div_of_nonneg_left (by dsimp; positivity)
      (by norm_num : (0 : ℝ) < 8) hL')
    simpa [div_eq_mul_inv] using H
  have hθ : X / 4 ≤ Chebyshev.theta X - Chebyshev.theta (X / 2) := by
    linarith [(abs_le.mp he).1, (abs_le.mp he').2]
  have hcount : Chebyshev.theta X - Chebyshev.theta (X / 2) ≤
      ((intervalPrimes (X / 2) X).card : ℝ) * Real.log X := by
    have hid := sum_intervalPrimes (show X / 2 ≤ X by linarith) (fun p => Real.log p)
    have hprefix (Y : ℝ) : (∑ p ∈ intervalPrimes 0 Y, Real.log p) = Chebyshev.theta Y := by
      simp only [intervalPrimes, Chebyshev.theta, Nat.floor_zero]
    rw [hprefix, hprefix] at hid
    rw [← hid]
    have hhalf : 0 ≤ X / 2 := by linarith
    have h := Finset.sum_le_sum (s := intervalPrimes (X / 2) X) (g := fun _ => Real.log X)
      (fun p hp => Real.log_le_log (by
        exact_mod_cast ((mem_intervalPrimes hhalf).mp hp).1.pos)
        ((mem_intervalPrimes hhalf).mp hp).2.2)
    simpa using h
  apply (div_le_iff₀ (mul_pos (by norm_num) hLog)).mpr
  linarith [hθ.trans hcount]

/-- The complementary upper estimate used when one prime is left to the end. -/
theorem prefix_primeSupply_upper :
    ∀ᶠ X : ℝ in atTop, ((intervalPrimes 0 X).card : ℝ) ≤
      (Real.log 4 + 1) * X / Real.log X := by
  have hp := Chebyshev.eventually_primeCounting_le (show (0 : ℝ) < 1 by norm_num)
  filter_upwards [hp] with X hX
  have he : intervalPrimes 0 X = Nat.primesLE ⌊X⌋₊ := by
    rw [Nat.primesLE_eq_filter_Icc_zero]
    ext p
    simp only [intervalPrimes, Nat.floor_zero, mem_filter, mem_Ioc, mem_Icc, zero_le, true_and]
    by_cases h : p.Prime
    · simp [h, h.pos]
    · simp [h]
  simpa only [he, Nat.primesLE_card_eq_primeCounting] using hX

#print axioms dyadic_primeSupply
#print axioms prefix_primeSupply_upper

end KiwiLean.P11a
