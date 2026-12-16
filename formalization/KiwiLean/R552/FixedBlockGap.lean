import KiwiLean.R552.RetainedTerms

/-!
# Fixed-block transfer for the ordinary matching polynomial

This is the analytic implication in ABSOLUTE §§3–4. A retained array
of nonnegative coefficients comes with three explicit exposure inputs:
a lower bound on each finite defect count, the loss tending to zero at
the chosen defect, and coefficient convergence to the stated profile.
No real discrepancy or asymptotic matching comparison is assumed.
-/

set_option autoImplicit false
noncomputable section
open Filter Finset Polynomial
open scoped Nat Topology
namespace KiwiLean.R552.Profile

/-- All quantities refer to the unmodified ordinary polynomial `P n`.
The retained array is measured in units of `normalizedCoeff`. -/
structure Exposure (q s : ℕ) (d : ℕ → ℕ) (P : ℕ → ℕ[X]) (α : Type*) [Fintype α] where
  shape : α → Shape (Fin q)
  shifts : ∀ a, (shape a).shift ≤ s
  amplitude : α → ℝ
  nonneg : ∀ a, 0 ≤ amplitude a
  retained : ℕ → α → (Fin q → ℕ) → ℝ
  pos : ∀ᶠ n in atTop, ∀ a j, 0 ≤ retained n a j
  lower : ∀ᶠ n in atTop, ∀ b ≤ q*d n,
    retainedCoeff shape (retained n) b ≤ normalizedCoeff q (d n) b (P n)
  loss : Tendsto (fun n => normalizedCoeff q (d n) s (P n) -
    retainedCoeff shape (retained n) s) atTop (𝓝 0)
  coefficients : ∀ a j, Tendsto (fun n => retained n a j) atTop
    (𝓝 (profile shape amplitude a j))

variable {q s : ℕ} [NeZero q] {d : ℕ → ℕ} {P : ℕ → ℕ[X]} {α : Type*} [Fintype α]
    (hd : Tendsto d atTop atTop)
    (hdeg : ∀ᶠ n in atTop, (P n).natDegree ≤ q*d n)
    (he : ∀ᶠ n in atTop, ∀ x : ℝ, 0 < x → value (P n) x ≤ value (blockPolynomial (d n) ^ q) x)
    (hv : ∀ᶠ n in atTop, (blockPolynomial (d n) ^ q).coeff (q*d n-s) ≤ (P n).coeff (q*d n-s))
    (E : Exposure q s d P α)

include hd hdeg he hv E

/-- Produce the analytic window from the ordinary coefficient violation
and the real-activity bound. -/
def Exposure.window :
    Window q s d (fun n => normalized q (d n) (P n)) α where
  shape := E.shape
  shifts := E.shifts
  amplitude := E.amplitude
  nonneg := E.nonneg
  retained := E.retained
  coefficients := E.coefficients
  truncations t ht r := by
    filter_upwards [hd.eventually (eventually_gt_atTop 0),
      hd.eventually (eventually_ge_atTop (s+q*r)), hdeg,E.pos,E.lower]
      with n h hn hP hA hL
    have hq : 0 < q := NeZero.pos q
    exact box_le_normalized hA E.shifts h (hn.trans (Nat.le_mul_of_pos_left _ hq)) hP hL ht
  upper t ht := by
    filter_upwards [hd.eventually (eventually_gt_atTop 0), he] with n h hn
    rw [← normalized_block h q ht, normalized, normalized]
    exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (hn _ (by positivity)) (by positivity)) (by positivity)
  lost n := normalizedCoeff q (d n) s (P n) - retainedCoeff E.shape (E.retained n) s
  negligible := E.loss
  violation := by
    filter_upwards [hd.eventually (eventually_ge_atTop s),hv] with n h hn
    have hq : 0 < q := NeZero.pos q
    rw [← normalizedCoeff_block q (d n) s (h.trans (Nat.le_mul_of_pos_left _ hq)),
      retainedCoeff_target E.shifts,add_sub_cancel]
    exact div_le_div_of_nonneg_right
      (div_le_div_of_nonneg_right (by exact_mod_cast hn) (by positivity)) (by positivity)

omit hd hdeg he hv E [NeZero q] in
private lemma cancel_log {P Q : ℕ[X]} {t : ℝ} {D : ℕ}
    (hP : 0 < normalized q D P t) (hQ : 0 < normalized q D Q t) :
    Real.log (normalized q D Q t) - Real.log (normalized q D P t) =
      Real.log (value Q (D/t^2)) - Real.log (value P (D/t^2)) := by
  let c := (t^2/D)^(q*D) / (D ! : ℝ)^q
  have hn (R : ℕ[X]) : normalized q D R t = c * value R (D/t^2) := by
    rw [normalized, show c = _ from rfl,div_mul_eq_mul_div]
  rw [hn] at hP hQ
  rw [hn,hn,Real.log_mul (left_ne_zero_of_mul hQ.ne') (right_ne_zero_of_mul hQ.ne'),
    Real.log_mul (left_ne_zero_of_mul hP.ne') (right_ne_zero_of_mul hP.ne')]
  ring

/-- Equation (1) at activity `M=qd`, with only the explicitly stated
exposure and polynomial hypotheses. -/
theorem Exposure.discrepancy :
    Tendsto (fun n => Real.log (value (blockPolynomial (d n) ^ q) (q * (d n : ℝ))) -
      Real.log (value (P n) (q * (d n : ℝ)))) atTop (𝓝 0) := by
  let W := E.window hd hdeg he hv
  let t := Real.sqrt ((q : ℝ)⁻¹)
  have hq : 0 < q := NeZero.pos q
  have ht : 0 < t := by unfold t; positivity
  have ht' : t^2 = (q : ℝ)⁻¹ := Real.sq_sqrt (by positivity)
  have hp := pow_pos (bessel_pos ht 0) q
  refine (W.log_gap hd t ht).congr' ?_
  filter_upwards [hd.eventually (eventually_gt_atTop 0),
    (W.equal_limit hd t ht).eventually_const_lt hp,
    (((series_limit ht).comp hd).pow q).eventually_const_lt hp] with n hn hP hQ
  change 0 < series (d n) t ^ q at hQ
  rw [← normalized_block hn q ht] at hQ ⊢
  rw [cancel_log hP hQ,ht',div_inv_eq_mul,mul_comm (d n : ℝ)]

#print axioms Exposure.discrepancy
end KiwiLean.R552.Profile
