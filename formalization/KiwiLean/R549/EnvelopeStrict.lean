module

public import KiwiLean.R549.EnvelopeStep

@[expose] public section

/-!
# R549: retaining a positive coefficient of the local deficit

The actual envelope is its first line plus nondecreasing corrections.
Thus a chord spanning d units grows by at least the first jump. These
are numeric statements, independent of how a residual state's excess
mass is obtained from a graph.
-/

namespace KiwiLean.R549

open Polynomial
open scoped BigOperators

noncomputable section

private theorem regularEnvelope_correction_mono (d m : ℕ) {k : ℕ} (hk : (k + 1) * d ≤ m) :
    CoeffMonotone (fun x => regularEnvelope d m k x - (x / (d : ℚ)) • jump d m 1) := by
  induction k with
  | zero =>
    intro a b _
    exact CoeffLE.refl_of_eq (by simp [regularEnvelope])
  | succ k ih =>
    have hprev : (k + 1) * d ≤ m :=
      (Nat.mul_le_mul_right d (by omega : k + 1 ≤ k + 2)).trans hk
    have arrange (x : ℚ) :
        regularEnvelope d m (k + 1) x - (x / (d : ℚ)) • jump d m 1 =
          (regularEnvelope d m k x - (x / (d : ℚ)) • jump d m 1) +
            (hinge (((k + 1 : ℕ) : ℚ) * d) x / (d : ℚ)) • (jump d m (k + 2) - jump d m (k + 1)) := by
      rw [regularEnvelope]
      abel
    intro a b hab
    simp only
    rw [arrange a, arrange b]
    exact ((ih hprev).add
      (hinge_coeffMonotone _ (by positivity) (coeffLE_iff_sub_nonneg.mp (jump_le_next hk)))) hab

private theorem interpolationEnvelope_correction_mono {d m : ℕ} (hd : 0 < d) (hm : d ≤ m) :
    CoeffMonotone (fun x => interpolationEnvelope d m x - (x / (d : ℚ)) • jump d m 1) := by
  have h1 : 1 ≤ m / d := (Nat.le_div_iff_mul_le hd).mpr (by simpa using hm)
  have hk : (m / d - 1 + 1) * d ≤ m := by
    rw [show (m / d - 1) + 1 = m / d by omega]
    exact Nat.div_mul_le_self m d
  have rearrange (x : ℚ) :
      interpolationEnvelope d m x - (x / (d : ℚ)) • jump d m 1 =
        (regularEnvelope d m (m / d - 1) x - (x / (d : ℚ)) • jump d m 1) +
          (hinge (((m / d : ℕ) : ℚ) * d) x / (d : ℚ)) • jump d m (m / d) := by
    simp only [interpolationEnvelope]
    abel
  intro a b hab
  simp only
  rw [rearrange a, rearrange b]
  exact ((regularEnvelope_correction_mono d m hk).add
    (hinge_coeffMonotone _ (by positivity) (jump_coeffNonneg (Nat.div_mul_le_self m d)))) hab

/-- Every length-d secant grows at least as much as the first lattice jump,
including secants starting in the negative extension. -/
theorem envelope_secant_ge_first_jump {d m : ℕ} (hd : 0 < d) (hm : d ≤ m) (x : ℤ) :
    CoeffLE (jump d m 1) (envelope d m x - envelope d m (x - d)) := by
  have hdq : 0 < (d : ℚ) := by exact_mod_cast hd
  have hmono := interpolationEnvelope_correction_mono hd hm
    (a := (x : ℚ) - d) (b := (x : ℚ)) (sub_le_self _ hdq.le)
  intro t
  have h := hmono t
  simp only [coeff_sub, coeff_smul, smul_eq_mul] at h
  have lengthRatio : (x : ℚ) / d - ((x : ℚ) - d) / d = 1 := by
    field_simp [hdq.ne']
    ring
  calc
    (jump d m 1).coeff t = ((x : ℚ) / d - ((x : ℚ) - d) / d) * (jump d m 1).coeff t := by
      rw [lengthRatio, one_mul]
    _ ≤ (envelope d m x - envelope d m (x - d)).coeff t := by
      simp only [envelope, coeff_sub]
      push_cast
      linarith only [h]

theorem first_jump_eq_pow_sub {d m : ℕ} (hm : d ≤ m) :
    jump d m 1 = u ^ m - u ^ (m - d) := by
  rw [jump_succ_factor (j := 0) (by simpa using hm)]
  simp only [zero_add, one_mul, pow_zero, mul_one, increment, mul_sub, ← pow_add,
    Nat.sub_add_cancel hm]

/-- The first jump is strictly positive in every positive degree through m. -/
theorem first_jump_coeff_pos {d m t : ℕ} (hd : 0 < d) (hm : d ≤ m)
    (ht : 0 < t) (htm : t ≤ m) : 0 < (jump d m 1).coeff t := by
  have hm0 : 0 < m := hd.trans_le hm
  obtain ⟨a, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm0.ne'
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero ht.ne'
  have precedes : (a + 1 - d).choose (k + 1) ≤ a.choose (k + 1) :=
    Nat.choose_le_choose _ (by omega)
  have newSubsets : 0 < a.choose k := Nat.choose_pos (by omega)
  have strict : (a + 1 - d).choose (k + 1) < (a + 1).choose (k + 1) := by
    rw [Nat.choose_succ_succ']
    omega
  rw [first_jump_eq_pow_sub hm, coeff_sub, coeff_u_pow, coeff_u_pow]
  exact sub_pos.mpr (by exact_mod_cast strict)

/-- A retained coefficient after r derivatives is the original deficit
times the exact falling-factorial conversion factor. -/
theorem derivative_gap_coefficient {p q : RatPoly} {r t : ℕ} (hrt : r ≤ t)
    {lower : RatPoly} (h : CoeffLE lower (((derivative : RatPoly → RatPoly)^[r]) (q - p))) :
    lower.coeff (t - r) ≤ (t.descFactorial r : ℚ) * (q.coeff t - p.coeff t) := by
  simpa only [coeff_iterate_derivative, nsmul_eq_mul, Nat.sub_add_cancel hrt, coeff_sub] using
    h (t - r)

/-- Any positive witness coefficient in the differentiated deficit
propagates to a strict inequality at the original degree. -/
theorem coeff_lt_of_iterate_derivative_first_jump {p q : RatPoly} {d m r t : ℕ}
    (hd : 0 < d) (hm : d ≤ m) {δ : ℚ} (hδ : 0 < δ)
    (htr : r < t) (htm : t ≤ m + r)
    (h : CoeffLE (δ • jump d m 1) (((derivative : RatPoly → RatPoly)^[r]) (q - p))) :
    p.coeff t < q.coeff t := by
  have hfirst : 0 < (jump d m 1).coeff (t - r) := first_jump_coeff_pos hd hm (by omega) (by omega)
  have positive : 0 < (δ • jump d m 1).coeff (t - r) := by
    rw [coeff_smul, smul_eq_mul]
    exact mul_pos hδ hfirst
  have hgap := positive.trans_le (derivative_gap_coefficient htr.le h)
  exact sub_pos.mp (pos_of_mul_pos_right hgap (by positivity))

/-- If the finite chord reindexing retains e units of lower-endpoint mass,
it retains e copies of the first jump as well. This does not re-prove the
finite sum/chord estimate. -/
theorem retain_excess_from_chord {d m : ℕ} (hd : 0 < d) (hm : d < m) (x : ℤ)
    {e : ℚ} (he : 0 ≤ e) {P : RatPoly}
    (weighted : CoeffLE P (((m : ℚ) - (x : ℚ) - e) • envelope d (m - 1) x +
      (2 * (x : ℚ) + e) • envelope d (m - 1) (x - d))) :
    CoeffLE (P + e • jump d (m - 1) 1)
      (((m : ℚ) - (x : ℚ)) • envelope d (m - 1) x +
        (2 * (x : ℚ)) • envelope d (m - 1) (x - d)) := by
  have firstJump := (envelope_secant_ge_first_jump hd (by omega : d ≤ m - 1) x).smul he
  refine (weighted.add firstJump).trans (CoeffLE.refl_of_eq ?_)
  module

/-- Numeric deficit recurrence for RIGIDITY. The graph argument may
instantiate C with the sum of child envelopes and F' with the sum of
child independence polynomials. -/
theorem derivative_deficit_retain_excess {d m : ℕ} (hd : 0 < d) (hm : d < m)
    {x : ℤ} (hx : 0 ≤ x) (hxm : x ≤ (m : ℤ))
    {e : ℚ} (he : 0 ≤ e) {F C : RatPoly}
    (weighted : CoeffLE C (((m : ℚ) - (x : ℚ) - e) • envelope d (m - 1) x +
      (2 * (x : ℚ) + e) • envelope d (m - 1) (x - d))) :
    CoeffLE (C - F.derivative + e • jump d (m - 1) 1) ((envelope d m x - F).derivative) := by
  have corrected := (retain_excess_from_chord hd hm x he weighted).trans (oneStepEnvelope hd hm hx hxm)
  have rearrange : C - F.derivative + e • jump d (m - 1) 1 =
      (C + e • jump d (m - 1) 1) - F.derivative := by module
  rw [rearrange, derivative_sub]
  simpa only [sub_eq_add_neg] using corrected.add (CoeffLE.refl (-F.derivative))

/-- Differentiation preserves coefficientwise comparison. -/
theorem coeffLE_derivative {p q : RatPoly} (h : CoeffLE p q) :
    CoeffLE p.derivative q.derivative := by
  intro t
  rw [coeff_derivative, coeff_derivative]
  exact mul_le_mul_of_nonneg_right (h (t + 1)) (by positivity)

theorem coeffLE_iterate_derivative {p q : RatPoly} (h : CoeffLE p q) (r : ℕ) :
    CoeffLE (((derivative : RatPoly → RatPoly)^[r]) p) (((derivative : RatPoly → RatPoly)^[r]) q) := by
  induction r with
  | zero => exact h
  | succ r ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    exact coeffLE_derivative ih

theorem coeffLE_finset_sum {ι : Type*} (s : Finset ι) {p q : ι → RatPoly}
    (h : ∀ i ∈ s, CoeffLE (p i) (q i)) : CoeffLE (∑ i ∈ s, p i) (∑ i ∈ s, q i) := by
  intro t
  rw [finsetSum_coeff, finsetSum_coeff]
  exact Finset.sum_le_sum (fun i hi => h i hi t)

/-- A family of local derivative witnesses can be summed in the next parent
derivative. This is the order-theoretic propagation used at depths one and two. -/
theorem propagate_derivative_through_sum {ι : Type*} (s : Finset ι) {child lower : ι → RatPoly}
    {P : RatPoly} (rootBound : CoeffLE (∑ i ∈ s, child i) P)
    (childBounds : ∀ i ∈ s, CoeffLE (lower i) (derivative (child i))) :
    CoeffLE (∑ i ∈ s, lower i) (derivative P) :=
  (coeffLE_finset_sum s childBounds).trans (by simpa only [derivative_sum] using coeffLE_derivative rootBound)

end

end KiwiLean.R549
