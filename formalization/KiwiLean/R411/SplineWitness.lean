import KiwiLean.R411.SplineRegularity

/-! The 40 exact rational comparisons from §7 give genuine admissible half-line tests.
The normalizing factor is the factorial expression for Dₖ from §6. -/
noncomputable section
namespace KiwiLean.R411.Spline

def knot (z : ℤ) : ℝ := z / 10^6

def test (s : Fin 9) : ℝ → ℝ :=
  candidate (knot (knots s).1) (knot (knots s).2.1) (knot (knots s).2.2) (order s)

def D (n k : ℕ) : ℝ :=
  (n:ℝ) / (n+k : ℝ) *
    ((n+k).factorial * (2:ℝ)^k * k.factorial / ((n-k).factorial * ((2*k).factorial:ℝ)))

theorem knot_order (s : Fin 9) :
    0 ≤ knot (knots s).1 ∧ knot (knots s).1 ≤ knot (knots s).2.1 ∧
      knot (knots s).2.1 ≤ knot (knots s).2.2 := by
  have K : ∀ i : Fin 9, 0 ≤ (knots i).1 ∧ (knots i).1 ≤ (knots i).2.1 ∧
      (knots i).2.1 ≤ (knots i).2.2 := by decide +kernel
  obtain ⟨h, p, q⟩ := K s
  unfold knot
  exact ⟨by positivity, div_le_div_of_nonneg_right (by exact_mod_cast p) (by positivity),
    div_le_div_of_nonneg_right (by exact_mod_cast q) (by positivity)⟩

private theorem scale_hinge (z : ℤ) (x : ℝ) (n : ℕ) :
    (max (((32*z:ℤ):ℝ) - (scale:ℝ)*x) 0)^n =
      (scale:ℝ)^n * hinge (knot z) x ^ n := by
  have hp : (0:ℝ) < (scale:ℝ) := by norm_num [scale]
  rw [← mul_pow, hinge, mul_max_of_nonneg _ _ hp.le, mul_zero]
  have he : (((32*z:ℤ):ℝ) - (scale:ℝ)*x) = (scale:ℝ) * (knot z - x) := by
    norm_num [knot, scale]
    ring
  rw [he]

theorem test_scaled (s : Fin 9) (x : ℝ) :
    test s x = scaledSpline s ((scale:ℝ)*x) - 283/320 := by
  have hp : (0:ℝ) < (scale:ℝ) := by norm_num [scale]
  simp only [test, candidate, profile, scaledSpline, scale_hinge]
  congr 1
  field_simp

/-- Global regularity and the two norm bounds in the normalized C^{n-1,1} problem. -/
def HalfLineTest (n : ℕ) (f : ℝ → ℝ) : Prop :=
  ContDiff ℝ (↑(n-1 : ℕ)) f ∧ (∀ x : ℝ, 0 ≤ x → |f x| ≤ 1) ∧
  ∀ x y, |iteratedDeriv (n-1) f x - iteratedDeriv (n-1) f y| ≤ sigma n * |x-y|

theorem test_admissible (s : Fin 9) : HalfLineTest (order s) (test s) := by
  have hn : 0 < order s := by unfold order; omega
  obtain ⟨_,h,g⟩ := knot_order s
  refine ⟨candidate_smooth _ _ _ _ hn, ?_, candidate_sharp h g _ hn⟩
  intro x hx
  rw [test_scaled]
  exact (centered_witness_bound s _ (mul_nonneg (by norm_num [scale]) hx)).trans (by norm_num)

private theorem test_profile_zero (s : Fin 9) (r : ℕ) :
    profile (knot (knots s).1) (knot (knots s).2.1) (knot (knots s).2.2) r 0 =
      ((2*(knots s).1^r-2*(knots s).2.1^r+(knots s).2.2^r:ℤ):ℝ)/10^(6*r) := by
  obtain ⟨ha,hab,hbc⟩ := knot_order s
  simp only [profile, hinge, sub_zero, max_eq_left ha, max_eq_left (ha.trans hab),
    max_eq_left ((ha.trans hab).trans hbc)]
  unfold knot
  push_cast
  rw [pow_mul]
  simp only [div_pow]
  ring

theorem test_endpoint_signed (s : Fin 9) (k : ℕ) (hk : k < order s) (hp : 0 < k) :
    iteratedDeriv k (test s) 0 = (-1:ℝ)^k * (jet s k:ℝ) * D (order s) k := by
  unfold test
  rw [candidate_jet _ _ _ _ _ hk, jetAt, ite_eq_right hp.ne', sub_zero, test_profile_zero]
  have hn : 0 < (order s : ℝ) := by unfold order; positivity
  unfold jet D sigma
  dsimp only
  push_cast
  field_simp


theorem test_endpoint (s : Fin 9) (k : Fin 12) (hs : usesSpline (order s) k.val = true) :
    |iteratedDeriv k.val (test s) 0| / D (order s) k.val = (jet s k.val : ℝ) := by
  have K := hs
  simp only [usesSpline, Bool.and_eq_true, decide_eq_true_eq] at K
  have hk : k.val < order s := by omega
  have hp : 0 < k.val := by omega
  have hd : 0 < D (order s) k.val := by unfold D; unfold order; positivity
  have hj : 0 < (jet s k.val : ℝ) := by exact_mod_cast (strict_comparisons s k hs).1
  rw [test_endpoint_signed s k.val hk hp, abs_mul, abs_mul, abs_pow, abs_neg, abs_one,
    one_pow, one_mul, abs_of_pos hj, abs_of_pos hd, mul_div_cancel_right₀ _ hd.ne']

/-- Each of the 40 certified pairs has a genuine endpoint value above both interior
estimates. No optimization, compactness or interpolation premise enters this test. -/
theorem low_order_endpoint (s : Fin 9) (k : Fin 12) (hs : usesSpline (order s) k.val = true) :
    ∃ f : ℝ → ℝ, HalfLineTest (order s) f ∧
      max ((central (order s) k.val : ℚ):ℝ)
        (((nearPref (order s) k.val : ℚ):ℝ) *
         (((nearBase (order s) k.val : ℚ):ℝ) ^ ((k.val:ℝ)/(order s:ℝ)))) <
          |iteratedDeriv k.val f 0| / D (order s) k.val := by
  refine ⟨test s, test_admissible s, ?_⟩
  rw [test_endpoint s k hs, max_lt_iff]
  exact strict_real_comparison s k hs

#print axioms test_admissible
#print axioms test_endpoint
#print axioms low_order_endpoint
end KiwiLean.R411.Spline
