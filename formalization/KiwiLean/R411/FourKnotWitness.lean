import KiwiLean.R411.ChebyshevEndpoint
import KiwiLean.R411.FourKnotEnvelope

/-! Four-knot endpoint tests, with alternating coefficients 2, −2, 2, −1.
Adding the last knot gives enough room for both coarse Shadrin bounds,
including the pairs where the three-knot comparison failed. -/
noncomputable section
namespace KiwiLean.R411.Spline.Four

def knot (z : ℤ) : ℝ := z / 10^9

theorem knot_order (s : Fin 10) :
    0 ≤ knot (knots s).a ∧ knot (knots s).a ≤ knot (knots s).b ∧
    knot (knots s).b ≤ knot (knots s).c ∧ knot (knots s).c ≤ knot (knots s).d := by
  have K : ∀ i : Fin 10, 0 ≤ (knots i).a ∧ (knots i).a ≤ (knots i).b ∧
      (knots i).b ≤ (knots i).c ∧ (knots i).c ≤ (knots i).d := by decide +kernel
  obtain ⟨h, p, q, r⟩ := K s
  unfold knot
  exact ⟨by positivity, div_le_div_of_nonneg_right (by exact_mod_cast p) (by positivity),
    div_le_div_of_nonneg_right (by exact_mod_cast q) (by positivity),
    div_le_div_of_nonneg_right (by exact_mod_cast r) (by positivity)⟩

def wave (a b c d : ℝ) (n : ℕ) (x : ℝ) : ℝ :=
  2 * hinge a x ^ n - 2 * hinge b x ^ n + 2 * hinge c x ^ n - hinge d x ^ n

def shifted (a b c d : ℝ) (n : ℕ) (x : ℝ) : ℝ :=
  19/20 + 2^(n-1) * wave a b c d n x

def test (s : Fin 10) : ℝ → ℝ :=
  let z := knots s
  shifted (knot z.a) (knot z.b) (knot z.c) (knot z.d) (order s)

private theorem scale_hinge (z : ℤ) (x : ℝ) (n : ℕ) :
    (max (((32*z:ℤ):ℝ) - (scale:ℝ)*x) 0)^n =
      (scale:ℝ)^n * hinge (knot z) x ^ n := by
  have hp : (0:ℝ) < (scale:ℝ) := by norm_num [scale]
  rw [← mul_pow, hinge, mul_max_of_nonneg _ _ hp.le, mul_zero]
  have he : (((32*z:ℤ):ℝ) - (scale:ℝ)*x) = (scale:ℝ) * (knot z - x) := by
    norm_num [knot, scale]
    ring
  rw [he]

theorem test_scaled (s : Fin 10) (x : ℝ) :
    test s x = 19/20 + scaledSpline s ((scale:ℝ)*x) := by
  have hp : (0:ℝ) < (scale:ℝ) := by norm_num [scale]
  simp only [test, shifted, wave, scaledSpline, scale_hinge]
  congr 1
  field_simp

theorem shifted_eq (a b c d : ℝ) (n : ℕ) :
    shifted a b c d n = fun x => (19/20+283/320) +
      ((fun y => 2 * candidate a b c n y) - candidate a b d n) x := by
  funext x
  simp only [shifted, wave, Pi.sub_apply, candidate, profile]
  ring

theorem shifted_jet (a b c d : ℝ) (n k : ℕ) (hk : k < n) (hp : 0 < k) (x : ℝ) :
    iteratedDeriv k (shifted a b c d n) x =
      (-1:ℝ)^k * sigma n / (n-k).factorial * wave a b c d (n-k) x := by
  have h (z : ℝ) : ContDiff ℝ k (candidate a b z n) :=
    (candidate_smooth a b z n (by omega)).of_le (by exact_mod_cast (show k ≤ n-1 by omega))
  rw [shifted_eq, iteratedDeriv_const_add hp,
    iteratedDeriv_sub (contDiff_const.mul (h c)).contDiffAt (h d).contDiffAt,
    iteratedDeriv_const_mul_field, candidate_jet _ _ _ _ _ hk, candidate_jet _ _ _ _ _ hk]
  simp only [jetAt, ite_eq_right hp.ne', sub_zero, wave, profile]
  ring

private theorem left {a b c d x y : ℝ} (hab : a ≤ b) (hbc : b ≤ c) (hcd : c ≤ d) (h : x ≤ y) :
    |wave a b c d 1 x - wave a b c d 1 y| ≤ y-x := by
  have ha : hinge a y ≤ hinge a x := max_le_max (sub_le_sub_left h a) le_rfl
  have hd : hinge d x - hinge d y ≤ y-x := by
    unfold hinge
    rw [sub_le_iff_le_add]
    exact max_le (by linarith [le_max_left (d-y) (0:ℝ)])
      (by linarith [le_max_right (d-y) (0:ℝ)])
  simp only [wave, pow_one, abs_le]
  constructor <;> linarith only [ha, hd, hinge_order h hab, hinge_order h hbc, hinge_order h hcd]

theorem test_admissible (s : Fin 10) : HalfLineTest (order s) (test s) := by
  have hn : 1 < order s := by unfold order; omega
  obtain ⟨_,h,g,f⟩ := knot_order s
  refine ⟨?_, ?_, ?_⟩
  · simp only [test, shifted_eq]
    exact contDiff_const.add ((contDiff_const.mul (candidate_smooth _ _ _ _ (by omega))).sub
      (candidate_smooth _ _ _ _ (by omega)))
  · intro x hx
    rw [test_scaled, abs_le]
    obtain ⟨hl,hu⟩ := witness_bounds s ((scale:ℝ)*x) (mul_nonneg (by norm_num [scale]) hx)
    constructor <;> linarith
  · intro x y
    simp only [test]
    rw [shifted_jet _ _ _ _ _ _ (by omega) (by omega),
        shifted_jet _ _ _ _ _ _ (by omega) (by omega), ← mul_sub, abs_mul,
        show order s - (order s - 1) = 1 by omega, Nat.factorial_one, Nat.cast_one, div_one,
        abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
        abs_of_nonneg (show 0 ≤ sigma (order s) by unfold sigma; positivity)]
    apply mul_le_mul_of_nonneg_left _ (by unfold sigma; positivity)
    rcases le_total x y with hxy|hyx
    · rw [abs_of_nonpos (sub_nonpos.mpr hxy), neg_sub]
      exact left h g f hxy
    · rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hyx)]
      exact left h g f hyx

#print axioms test_admissible

theorem test_endpoint_signed (s : Fin 10) (k : ℕ) (hk : k < order s) (hp : 0 < k) :
    iteratedDeriv k (test s) 0 = (-1:ℝ)^k * (jet s k:ℝ) * D (order s) k := by
  obtain ⟨ha,hab,hbc,hcd⟩ := knot_order s
  have hn : 0 < (order s : ℝ) := by unfold order; positivity
  simp only [test, shifted_jet _ _ _ _ _ _ hk hp, wave, hinge, sub_zero, max_eq_left ha,
    max_eq_left (ha.trans hab), max_eq_left ((ha.trans hab).trans hbc),
    max_eq_left (((ha.trans hab).trans hbc).trans hcd)]
  simp only [knot, jet, D, sigma, div_pow, pow_mul]
  push_cast
  field_simp

def coarse (n k : ℕ) : ℝ :=
  max (3 / ((2*k+1:ℕ):ℝ))
    ((nearPref n k : ℝ) * ((nearBase n k : ℝ) ^ ((k:ℝ)/n)))

theorem coarse_lt_jet (s : Fin 10) (k : Fin 13) (lo : 3 ≤ k.val) (hi : k.val+4 ≤ order s) :
    coarse (order s) k.val < (jet s k.val : ℝ) := by
  obtain ⟨hp,hc,hn⟩ := strict_comparisons s k lo hi
  apply max_lt
  · have hc' : ((3 / ((2*k.val+1:ℕ):ℚ) : ℚ):ℝ) < (jet s k.val : ℝ) := Rat.cast_lt.mpr hc
    push_cast at hc' ⊢
    exact hc'
  · let p : ℝ := nearPref (order s) k.val
    let b : ℝ := nearBase (order s) k.val
    let J : ℝ := jet s k.val
    have hJ : 0 < J := by dsimp only [J]; exact_mod_cast hp
    have hb' : (0:ℚ) ≤ nearBase (order s) k.val := by unfold nearBase; positivity
    have hb : 0 ≤ b := by dsimp only [b]; exact_mod_cast hb'
    have ho : (order s : ℝ) ≠ 0 := by unfold order; positivity
    have he : (b^((k.val:ℝ)/(order s:ℝ)))^order s = b^k.val := by
      rw [← Real.rpow_natCast _ (order s), ← Real.rpow_mul hb, div_mul_cancel₀ _ ho,
        Real.rpow_natCast]
    have hn' : p^order s * b^k.val < J^order s := by dsimp only [p,b,J]; exact_mod_cast hn
    change p*b^((k.val:ℝ)/(order s:ℝ)) < J
    by_contra! h
    have hle := pow_le_pow_left₀ hJ.le h (order s)
    rw [mul_pow, he] at hle
    exact (not_lt_of_ge hle) hn'

/-- For each order a single test works simultaneously for every relevant
derivative. The comparisons use (6) alone, including at the five exceptions. -/
theorem all_low_orders {n : ℕ} (h₀ : 7 ≤ n) (h₁ : n ≤ 16) :
    ∃ f : ℝ → ℝ, HalfLineTest n f ∧ ∀ k : ℕ, 3 ≤ k → k+4 ≤ n →
      coarse n k < |iteratedDeriv k f 0| /
        iteratedDeriv k (fun x => (Polynomial.Chebyshev.T ℝ n).eval x) 1 := by
  let s : Fin 10 := ⟨n-7, by omega⟩
  have e : n = order s := by unfold order; dsimp [s]; omega
  rw [e]
  refine ⟨test s, test_admissible s, ?_⟩
  intro k lo hi
  let j : Fin 13 := ⟨k,by omega⟩
  have hj : 0 < (jet s k : ℝ) := by exact_mod_cast (strict_comparisons s j lo hi).1
  have hd : 0 < D (order s) k := by unfold D; unfold order; positivity
  rw [chebyshev_endpoint (by omega) (by omega), test_endpoint_signed s k (by omega) (by omega),
    abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, abs_of_pos hj,
    abs_of_pos hd, mul_div_cancel_right₀ _ hd.ne']
  exact coarse_lt_jet s j lo hi

#print axioms all_low_orders
end KiwiLean.R411.Spline.Four
