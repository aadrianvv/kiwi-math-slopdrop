import KiwiLean.S0001.GridMoments
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Matrix.Basic

open scoped BigOperators Matrix
namespace KiwiLean.S0001.Grid
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V]

omit [DecidableEq V] in
lemma weighted_stationary (K : Matrix V V ℝ) (w : V → ℝ)
    (hinv : ∀ y, ∑ x, w x * K x y = w y) (f : V → ℝ) :
    weighted w (fun x => weighted (K x) f) = weighted w f := by
  unfold weighted
  simp_rw [Finset.mul_sum, ← mul_assoc]
  rw [Finset.sum_comm]
  simp_rw [← Finset.sum_mul, hinv]

omit [DecidableEq V] in
lemma weighted_finset {J : Type*} (w : V → ℝ) (s : Finset J) (f : J → V → ℝ) :
    weighted w (fun x => ∑ j ∈ s, f j x) = ∑ j ∈ s, weighted w (f j) := by
  unfold weighted
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]

lemma weighted_power_succ (K : Matrix V V ℝ) (r : V → ℝ) (j : ℕ) (x : V) :
    weighted (K x) (K ^ j *ᵥ r) = (K ^ (j+1) *ᵥ r) x := by
  change (K *ᵥ (K ^ j *ᵥ r)) x = _
  rw [Matrix.mulVec_mulVec, pow_succ']

/-- The expected reward from time zero to n-1 is the sum of the powers of the
observation kernel applied to the reward. -/
theorem moment_powers (K : Matrix V V ℝ) (r : V → ℝ) (n : ℕ) :
    moment K r n = fun x => ∑ j ∈ Finset.range n, (K ^ j *ᵥ r) x := by
  induction n with
  | zero => funext x; simp [moment]
  | succ n ih =>
    funext x
    simp only [moment, ih, weighted_finset, weighted_power_succ, Finset.sum_range_succ',
      pow_zero, Matrix.one_mulVec, add_comm]

lemma weighted_cross (K : Matrix V V ℝ) (w r : V → ℝ) (n : ℕ) :
    weighted w (fun x => r x * weighted (K x) (moment K r n)) =
      ∑ j ∈ Finset.range n, weighted w (fun x => r x * (K^(j+1) *ᵥ r) x) := by
  simp only [moment_powers, weighted_finset, weighted_power_succ, Finset.mul_sum]

omit [DecidableEq V] in
lemma expected_moment (K : Matrix V V ℝ) (w r : V → ℝ)
    (hinv : ∀ y, ∑ x, w x * K x y = w y) (hr : weighted w r = 1) (n : ℕ) :
    weighted w (moment K r n) = n := by
  induction n with
  | zero => simp [weighted, moment]
  | succ n ih =>
    change weighted w (fun x => r x + weighted (K x) (moment K r n)) = _
    rw [weighted_add, weighted_stationary _ _ hinv, hr, ih]
    push_cast; ring

/-- Finite-time second moment with all stationary time-lag correlations
exhibited; no path-measure or time-integral assumption occurs. -/
theorem expected_square_succ (K : Matrix V V ℝ) (w r : V → ℝ)
    (hinv : ∀ y, ∑ x, w x * K x y = w y) (n : ℕ) :
    weighted w (squareMoment K r (n+1)) =
      weighted w (fun x => (r x)^2) +
      2 * ∑ j ∈ Finset.range n, weighted w (fun x => r x * (K^(j+1) *ᵥ r) x) +
      weighted w (squareMoment K r n) := by
  change weighted w (fun x => (r x)^2 + (2*r x)*weighted (K x) (moment K r n) +
      weighted (K x) (squareMoment K r n)) = _
  simp_rw [mul_assoc]
  rw [weighted_add, weighted_add, weighted_scale, weighted_cross, weighted_stationary _ _ hinv]

/-- With stationary mean one and nonnegative excess correlations C, the
second moment on an equispaced grid can be bounded by a single Riemann sum. -/
theorem expected_square_bound (K : Matrix V V ℝ) (w r : V → ℝ) (C : ℕ → ℝ)
    (hinv : ∀ y, ∑ x, w x * K x y = w y) (hn : ∀ j, 0 ≤ C j)
    (hc : ∀ j, weighted w (fun x => r x * (K^j *ᵥ r) x) = 1 + C j) (n : ℕ) :
    weighted w (squareMoment K r n) ≤ (n:ℝ)^2 + (n:ℝ)*C 0 +
      2*(n:ℝ)*∑ j ∈ Finset.range n, C (j+1) := by
  have hz : weighted w (fun x => (r x)^2) = 1+C 0 := by
    simpa only [pow_zero, Matrix.one_mulVec, pow_two] using hc 0
  induction n with
  | zero => simp [squareMoment, weighted]
  | succ n ih =>
    rw [expected_square_succ _ _ _ hinv, hz]
    simp_rw [hc]
    rw [Finset.sum_add_distrib]
    simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one, Nat.cast_succ,
      Finset.sum_range_succ]
    nlinarith [mul_nonneg (by positivity : 0 ≤ (2:ℝ)*(n+1)) (hn (n+1))]

/-- A wholly finite stationary bound for the probability of missing B.  The
left side may be bounded below by the actual continuous-time killed semigroup
at the same horizon. Taking a fine grid then removes the same-time diagonal
term C(0). -/
theorem miss_bound_of_correlations (K : Matrix V V ℝ) (w r : V → ℝ) (B : Finset V) (C : ℕ → ℝ)
    (hK : ∀ x y, 0 ≤ K x y) (hs : ∀ x, ∑ y, K x y = 1)
    (hinv : ∀ y, ∑ x, w x * K x y = w y) (hw : ∀ x, 0 ≤ w x) (hm : ∑ x, w x = 1)
    (hmean : weighted w r = 1) (hr : ∀ x ∉ B, r x = 0)
    (hn : ∀ j, 0 ≤ C j) (hc : ∀ j, weighted w (fun x => r x * (K^j *ᵥ r) x) = 1 + C j)
    (n : ℕ) :
    4*(n:ℝ)^2 * weighted w (miss K B n) ≤ (n:ℝ)^2 + (n:ℝ)*C 0 +
      2*(n:ℝ)*∑ j ∈ Finset.range n, C (j+1) := by
  have h := averaged_square_hit_bound K r B hK hs hr w hw hm (n:ℝ) n
  rw [expected_moment K w r hinv hmean] at h
  have he := expected_square_bound K w r C hinv hn hc n
  linarith

end
end KiwiLean.S0001.Grid

#print axioms KiwiLean.S0001.Grid.miss_bound_of_correlations
