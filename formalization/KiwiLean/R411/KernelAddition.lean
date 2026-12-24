import KiwiLean.R411.HigherModes

/-! # Addition formula for the fundamental solution

The bilinear expression obtained by dividing `p(X) - p(Y)` by `X - Y`
is constant when applied to the two factors `G(x)` and `G(t-x)`.
The initial conditions identify this constant as `G(t)`.
-/

namespace KiwiLean.R411.FundamentalSolution

open MeasureTheory Set Filter
open scoped Topology

variable {n : ℕ} {g : ℕ → ℝ → ℝ}

/-- The divided difference of `p` applied to the two derivative families. -/
noncomputable def pairing (n : ℕ) (f g : ℕ → ℝ → ℝ) (x y : ℝ) : ℝ :=
  ∑ i ∈ Finset.range n, coeff n (i+1) *
    ∑ k ∈ Finset.range (i+1), f k x * g (i-k) y

private theorem pairing_part (hg : FundamentalSolution n g)
    {i : ℕ} (hi : i < n) {x t : ℝ} (hx : x ∈ Ioo 0 t) :
    HasDerivAt (fun u => ∑ k ∈ Finset.range (i+1), g k u * g (i-k) (t-u))
      (g (i+1) x * g 0 (t-x) - g 0 x * g (i+1) (t-x)) x := by
  let a := fun k => g k x * g (i+1-k) (t-x)
  have he : g (i+1) x * g 0 (t-x) - g 0 x * g (i+1) (t-x) =
      ∑ k ∈ Finset.range (i+1), (a (k+1) - a k) := by
    rw [Finset.sum_range_sub]
    simp [a]
  rw [he]
  refine HasDerivAt.fun_sum (A := fun k u => g k u * g (i-k) (t-u))
    (A' := fun k => a (k+1) - a k) ?_
  intro k hk
  have hk' := Finset.mem_range.mp hk
  have hd := (hg.step k (by omega) x hx.1).mul
    ((hg.step (i-k) (by omega) (t-x) (sub_pos.mpr hx.2)).comp x
      ((hasDerivAt_id' x).const_sub t))
  simp only [Function.comp_def, mul_neg, mul_one] at hd
  unfold a
  rw [show i+1-(k+1) = i-k by omega, show i+1-k = i-k+1 by omega, sub_eq_add_neg]
  exact hd

private theorem pairing_deriv (hg : FundamentalSolution n g)
    {x t : ℝ} (hx : x ∈ Ioo 0 t) :
    HasDerivAt (fun u => pairing n g g u (t-u)) 0 x := by
  have he (y : ℝ) (hy : 0 < y) :
      (∑ i ∈ Finset.range n, coeff n (i+1) * g (i+1) y) = -g 0 y := by
    have h := hg.ode y hy
    rw [Finset.sum_range_succ', coeff_zero, one_mul] at h
    linarith only [h]
  have hd := HasDerivAt.fun_sum (u := Finset.range n)
    (A := fun i u => coeff n (i+1) *
      ∑ k ∈ Finset.range (i+1), g k u * g (i-k) (t-u))
    (A' := fun i => coeff n (i+1) *
      (g (i+1) x * g 0 (t-x) - g 0 x * g (i+1) (t-x)))
    (fun i hi => (hg.pairing_part (Finset.mem_range.mp hi) hx).const_mul _)
  have hzero : (∑ i ∈ Finset.range n, coeff n (i+1) *
      (g (i+1) x * g 0 (t-x) - g 0 x * g (i+1) (t-x))) = 0 := by
    simp_rw [mul_sub, ← mul_assoc, mul_comm (coeff n _) (g 0 x),
      mul_assoc (g 0 x), Finset.sum_sub_distrib, ← Finset.sum_mul, ← Finset.mul_sum]
    rw [he x hx.1, he (t-x) (sub_pos.mpr hx.2)]
    ring
  rw [hzero] at hd
  exact hd

private theorem pairing_zero (hg : FundamentalSolution n g) (t : ℝ) :
    pairing n g g 0 t = g 0 t := by
  have hn := hg.pos
  unfold pairing
  rw [Finset.sum_eq_single_of_mem (n-1) (Finset.mem_range.mpr (by omega))]
  · rw [Finset.sum_range_succ, Nat.sub_add_cancel hn, coeff_self hn,
      hg.trace_one, Nat.sub_self]
    have hz : (∑ k ∈ Finset.range (n-1), g k 0 * g (n-1-k) t) = 0 := by
      apply Finset.sum_eq_zero
      intro k hk
      have := Finset.mem_range.mp hk
      rw [hg.trace_zero k (by omega), zero_mul]
    rw [hz, zero_add, one_mul, one_mul]
  · intro i hi hin
    have hi' := Finset.mem_range.mp hi
    apply mul_eq_zero_of_right
    apply Finset.sum_eq_zero
    intro k hk
    have := Finset.mem_range.mp hk
    rw [hg.trace_zero k (by omega), zero_mul]

/-- Every translate of the fundamental solution lies in the span of the
first `n` derivatives. The coefficients are themselves linear combinations
of these derivatives, evaluated at the translation parameter. -/
theorem addition (hg : FundamentalSolution n g) {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    g 0 (x+y) = pairing n g g x y := by
  let t := x+y
  have hc : Continuous (fun u => pairing n g g u (t-u)) := by
    unfold pairing
    apply continuous_finsetSum
    intro i hi
    have := Finset.mem_range.mp hi
    apply continuous_const.mul
    apply continuous_finsetSum
    intro k hk
    have := Finset.mem_range.mp hk
    exact (hg.cont k (by omega)).mul
      ((hg.cont (i-k) (by omega)).comp (continuous_const.sub continuous_id'))
  obtain ⟨u, hu, he⟩ := exists_hasDerivAt_eq_slope (fun u => pairing n g g u (t-u))
    (fun _ => 0) hx hc.continuousOn (fun u hu => hg.pairing_deriv
      ⟨hu.1, hu.2.trans (lt_add_of_pos_right _ hy)⟩)
  rw [sub_zero, sub_zero, hg.pairing_zero, show t-x = y by unfold t; ring] at he
  exact (sub_eq_zero.mp ((div_eq_zero_iff.mp he.symm).resolve_right hx.ne')).symm

#print axioms addition

end KiwiLean.R411.FundamentalSolution
