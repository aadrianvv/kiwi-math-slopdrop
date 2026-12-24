import KiwiLean.R411.KernelEnergy

/-! # The real-variable energy estimate for the first filter

For the single resolvent `X`, a telescoping derivative gives
`E' = -X² - (X^(n))²`. For the double resolvent `F` one has
`F' = z(F-X)`. Completing two squares now bounds the filtered solution and
its highest derivative together, without Fourier inversion.
-/

namespace KiwiLean.R411

open Filter Finset
open scoped Topology

variable {n : ℕ} {z : ℝ}

/-- Flux for a solution of `X^(2n) = (-1)^(n+1) X`. -/
noncomputable def filterEnergy (n : ℕ) (X : ℕ → ℝ → ℝ) (t : ℝ) :=
  ∑ j ∈ range n, X j t * ((-1)^(n-1-j+1) * X (n+(n-1-j)) t)

theorem filterEnergy_deriv {X : ℕ → ℝ → ℝ}
    (hd : ∀ j t, HasDerivAt (X j) (X (j+1) t) t)
    (hp : ∀ t, X (n+n) t = (-1)^(n+1) * X 0 t) (t : ℝ) :
    HasDerivAt (filterEnergy n X) (-(X 0 t)^2 - (X n t)^2) t := by
  let B := fun j u => (-1 : ℝ)^(j+1) * X (n+j) u
  have hb (j : ℕ) : HasDerivAt (B j) (-B (j+1) t) t := by
    unfold B
    rw [← Nat.add_assoc, pow_succ (-1 : ℝ) (j+1), mul_neg_one, neg_mul, neg_neg]
    exact (hd (n+j) t).const_mul _
  let a := fun j => X j t * B (n-j) t
  have he : (∑ j ∈ range n, (a (j+1) - a j)) = -(X 0 t)^2 - (X n t)^2 := by
    rw [sum_range_sub]
    simp only [a, B, Nat.sub_self, Nat.sub_zero, Nat.add_zero, zero_add, pow_one, hp,
      ← mul_assoc ((-1 : ℝ)^(n+1)), ← mul_pow, neg_mul_neg, one_mul, one_pow]
    ring
  rw [← he]
  refine HasDerivAt.fun_sum (A := fun j u => X j u * B (n-1-j) u)
    (A' := fun j => a (j+1) - a j) ?_
  intro j hj
  have := mem_range.mp hj
  have hu := (hd j t).mul (hb (n-1-j))
  rw [show n-1-j+1 = n-j by omega, mul_neg, ← sub_eq_add_neg] at hu
  unfold a
  rw [show n-(j+1) = n-1-j by omega]
  exact hu

private theorem filterEnergy_decay {X : ℕ → ℝ → ℝ}
    (ht : ∀ j, Tendsto (X j) atTop (𝓝 0)) :
    Tendsto (filterEnergy n X) atTop (𝓝 0) := by
  simpa only [sum_const_zero] using! tendsto_finsetSum (a := fun _ => 0)
    (f := fun j t => X j t * ((-1)^(n-1-j+1) * X (n+(n-1-j)) t))
    (range n) (fun j _ => by
      simpa using (ht j).mul ((ht (n+(n-1-j))).const_mul ((-1 : ℝ)^(n-1-j+1))))

/-- Real-variable replacement for the two Fourier norm bounds in the first
test. Only the two endpoint components of the double filter are needed. -/
theorem double_filter_bound {X F : ℕ → ℝ → ℝ} (hz : 0 < z)
    (hd : ∀ j t, HasDerivAt (X j) (X (j+1) t) t)
    (hp : ∀ t, X (n+n) t = (-1)^(n+1) * X 0 t)
    (ht : ∀ j, Tendsto (X j) atTop (𝓝 0))
    (hF : ∀ j t, HasDerivAt (F j) (z * (F j t - X j t)) t)
    (hFt : ∀ j, Tendsto (F j) atTop (𝓝 0))
    (h0 : 2 * z * filterEnergy n X 0 ≤ 1) {t : ℝ} (ht0 : 0 ≤ t) :
    |F 0 t| ≤ 1/2 ∧ |F n t| ≤ 1/2 := by
  let E := filterEnergy n X
  have he := filterEnergy_deriv hd hp
  have ha : Antitone E := antitone_of_hasDerivAt_nonpos he
    (fun u => sub_nonpos.mpr (le_trans (neg_nonpos.mpr (sq_nonneg _)) (sq_nonneg _)))
  let V := fun u => (F 0 u)^2 + (F n u)^2 - (z/2) * E u
  have hv : Monotone V := by
    apply monotone_of_hasDerivAt_nonneg (f' := fun u =>
      z/2 * ((2*F 0 u - X 0 u)^2 + (2*F n u - X n u)^2))
    · intro u
      have hh := (((hF 0 u).pow 2).add ((hF n u).pow 2)).sub ((he u).const_mul (z/2))
      convert hh using 1
      norm_num
      ring
    · intro u
      change 0 ≤ z/2 * _
      positivity
  have hl : Tendsto V atTop (𝓝 0) := by
    simpa [V, E, Pi.pow_def] using (((hFt 0).pow 2).add ((hFt n).pow 2)).sub
      ((filterEnergy_decay (n := n) ht).const_mul (z/2))
  have hb := hv.ge_of_tendsto hl t
  have hc := mul_le_mul_of_nonneg_left (ha ht0) hz.le
  change 2 * z * E 0 ≤ 1 at h0
  unfold V at hb
  constructor <;> apply abs_le_of_sq_le_sq _ (by norm_num) <;>
    linarith only [hb, hc, h0, sq_nonneg (F 0 t), sq_nonneg (F n t)]

#print axioms double_filter_bound

end KiwiLean.R411
