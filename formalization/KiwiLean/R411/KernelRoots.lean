import KiwiLean.R411.HalfLineKernel

/-! # The stable roots of Karlin's half-line polynomial

The coefficient recursion is equivalent to a first-order functional
equation relating the two rotations by plus and minus `π/(2n)`. Starting
at `i` and iterating it produces all the distinct roots in the open left
half-plane.
-/

namespace KiwiLean.R411

open Complex

/-- Evaluation of the same polynomial as `denom` at a complex argument. -/
noncomputable def complexDenom (n : ℕ) (z : ℂ) :=
  ∑ j ∈ Finset.range (n+1), (coeff n j : ℂ) * z^j

private noncomputable def rotation (n : ℕ) := Complex.exp ((ang n 1 : ℂ) * I)

private theorem rotation_pow (n j : ℕ) :
    rotation n ^ j = Complex.exp ((ang n j : ℂ) * I) := by
  rw [rotation, ← Complex.exp_nat_mul]
  simp only [ang, Nat.cast_one, one_mul, ofReal_mul, ofReal_natCast, mul_assoc]

private theorem rotation_powers (n j : ℕ) :
    rotation n ^ j = (Real.cos (ang n j) : ℂ) + Real.sin (ang n j) * I ∧
    (rotation n)⁻¹ ^ j = (Real.cos (ang n j) : ℂ) - Real.sin (ang n j) * I := by
  rw [inv_pow, rotation_pow, ← Complex.exp_neg, ← neg_mul, Complex.exp_mul_I,
    Complex.exp_mul_I, Complex.cos_neg, Complex.sin_neg, neg_mul, sub_eq_add_neg,
    Complex.ofReal_cos, Complex.ofReal_sin]
  exact ⟨rfl, rfl⟩

private theorem rotation_equation {n : ℕ} (hn : 0 < n) (z : ℂ) :
    (1-I*z) * complexDenom n (rotation n * z) =
    (1+I*z) * complexDenom n ((rotation n)⁻¹ * z) := by
  let a := fun j : ℕ => (coeff n j : ℂ) * (rotation n * z)^j
  let b := fun j : ℕ => (coeff n j : ℂ) * ((rotation n)⁻¹ * z)^j
  have step (j : ℕ) (hj : j < n) :
      a (j+1) - b (j+1) = I*z*(a j + b j) := by
    have hc := congrArg Complex.ofReal (coeff_step hj)
    simp only [Complex.ofReal_mul] at hc
    simp only [a, b, mul_pow, (rotation_powers n _).1, (rotation_powers n _).2]
    linear_combination 2 * I * z^(j+1) * hc
  have he : (∑ j ∈ Finset.range (n+1), (a j - b j)) =
      I*z*(∑ j ∈ Finset.range (n+1), (a j + b j)) := by
    rw [Finset.sum_range_succ', Finset.sum_range_succ]
    have hn' : a n + b n = 0 := by
      simp only [a, b, mul_pow, (rotation_powers n n).1, (rotation_powers n n).2,
        ang_self hn, Real.cos_pi_div_two, ofReal_zero]
      ring
    rw [show a 0 - b 0 = 0 by simp [a, b], hn', add_zero, add_zero, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j hj => step j (Finset.mem_range.mp hj)
  rw [Finset.sum_sub_distrib, Finset.sum_add_distrib] at he
  change (1-I*z) * (∑ j ∈ Finset.range (n+1), a j) =
    (1+I*z) * (∑ j ∈ Finset.range (n+1), b j)
  linear_combination he

private theorem ang_bounds {n j : ℕ} (hj : 0 < j) (hjn : j < 2*n) :
    0 < ang n j ∧ ang n j < Real.pi := by
  have hn : 0 < n := by omega
  unfold ang
  constructor
  · positivity
  · rw [← mul_div_assoc, div_lt_iff₀ (by positivity), mul_comm Real.pi]
    apply mul_lt_mul_of_pos_right _ Real.pi_pos
    exact_mod_cast hjn

/-- The `j`-th root, indexed from zero and ordered by decreasing imaginary part. -/
noncomputable def stableRoot (n j : ℕ) : ℂ := I * rotation n ^ (2*j+1)

theorem stableRoot_exp (n j : ℕ) :
    stableRoot n j = I * Complex.exp ((ang n (2*j+1) : ℂ) * I) := by
  rw [stableRoot, rotation_pow]

theorem stableRoot_re_neg {n j : ℕ} (hj : j < n) : (stableRoot n j).re < 0 := by
  rw [stableRoot, rotation_pow, Complex.I_mul_re, Complex.exp_ofReal_mul_I_im]
  have hb := ang_bounds (n := n) (j := 2*j+1) (by omega) (by omega)
  exact neg_neg_of_pos (Real.sin_pos_of_pos_of_lt_pi hb.1 hb.2)

theorem stableRoot_injective (n : ℕ) :
    Function.Injective (fun j : Fin n => stableRoot n j) := by
  intro i j he
  have ht := congrArg Complex.im he
  simp only [stableRoot, rotation_pow, Complex.I_mul_im, Complex.exp_ofReal_mul_I_re] at ht
  have hi := ang_bounds (n := n) (j := 2*i.val+1) (by omega) (by omega)
  have hj := ang_bounds (n := n) (j := 2*j.val+1) (by omega) (by omega)
  have ha := Real.strictAntiOn_cos.injOn ⟨hi.1.le, hi.2.le⟩ ⟨hj.1.le, hj.2.le⟩ ht
  have hn : 0 < n := Nat.zero_lt_of_lt i.isLt
  unfold ang at ha
  have he' : 2*i.val+1 = 2*j.val+1 := by
    exact_mod_cast mul_right_cancel₀ (show Real.pi / (2 * (n : ℝ)) ≠ 0 by positivity) ha
  exact Fin.ext (by omega)

theorem stableRoot_zero {n j : ℕ} (hj : j < n) :
    complexDenom n (stableRoot n j) = 0 := by
  have hn : 0 < n := by omega
  have hr : rotation n ≠ 0 := Complex.exp_ne_zero _
  induction j with
  | zero =>
    have he := rotation_equation hn I
    rw [Complex.I_mul_I, add_neg_cancel, zero_mul, mul_comm (rotation n) I] at he
    simpa [stableRoot] using (mul_eq_zero.mp he).resolve_left (by norm_num)
  | succ j ih =>
    let z := I * rotation n ^ (2*(j+1))
    have he := rotation_equation hn z
    have h1 : rotation n * z = stableRoot n (j+1) := by
      rw [stableRoot, pow_succ]
      unfold z
      ring
    have h2 : (rotation n)⁻¹ * z = stableRoot n j := by
      unfold z stableRoot
      rw [show 2*(j+1) = 2*j+1+1 by omega, pow_succ]
      field_simp
    rw [h1, h2, ih (by omega), mul_zero] at he
    apply (mul_eq_zero.mp he).resolve_left
    unfold z
    rw [← mul_assoc, Complex.I_mul_I, neg_one_mul, sub_neg_eq_add, rotation_pow]
    intro h
    have hi := congrArg Complex.im h
    rw [Complex.add_im, Complex.one_im, Complex.exp_ofReal_mul_I_im, zero_add,
      Complex.zero_im] at hi
    have hb := ang_bounds (n := n) (j := 2*(j+1)) (by omega) (by omega)
    exact (Real.sin_pos_of_pos_of_lt_pi hb.1 hb.2).ne' hi

#print axioms stableRoot_re_neg
#print axioms stableRoot_injective
#print axioms stableRoot_zero

end KiwiLean.R411
