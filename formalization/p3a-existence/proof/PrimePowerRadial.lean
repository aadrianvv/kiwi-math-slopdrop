import P3aRadialTorsionJoint

namespace KiwiLean.P3a

theorem prime_pow_div_gcd_shift {p a : ℕ} (hp : p.Prime) (ha : a ≠ 0) (j : ℕ) :
    p^j / (p^j).gcd a = p^(j-a.factorization p) := by
  apply Nat.factorization_inj
  · exact Nat.ne_of_gt (Nat.div_pos (Nat.gcd_le_left _ (pow_pos hp.pos _))
        (Nat.gcd_pos_of_pos_left _ (pow_pos hp.pos _)))
  · exact pow_ne_zero _ hp.ne_zero
  rw [Nat.factorization_div (Nat.gcd_dvd_left _ _),
      Nat.factorization_gcd (pow_ne_zero _ hp.ne_zero) ha, hp.factorization_pow,
      hp.factorization_pow]
  ext q
  by_cases h : q=p
  · subst q
    simp [Finsupp.tsub_apply,Finsupp.inf_apply]
    omega
  · simp [Finsupp.tsub_apply,Finsupp.inf_apply,h]

#print axioms prime_pow_div_gcd_shift

/-- Shift the radial profile on prime powers to a nonnegative sequence
with value zero at exponent zero. -/
theorem prime_power_nonnegative_recurrence {ι : Type*} [Fintype ι] [Nonempty ι]
    (w : ι → ℕ) (hw : ∀ i, 0 < w i) (D : Multiset ℕ) (f : ℕ → ℝ)
    (hf1 : f 1 = -((Fintype.card ι : ℝ)⁻¹))
    (hf : ∀ n > 0, -((Fintype.card ι : ℝ)⁻¹) ≤ f n)
    (hr : ∀ n > 1, (∑ i, f (n / n.gcd (w i))) = (D.count n : ℝ))
    {p : ℕ} (hp : p.Prime) :
    ∃ G : ℕ → ℝ, G 0 = 0 ∧ (∀ j, 0 ≤ G j) ∧
      ∀ j > 0, (∑ i, G (j - (w i).factorization p)) = 1 + (D.count (p^j) : ℝ) := by
  classical
  refine ⟨fun j => f (p^j) + (Fintype.card ι : ℝ)⁻¹, ?_, ?_, ?_⟩
  · simp [hf1]
  · intro j
    have H := hf (p^j) (pow_pos hp.pos j)
    linarith
  · intro j hj
    have hpow : 1 < p^j := one_lt_pow₀ hp.one_lt hj.ne'
    have h := hr (p^j) hpow
    simp_rw [prime_pow_div_gcd_shift hp (hw _).ne'] at h
    rw [Finset.sum_add_distrib, h, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    rw [mul_inv_cancel₀ (by exact_mod_cast Fintype.card_ne_zero : (Fintype.card ι : ℝ) ≠ 0)]
    exact add_comm _ _

#print axioms prime_power_nonnegative_recurrence
end KiwiLean.P3a
