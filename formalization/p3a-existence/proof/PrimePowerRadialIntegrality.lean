import PrimePowerRadial

namespace KiwiLean.P3a

/-- Since zero occurs once, the recurrence determines the next value with
coefficient one. Consequently an integral right-hand side forces integral values. -/
theorem radial_nat_profile_of_real_recurrence (B : Finset ℕ) (hz : 0 ∈ B)
    (F : ℕ → ℝ) (hF0 : F 0 = 0) (hF : ∀ n, 0 ≤ F n)
    (R : ℕ → ℤ) (hR : ∀ n > 0, (∑ i ∈ B, F (n-i)) = R n) :
    ∃ G : ℕ → ℕ, ∀ n, (G n : ℝ) = F n := by
  classical
  have hint (n : ℕ) : ∃ t : ℤ, (t : ℝ) = F n := by
    induction n using Nat.strong_induction_on with
    | h n ih =>
      by_cases hn : n = 0
      · exact ⟨0, by simp [hn,hF0]⟩
      let U := B.erase 0
      have hU (i : ℕ) (hi : i ∈ U) : n-i < n := by
        have hne := (Finset.mem_erase.mp hi).1
        omega
      let a (i : U) : ℤ := Classical.choose (ih _ (hU i.val i.property))
      have ha (i : U) : (a i : ℝ) = F (n-i.val) :=
        Classical.choose_spec (ih _ (hU i.val i.property))
      have hr := hR n (Nat.pos_of_ne_zero hn)
      have hs : (∑ i ∈ B, F (n-i)) = F n + ∑ i : U, F (n-i.val) := by
        rw [Finset.univ_eq_attach, Finset.sum_attach U (fun i : ℕ => F (n-i))]
        change (∑ i ∈ B, F (n-i)) = F n + ∑ i ∈ B.erase 0, F (n-i)
        simpa only [Nat.sub_zero] using (Finset.add_sum_erase B (fun i => F (n-i)) hz).symm
      rw [hs] at hr
      refine ⟨R n - ∑ i : U, a i, ?_⟩
      push_cast
      simp only [ha]
      linarith
  let t (n : ℕ) := Classical.choose (hint n)
  have he (n : ℕ) : (t n : ℝ) = F n := Classical.choose_spec (hint n)
  refine ⟨fun n => (t n).toNat, fun n => ?_⟩
  have hp : 0 ≤ t n := by exact_mod_cast he n ▸ hF n
  exact (by exact_mod_cast Int.toNat_of_nonneg hp : ((t n).toNat : ℝ) = (t n : ℝ)).trans (he n)

#print axioms radial_nat_profile_of_real_recurrence
end KiwiLean.P3a

namespace KiwiLean.P3a
open scoped BigOperators Classical

/-- At each prime of the common base, the shifted radial sequence of the
actual normalized count is an integral covering profile. -/
theorem prime_power_integral_recurrence {ι : Type*} [Fintype ι] [Nonempty ι]
    (w : ι → ℕ) (hw : ∀ i, 0 < w i) (D : Multiset ℕ) (f : ℕ → ℝ)
    (hf1 : f 1 = -((Fintype.card ι : ℝ)⁻¹))
    (hf : ∀ n > 0, -((Fintype.card ι : ℝ)⁻¹) ≤ f n)
    (hr : ∀ n > 1, (∑ i, f (n / n.gcd (w i))) = (D.count n : ℝ))
    {b p : ℕ} (hp : p.Prime) (ha : 0 < b.factorization p)
    (B : Finset ℕ) (hz : 0 ∈ B) (e : ι ≃ B)
    (he : ∀ i, w i = b ^ (e i).val) :
    ∃ G : ℕ → ℕ, G 0 = 0 ∧
      ∀ j > 0, (∑ k ∈ B, G (j - b.factorization p * k)) = 1 + D.count (p^j) := by
  obtain ⟨F,hF0,hF,hFR⟩ := prime_power_nonnegative_recurrence w hw D f hf1 hf hr hp
  let a := b.factorization p
  let S := B.image (a * ·)
  have hS0 : 0 ∈ S := Finset.mem_image.mpr ⟨0,hz,mul_zero _⟩
  have hs (g : ℕ → ℝ) (j : ℕ) : (∑ i ∈ S, g (j-i)) = ∑ i ∈ B, g (j-a*i) := by
    exact Finset.sum_image (fun _ _ _ _ h => Nat.eq_of_mul_eq_mul_left ha h)
  have hW (i : ι) : (w i).factorization p = a * (e i).val := by
    rw [he i, Nat.factorization_pow, Finsupp.smul_apply, nsmul_eq_mul, Nat.mul_comm]
    rfl
  have hrec (j : ℕ) (hj : 0 < j) : (∑ i ∈ S, F (j-i)) = ((1 : ℤ) + (D.count (p^j) : ℤ)) := by
    rw [hs, ←Finset.sum_attach B (fun i => F (j-a*i)),
      ←Finset.univ_eq_attach, ←e.sum_comp]
    simpa [hW] using hFR j hj
  obtain ⟨G,hG⟩ := radial_nat_profile_of_real_recurrence S hS0 F hF0 hF (fun j => (1 : ℤ) + (D.count (p^j) : ℤ)) (by
    intro j hj
    push_cast
    simpa using hrec j hj)
  refine ⟨G, by exact_mod_cast (hG 0).trans hF0, ?_⟩
  intro j hj
  have h := hrec j hj
  rw [hs] at h
  simp_rw [←hG] at h
  exact_mod_cast h

#print axioms prime_power_integral_recurrence
end KiwiLean.P3a
