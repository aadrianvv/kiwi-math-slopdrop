import NontorsionDivisor
namespace KiwiLean.P3a
open KiwiP3a
open Polynomial
open scoped BigOperators

/-- All nontorsion multiplicities, including ones outside the analytic disk,
are now specified by one finite integral Galois-invariant divisor. -/
theorem exists_integral_invariant_nontorsion_divisor
    {K J : Type*} [Field K] [CharZero K] [Algebra ℚ K] [Algebra.IsAlgebraic ℚ K]
    [IsAlgClosed K] [Fintype J] {k m : ℕ}
    (hk : 0 < k) (hm : 0 < m) (w : J → ℕ) (hw : ∀ i, k < w i)
    (F : ℂ → ℂ) (Q : ℤ[X]) (hQ : Q.coeff 0 = 1)
    (hfinite : ∀ z, ‖z‖ < 1 → analyticOrderAt F z ≠ ⊤)
    (hrec : ∀ y, ‖y‖ < 1 → y ≠ 0 →
      ((Q.map (algebraMap ℤ ℂ)).rootMultiplicity y : ℕ∞) =
        (∑ _ : Fin m, analyticOrderAt F (y ^ k)) + ∑ i, analyticOrderAt F (y ^ w i)) :
    ∃ μ : K → ℕ,
      {a | μ a ≠ 0}.Finite ∧
      (∀ a, μ a ≠ 0 → IsNontorsionPoint a ∧ IsIntegral ℤ a⁻¹) ∧
      (∀ a (e : K ≃+* K), μ (e a) = μ a) ∧
      (∀ y : K, IsNontorsionPoint y →
        m * μ (y ^ k) + ∑ i, μ (y ^ w i) = (Q.map (algebraMap ℤ K)).rootMultiplicity y) ∧
      (∀ (e : K →+* ℂ) (a : K), a ≠ 0 → ‖e a‖ < 1 → μ a = (analyticOrderAt F (e a)).toNat) := by
  classical
  let P := Q.map (algebraMap ℤ K)
  have hn : Q ≠ 0 := by
    intro h; rw [h, coeff_zero] at hQ; omega
  have hP : P ≠ 0 := (Polynomial.map_ne_zero_iff (f := algebraMap ℤ K) Int.cast_injective).mpr hn
  have hnat (a : K) (ha : IsNontorsionPoint a) :
      ∃ (B v : ℕ), ∀ (r : K → K), (∀ x, (r x)^k = x) → ∀ j ≥ B,
        divisorEval r w (fun z => P.rootMultiplicity z) m j a = v :=
    divisorEval_globally_nat hk hm w hw F Q hQ hfinite hrec ha.1 ha.2
  obtain ⟨μ,hzero,hstable,hrelation⟩ := exists_nontorsion_divisor hk hm w hw P hnat
  let r : K → K := fun x => Classical.choose (IsAlgClosed.exists_pow_nat_eq x hk)
  have hr (x : K) : (r x)^k = x := Classical.choose_spec (IsAlgClosed.exists_pow_nat_eq x hk)
  refine ⟨μ,finite_nontorsion_divisor_support hk hm w hP μ hzero hrelation,?_,?_,hrelation,?_⟩
  · intro a ha
    have H : IsNontorsionPoint a := by
      by_contra ht
      exact ha (hzero a ht)
    obtain ⟨B,hB⟩ := hstable a H
    exact ⟨H, integral_inv_of_divisorEval_ne_zero Q hQ hk w hw r hr H.1 (d:=B)
      (by change divisorEval r w (fun z => P.rootMultiplicity z) m B a ≠ 0
          rw [hB r hr B le_rfl]
          exact_mod_cast ha)⟩
  · intro a e
    apply nontorsion_divisor_invariant hk w μ hzero hstable e _ a
    dsimp [P]
    rw [Polynomial.map_map]
    congr
    exact Subsingleton.elim _ _
  · intro e a ha he
    have H : IsNontorsionPoint a := by
      refine ⟨ha, ?_⟩
      intro n hn heq
      have hh := congrArg (fun x : K => ‖e x‖) heq
      simp only [map_pow, norm_pow, map_one, norm_one] at hh
      exact (pow_lt_one₀ (norm_nonneg _) he hn.ne').ne hh
    obtain ⟨B,hB⟩ := hstable a H
    have hmap : P.map e = Q.map (algebraMap ℤ ℂ) := by
      dsimp [P]
      rw [Polynomial.map_map]
      congr
      exact Subsingleton.elim _ _
    have hrec' := hrec
    rw [← hmap] at hrec'
    obtain ⟨D,hD⟩ := embedded_disk_order_eq_divisorEval hk hm w hw F P hP
      e (a:=a) he ha hfinite hrec'
    have hB' := hB r hr (max B D) (le_max_left _ _)
    have hD' := hD r hr (max B D) (le_max_right _ _)
    exact_mod_cast hB'.symm.trans hD'

#print axioms exists_integral_invariant_nontorsion_divisor
end KiwiLean.P3a
