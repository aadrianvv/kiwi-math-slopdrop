import DivisorEvalIntegrality
namespace KiwiLean.P3a
open KiwiP3a
open Polynomial
open scoped BigOperators

/-- After a uniform cutoff, the divisor computation at a nontorsion anchor
is independent of radical choices and is a nonnegative integer. -/
theorem divisorEval_globally_nat {K J : Type*} [Field K] [CharZero K] [Algebra ℚ K]
    [Algebra.IsAlgebraic ℚ K] [Fintype J] {k m : ℕ}
    (hk : 0 < k) (hm : 0 < m) (w : J → ℕ) (hw : ∀ i, k < w i)
    (F : ℂ → ℂ) (Q : ℤ[X]) (hQ : Q.coeff 0 = 1)
    (hfinite : ∀ z, ‖z‖ < 1 → analyticOrderAt F z ≠ ⊤)
    (hrec : ∀ y, ‖y‖ < 1 → y ≠ 0 →
      ((Q.map (algebraMap ℤ ℂ)).rootMultiplicity y : ℕ∞) =
        (∑ _ : Fin m, analyticOrderAt F (y ^ k)) + ∑ i, analyticOrderAt F (y ^ w i))
    {a : K} (ha : a ≠ 0) (hnt : ∀ n : ℕ, 0 < n → a ^ n ≠ 1) :
    ∃ (B v : ℕ), ∀ (r : K → K), (∀ x, (r x)^k = x) → ∀ j ≥ B,
      divisorEval r w (fun z => (Q.map (algebraMap ℤ K)).rootMultiplicity z) m j a = v := by
  classical
  by_cases H : ∃ (r : K → K), (∀ x, (r x)^k = x) ∧ ∃ j,
      divisorEval r w (fun z => (Q.map (algebraMap ℤ K)).rootMultiplicity z) m j a ≠ 0
  · obtain ⟨r, hr, j, hj⟩ := H
    have hInt := integral_inv_of_divisorEval_ne_zero Q hQ hk w hw r hr ha hj
    obtain ⟨e,he⟩ := exists_disk_embedding_of_integral_inv ha hnt hInt
    have hn : Q ≠ 0 := by
      intro h; rw [h, coeff_zero] at hQ; omega
    let P := Q.map (algebraMap ℤ K)
    have hP : P ≠ 0 := (Polynomial.map_ne_zero_iff (f := algebraMap ℤ K) Int.cast_injective).mpr hn
    have hmap : P.map e.toRingHom = Q.map (algebraMap ℤ ℂ) := by
      dsimp [P]
      rw [Polynomial.map_map]
      congr
      exact Subsingleton.elim _ _
    have hrec' := hrec
    rw [← hmap] at hrec'
    obtain ⟨B,hB⟩ := embedded_disk_order_eq_divisorEval hk hm w hw F P hP
      e.toRingHom (a:=a) he ha hfinite hrec'
    exact ⟨B, (analyticOrderAt F (e a)).toNat, hB⟩
  · refine ⟨0, 0, fun r hr j _ => ?_⟩
    by_contra hn
    exact H ⟨r,hr,j,by simpa only [Nat.cast_zero] using hn⟩

#print axioms divisorEval_globally_nat
end KiwiLean.P3a
