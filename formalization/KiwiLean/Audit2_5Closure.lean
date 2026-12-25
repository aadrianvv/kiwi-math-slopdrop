module

public import KiwiLean.Audit2_5Feigenbaum

@[expose] public section

namespace KiwiLean.Feigenbaum

open Polynomial

theorem audit_2_5_ranked_closure :
    (∀ n : ℕ, 2 ≤ n → (adjacencyReal n).charpoly.roots.Nodup) ∧
    (adjacencyReal 0).charpoly.roots.Nodup ∧
    ¬ (adjacencyReal 1).charpoly.roots.Nodup ∧
    (adjacencyReal 1).charpoly = (X-C 2)*(X+1)^2 ∧
    ∀ n i j : ℕ, Adj n i j ↔ ∃ k ≤ n, ∃ q : ℕ,
      (i=q*2^k ∧ j=(q+1)*2^k) ∨ (j=q*2^k ∧ i=(q+1)*2^k) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro n hn
    exact feigenbaum_simple_spectrum (Or.inr hn)
  · exact feigenbaum_simple_spectrum (Or.inl rfl)
  · rw [triangle_charpoly]
    have h1 : (X-C (2:ℝ)) ≠ 0 := by
      intro h
      have H := congrArg (Polynomial.eval 0) h
      norm_num at H
    have h2 : (X+1 : ℝ[X]) ≠ 0 := by
      intro h
      have H := congrArg (Polynomial.eval 0) h
      norm_num at H
    have hr : (X+1 : ℝ[X]).roots = {-1} := by
      simpa using (Polynomial.roots_X_add_C (R := ℝ) 1)
    rw [Polynomial.roots_mul (mul_ne_zero h1 (pow_ne_zero 2 h2)),
      Polynomial.roots_pow, Polynomial.roots_X_sub_C, hr]
    simp [Multiset.nodup_cons, two_smul]
  · exact triangle_charpoly
  · exact adj_dyadic

#print axioms feigenbaum_simple_spectrum
#print axioms triangle_charpoly
#print axioms adj_dyadic
#print axioms audit_2_5_ranked_closure

end KiwiLean.Feigenbaum
