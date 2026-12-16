import KiwiLean.R552.CompletionCounts
import KiwiLean.R552.BlockUnion

/-!
# Log discrepancy for fixed-block sequences of finite graphs

The two graph-dependent inputs are explicit: the real-activity bound
and the retained integer count certificate with marked-edge estimates.
-/

set_option autoImplicit false
noncomputable section
open Filter Finset Polynomial
open scoped Topology
namespace KiwiLean.R552.Profile

theorem graph_gap {V : ℕ → Type*} [∀ n, Fintype (V n)] (G : ∀ n, SimpleGraph (V n))
    {d : ℕ → ℕ} (hd : Tendsto d atTop atTop)
    {q s : ℕ} [NeZero q] (hn : ∀ᶠ n in atTop, Fintype.card (V n) = 2*q*d n)
    (he : ∀ᶠ n in atTop, ∀ x : ℝ, 0 < x → value (matchingPolynomial (G n)) x ≤
      value (matchingPolynomial (blockGraph q (d n))) x)
    (hv : ∀ᶠ n in atTop, matchingCount (blockGraph q (d n)) (q*d n-s) ≤
      matchingCount (G n) (q*d n-s))
    {α β : Type*} [Fintype α] {C : Completions q s d α β}
    (hc : C.Counts (fun n => matchingPolynomial (G n))) :
    Tendsto (fun n =>
      Real.log (value (matchingPolynomial (blockGraph q (d n))) (q * (d n : ℝ))) -
      Real.log (value (matchingPolynomial (G n)) (q * (d n : ℝ)))) atTop (𝓝 0) := by
  classical
  simp only [matchingPolynomial_blockGraph] at he ⊢
  refine hc.discrepancy hd ?_ he ?_
  · filter_upwards [hn] with n h
    apply natDegree_le_iff_coeff_eq_zero.mpr
    intro k hk
    rw [coeff_matchingPolynomial]
    exact matchingCount_eq_zero_of_card_lt _ (by rw [h,Nat.mul_assoc]; omega)
  · simpa only [matchingCount_blockGraph,coeff_matchingPolynomial] using hv

#print axioms graph_gap
end KiwiLean.R552.Profile
