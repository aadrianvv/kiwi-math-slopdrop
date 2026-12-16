import KiwiLean.R552.MatchingReversedFactors
import KiwiLean.R552.Occupancy
import KiwiLean.R552.TiltComparison

/-! # Exact transfer from graph matching polynomials to padded tilted rates -/

set_option autoImplicit false

open Polynomial
open scoped Polynomial
noncomputable section
namespace KiwiLean.R552

variable {V : Type*} [Fintype V] (G : SimpleGraph V)

theorem exists_padded_matching_rates [DecidableEq V] {M : ℕ}
    (hM : Fintype.card V ≤ 2*M) :
    ∃ p : Multiset ℝ, p.card = M ∧ (∀ a ∈ p, 0 ≤ a) ∧
      realMatchingPolynomial G = ratePolynomial p := by
  obtain ⟨s,hs,hcard,hP⟩ := realMatchingPolynomial_factors G
  have hc := hcard.trans_le (realMatchingPolynomial_degree_le G hM)
  refine ⟨Multiset.replicate (M-s.card) 0 + s, ?_, ?_, ?_⟩
  · simpa only [Multiset.card_add, Multiset.card_replicate] using Nat.sub_add_cancel hc
  · intro a ha
    rcases Multiset.mem_add.mp ha with h | h
    · rw [Multiset.eq_of_mem_replicate h]
    · exact (hs a h).le
  · simpa [ratePolynomial, Multiset.map_add, Multiset.prod_add, Multiset.map_replicate,
      Multiset.prod_replicate] using hP

theorem logRateGap_eq_logDiscrepancy {q d : ℕ} {p r : Multiset ℝ}
    (hp : realMatchingPolynomial G = ratePolynomial p)
    (hr : realMatchingPolynomial (blockGraph q d) = ratePolynomial r) :
    logRateGap p r = logDiscrepancy G q d := by
  funext x
  rw [logRateGap, ←hp, ←hr]
  rfl

theorem tiltedMean_le_of_regular [DecidableEq V] [DecidableRel G.Adj]
    {q d : ℕ} {p r : Multiset ℝ}
    (hd : 0 < d) (hn : Fintype.card V = 2*q*d) (hG : G.IsRegularOfDegree d)
    (hp : realMatchingPolynomial G = ratePolynomial p)
    (hr : realMatchingPolynomial (blockGraph q d) = ratePolynomial r)
    (hp0 : ∀ a ∈ p, 0 ≤ a) (hr0 : ∀ a ∈ r, 0 ≤ a) {x : ℝ} (hx : 0 < x) :
    tiltedMean p x ≤ tiltedMean r x := by
  have h₁ := logRateGap_hasDerivAt p r hp0 hr0 (Real.log x)
  rw [logRateGap_eq_logDiscrepancy G hp hr, Real.exp_log hx] at h₁
  have h₂ := (logDiscrepancy_hasDerivAt G q d (Real.exp_pos (Real.log x)).le).comp
    (Real.log x) (Real.hasDerivAt_exp (Real.log x))
  rw [Real.exp_log hx] at h₂
  have he := h₁.unique h₂
  exact sub_nonneg.mp (he ▸ mul_nonneg (sub_nonneg.mpr (matchDerivative_ratio_le G hd hn hG hx)) hx.le)

theorem tiltedPoly_ratePolynomial (p : Multiset ℝ)
    (hp : ∀ a ∈ p, 0 ≤ a) {x : ℝ} (hx : 0 ≤ x) :
    tiltedPoly (ratePolynomial p) x = bernoulliPGF (tiltedRates p x) := by
  simpa only [bernoulliPGF, tiltedRates, Multiset.map_map, Function.comp_def] using
    tiltedPoly_of_positive_factors (ratePolynomial p) p rfl hp hx

#print axioms exists_padded_matching_rates
#print axioms logRateGap_eq_logDiscrepancy
#print axioms tiltedMean_le_of_regular
#print axioms tiltedPoly_ratePolynomial
end KiwiLean.R552
