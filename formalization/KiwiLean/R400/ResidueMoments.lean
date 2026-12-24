import Mathlib.LinearAlgebra.Lagrange
import Mathlib.Topology.Algebra.Polynomial
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Tactic

/-!
# R400 §4: exact residue moments and the weighted contradiction

A polynomial numerator whose degree is low enough forces every small
test polynomial to give a vanishing residue moment. The proof extracts
the coefficient of degree q-1 in its Lagrange interpolation. We also
connect the rational pole weights to actual punctured-neighborhood
residue limits and close the two signed-weight contradictions when the
given approximation errors are below the respective imbalance ratios.

The degree bound from the argument principle and the approximation
error estimates are explicit inputs, not established here.
-/

open Complex Polynomial Filter Set
open scoped Topology

namespace KiwiLean.R400

variable {ι : Type*} [DecidableEq ι]

/-- The simple-pole coefficient of the rational function X/P₀,
with P₀ the polynomial vanishing at the distinct marked points. -/
noncomputable def rationalPoleWeight (marks : Finset ι) (nodes : ι → ℂ)
    (numerator : ℂ[X]) (i : ι) : ℂ :=
  numerator.eval (nodes i) / (Lagrange.nodal (marks.erase i) nodes).eval (nodes i)

/-- A low degree of X*T eliminates the degree-(q−1) coefficient and
therefore the entire sum of its weighted evaluations. -/
theorem rationalPoleWeight_moment_of_degree (marks : Finset ι) (nodes : ι → ℂ)
    (distinct : Set.InjOn nodes marks) (numerator test : ℂ[X])
    (low : (numerator * test).degree < ((marks.card - 1 : ℕ) : WithBot ℕ)) :
    ∑ i ∈ marks, rationalPoleWeight marks nodes numerator i * test.eval (nodes i) = 0 := by
  have interpolateBound : (numerator * test).degree < (marks.card : WithBot ℕ) :=
    low.trans_le (by exact_mod_cast Nat.sub_le marks.card 1)
  have coefficient := Lagrange.coeff_eq_sum distinct interpolateBound
  calc
    _ = ∑ i ∈ marks, (numerator * test).eval (nodes i) / ∏ j ∈ marks.erase i, (nodes i - nodes j) := by
      apply Finset.sum_congr rfl
      intro i _
      rw [rationalPoleWeight, Lagrange.eval_nodal, Polynomial.eval_mul, div_mul_eq_mul_div]
    _ = (numerator * test).coeff (marks.card - 1) := coefficient.symm
    _ = 0 := Polynomial.coeff_eq_zero_of_degree_lt low

/-- The exact finite moment budget from a numerator degree at most
q−t−1. A zero test polynomial is included. -/
theorem rationalPoleWeight_moment (marks : Finset ι) (nodes : ι → ℂ)
    (distinct : Set.InjOn nodes marks) (numerator test : ℂ[X]) {t : ℕ}
    (decay : numerator.natDegree + t + 1 ≤ marks.card) (testDegree : test.degree < (t : WithBot ℕ)) :
    ∑ i ∈ marks, rationalPoleWeight marks nodes numerator i * test.eval (nodes i) = 0 := by
  by_cases testZero : test = 0
  · simp [testZero]
  have testSmall := (Polynomial.natDegree_lt_iff_degree_lt testZero).2 testDegree
  have degreeProduct := Polynomial.natDegree_mul_le (p := numerator) (q := test)
  have below : (numerator * test).natDegree < marks.card - 1 := by omega
  exact rationalPoleWeight_moment_of_degree marks nodes distinct numerator test
    (Polynomial.degree_le_natDegree.trans_lt (by exact_mod_cast below))

/-- With M = exp(L)X/P₀ around a puncture, its actual simple-pole residue
limit identifies the rational pole coefficient. This only assumes the
limit for M, not the value of the rational coefficient. -/
theorem rationalPoleWeight_eq_residue_mul_exp_neg (marks : Finset ι) (nodes : ι → ℂ)
    (distinct : Set.InjOn nodes marks) (numerator : ℂ[X]) {L M : ℂ → ℂ}
    {i : ι} (marked : i ∈ marks) (Lcontinuous : ContinuousAt L (nodes i))
    (presentation : M =ᶠ[𝓝[≠] (nodes i)] fun z =>
      Complex.exp (L z) * numerator.eval z / (Lagrange.nodal marks nodes).eval z)
    (σ : ℂ) (residue : Tendsto (fun z => (z - nodes i) * M z) (𝓝[≠] (nodes i)) (𝓝 σ)) :
    rationalPoleWeight marks nodes numerator i = σ * Complex.exp (-L (nodes i)) := by
  let other := Lagrange.nodal (marks.erase i) nodes
  have denominator : other.eval (nodes i) ≠ 0 := by
    apply Lagrange.eval_nodal_not_at_node
    intro j hj eq
    obtain ⟨ne, inMarks⟩ := Finset.mem_erase.1 hj
    exact ne ((distinct marked inMarks eq).symm)
  let regular (z : ℂ) := Complex.exp (L z) * numerator.eval z / other.eval z
  have analyticLimit : ContinuousAt regular (nodes i) :=
    ((Complex.continuous_exp.continuousAt.comp Lcontinuous).mul numerator.continuous.continuousAt).div
      other.continuous.continuousAt denominator
  have nearEq : (fun z => (z - nodes i) * M z) =ᶠ[𝓝[≠] (nodes i)] regular := by
    have punctured : ∀ᶠ z in 𝓝[≠] (nodes i), z ≠ nodes i := self_mem_nhdsWithin
    filter_upwards [presentation, punctured] with z equation notNode
    have split : (Lagrange.nodal marks nodes).eval z = (z - nodes i) * other.eval z := by
      rw [Lagrange.nodal_eq_mul_nodal_erase (v := nodes) marked, Polynomial.eval_mul,
        Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
    change (z - nodes i) * M z = _
    change M z = Complex.exp (L z) * numerator.eval z / (Lagrange.nodal marks nodes).eval z at equation
    rw [equation, split]
    calc
      _ = (z - nodes i) * (Complex.exp (L z) * numerator.eval z) /
          ((z - nodes i) * other.eval z) := (mul_div_assoc _ _ _).symm
      _ = regular z := mul_div_mul_left _ _ (sub_ne_zero.mpr notNode)
  have tends : Tendsto (fun z => (z - nodes i) * M z) (𝓝[≠] (nodes i)) (𝓝 (regular (nodes i))) :=
    (analyticLimit.tendsto.mono_left nhdsWithin_le_nhds).congr' nearEq.symm
  have same := tendsto_nhds_unique residue tends
  change numerator.eval (nodes i) / other.eval (nodes i) = σ * Complex.exp (-L (nodes i))
  rw [same, Complex.exp_neg, show regular (nodes i) = Complex.exp (L (nodes i)) *
    numerator.eval (nodes i) / other.eval (nodes i) from rfl]
  field_simp [denominator, Complex.exp_ne_zero _]

/-- The exact §4 equation (8), keeping separate the argument-principle
degree budget and the simple-pole identification. -/
theorem goldberg_residue_moment (marks : Finset ι) (nodes : ι → ℂ)
    (distinct : Set.InjOn nodes marks) (numerator test : ℂ[X]) {t : ℕ}
    {L : ℂ → ℂ} {σ : ι → ℂ}
    (decay : numerator.natDegree + t + 1 ≤ marks.card) (testDegree : test.degree < (t : WithBot ℕ))
    (pole : ∀ i ∈ marks, rationalPoleWeight marks nodes numerator i = σ i * Complex.exp (-L (nodes i))) :
    ∑ i ∈ marks, σ i * Complex.exp (-L (nodes i)) * test.eval (nodes i) = 0 := by
  have moment := rationalPoleWeight_moment marks nodes distinct numerator test decay testDegree
  calc
    _ = ∑ i ∈ marks, rationalPoleWeight marks nodes numerator i * test.eval (nodes i) := by
      apply Finset.sum_congr rfl
      intro i hi
      rw [pole i hi]
    _ = 0 := moment

omit [DecidableEq ι] in
/-- A vanished weighted moment is impossible when every test value lies
strictly closer to one than the signed-mass imbalance permits. -/
theorem weighted_moment_impossible (marks : Finset ι) (weight testValue : ι → ℂ) (error : ℝ)
    (positiveMass : 0 < ∑ i ∈ marks, ‖weight i‖)
    (imbalance : error * (∑ i ∈ marks, ‖weight i‖) ≤ ‖∑ i ∈ marks, weight i‖)
    (moment : ∑ i ∈ marks, weight i * testValue i = 0)
    (nearOne : ∀ i ∈ marks, ‖testValue i - 1‖ < error) : False := by
  obtain ⟨j, jIn, jMass⟩ := (Finset.sum_pos_iff_of_nonneg (fun i _ => norm_nonneg (weight i))).1 positiveMass
  have testError : (∑ i ∈ marks, weight i * (testValue i - 1)) = -(∑ i ∈ marks, weight i) := by
    simp only [mul_sub, mul_one, Finset.sum_sub_distrib, moment, zero_sub]
  have strict : ∑ i ∈ marks, ‖weight i * (testValue i - 1)‖ <
      ∑ i ∈ marks, ‖weight i‖ * error := by
    apply Finset.sum_lt_sum
    · intro i hi
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_left (nearOne i hi).le (norm_nonneg _)
    · refine ⟨j, jIn, ?_⟩
      rw [norm_mul]
      exact mul_lt_mul_of_pos_left (nearOne j jIn) jMass
  have absurd : ‖∑ i ∈ marks, weight i‖ < ‖∑ i ∈ marks, weight i‖ :=
    calc
      ‖∑ i ∈ marks, weight i‖ = ‖∑ i ∈ marks, weight i * (testValue i - 1)‖ := by
        rw [testError, norm_neg]
      _ ≤ _ := norm_sum_le _ _
      _ < ∑ i ∈ marks, ‖weight i‖ * error := strict
      _ = error * (∑ i ∈ marks, ‖weight i‖) := by rw [← Finset.sum_mul, mul_comm]
      _ ≤ _ := imbalance
  exact lt_irrefl _ absurd

/-- The sign convention in the Goldberg logarithmic derivative:
one-point multiplicities minus zero multiplicities. -/
def signedMarkWeight (zeroMultiplicity oneMultiplicity : ι → ℕ) (i : ι) : ℂ :=
  (oneMultiplicity i : ℂ) - (zeroMultiplicity i : ℂ)

omit [DecidableEq ι] in
private theorem signedMarkWeight_sum (marks : Finset ι) (zeros ones : ι → ℕ) :
    ∑ i ∈ marks, signedMarkWeight zeros ones i =
      (↑(∑ i ∈ marks, ones i) : ℂ) - (↑(∑ i ∈ marks, zeros i) : ℂ) := by
  simp only [signedMarkWeight, Finset.sum_sub_distrib, Nat.cast_sum]

omit [DecidableEq ι] in
private theorem signedMarkWeight_total_norm (marks : Finset ι) (zeros ones : ι → ℕ)
    (exclusive : ∀ i ∈ marks, zeros i = 0 ∨ ones i = 0) :
    ∑ i ∈ marks, ‖signedMarkWeight zeros ones i‖ =
      (↑(∑ i ∈ marks, zeros i) : ℝ) + (↑(∑ i ∈ marks, ones i) : ℝ) := by
  rw [Nat.cast_sum, Nat.cast_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i hi
  rcases exclusive i hi with hz | ho
  · simp [signedMarkWeight, hz]
  · simp [signedMarkWeight, ho]

omit [DecidableEq ι] in
/-- Exact two-case numerical balances for the final contradiction. -/
theorem trace_ten_weighted_moment_impossible (marks : Finset ι) (zeros ones : ι → ℕ)
    (exclusive : ∀ i ∈ marks, zeros i = 0 ∨ ones i = 0)
    (testValue : ι → ℂ) (error : ℝ)
    (cases :
      ((∑ i ∈ marks, zeros i) = 3 ∧ (∑ i ∈ marks, ones i) = 1 ∧ error = 1 / 2) ∨
      ((∑ i ∈ marks, zeros i) = 2 ∧ (∑ i ∈ marks, ones i) = 3 ∧ error = 1 / 5))
    (moment : ∑ i ∈ marks, signedMarkWeight zeros ones i * testValue i = 0)
    (nearOne : ∀ i ∈ marks, ‖testValue i - 1‖ < error) : False := by
  have masses := signedMarkWeight_total_norm marks zeros ones exclusive
  have signed := signedMarkWeight_sum marks zeros ones
  apply weighted_moment_impossible marks (signedMarkWeight zeros ones) testValue error _ _ moment nearOne
  · rw [masses]
    rcases cases with ⟨hz, ho, _⟩ | ⟨hz, ho, _⟩ <;> rw [hz, ho] <;> norm_num
  · rw [masses, signed]
    rcases cases with ⟨hz, ho, he⟩ | ⟨hz, ho, he⟩
    · rw [hz, ho, he]
      have eq : ((1 : ℕ) : ℂ) - ((3 : ℕ) : ℂ) = ((-2 : ℤ) : ℂ) := by norm_num
      rw [eq, Complex.norm_intCast]
      norm_num
    · rw [hz, ho, he]
      have eq : ((3 : ℕ) : ℂ) - ((2 : ℕ) : ℂ) = ((1 : ℤ) : ℂ) := by norm_num
      rw [eq, Complex.norm_intCast]
      norm_num

/-- The concluding contradiction from the exact §4 inputs. Degree budgets
from winding and the two approximation errors remain explicit. -/
theorem goldberg_trace_ten_contradiction (marks : Finset ι) (nodes : ι → ℂ)
    (distinct : Set.InjOn nodes marks) (zeros ones : ι → ℕ)
    (exclusive : ∀ i ∈ marks, zeros i = 0 ∨ ones i = 0)
    (numerator test : ℂ[X]) {L : ℂ → ℂ} {t : ℕ} (error : ℝ)
    (decay : numerator.natDegree + t + 1 ≤ marks.card) (testDegree : test.degree < (t : WithBot ℕ))
    (cases :
      ((∑ i ∈ marks, zeros i) = 3 ∧ (∑ i ∈ marks, ones i) = 1 ∧ error = 1 / 2) ∨
      ((∑ i ∈ marks, zeros i) = 2 ∧ (∑ i ∈ marks, ones i) = 3 ∧ error = 1 / 5))
    (pole : ∀ i ∈ marks, rationalPoleWeight marks nodes numerator i =
      signedMarkWeight zeros ones i * Complex.exp (-L (nodes i)))
    (nearOne : ∀ i ∈ marks, ‖test.eval (nodes i) * Complex.exp (-L (nodes i)) - 1‖ < error) : False := by
  apply trace_ten_weighted_moment_impossible marks zeros ones exclusive
    (fun i => test.eval (nodes i) * Complex.exp (-L (nodes i))) error cases _ nearOne
  have m := goldberg_residue_moment marks nodes distinct numerator test decay testDegree pole
  calc
    _ = ∑ i ∈ marks, signedMarkWeight zeros ones i * Complex.exp (-L (nodes i)) * test.eval (nodes i) := by
      apply Finset.sum_congr rfl
      intro i _
      ring
    _ = 0 := m

/-- At the actual punctures, supply the local presentation and residues of
M; the rational residue identities themselves are then discharged. -/
theorem goldberg_trace_ten_contradiction_of_punctured_data (marks : Finset ι) (nodes : ι → ℂ)
    (distinct : Set.InjOn nodes marks) (zeros ones : ι → ℕ)
    (exclusive : ∀ i ∈ marks, zeros i = 0 ∨ ones i = 0)
    (numerator test : ℂ[X]) {L M : ℂ → ℂ} {t : ℕ} (error : ℝ)
    (decay : numerator.natDegree + t + 1 ≤ marks.card) (testDegree : test.degree < (t : WithBot ℕ))
    (cases :
      ((∑ i ∈ marks, zeros i) = 3 ∧ (∑ i ∈ marks, ones i) = 1 ∧ error = 1 / 2) ∨
      ((∑ i ∈ marks, zeros i) = 2 ∧ (∑ i ∈ marks, ones i) = 3 ∧ error = 1 / 5))
    (continuous : ∀ i ∈ marks, ContinuousAt L (nodes i))
    (presentation : ∀ i ∈ marks, M =ᶠ[𝓝[≠] (nodes i)] fun z =>
      Complex.exp (L z) * numerator.eval z / (Lagrange.nodal marks nodes).eval z)
    (residue : ∀ i ∈ marks, Tendsto (fun z => (z - nodes i) * M z) (𝓝[≠] (nodes i))
      (𝓝 (signedMarkWeight zeros ones i)))
    (nearOne : ∀ i ∈ marks, ‖test.eval (nodes i) * Complex.exp (-L (nodes i)) - 1‖ < error) : False :=
  goldberg_trace_ten_contradiction marks nodes distinct zeros ones exclusive numerator test error
    decay testDegree cases (fun i hi =>
      rationalPoleWeight_eq_residue_mul_exp_neg marks nodes distinct numerator hi (continuous i hi)
        (presentation i hi) (signedMarkWeight zeros ones i) (residue i hi)) nearOne

end KiwiLean.R400
