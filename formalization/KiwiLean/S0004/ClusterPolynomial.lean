import KiwiLean.S0004.ShiftedAverage
import KiwiLean.S0004.Strictness
import Mathlib.Tactic.Positivity

/-! S0004 §4: the clustered-abscissae polynomial, the shifted integral and
its strict midpoint. The coefficients are indexed by the nontrivial chain
assignments and equal the positive products b_S b_(I\S). This does not claim
the determinant limit that supplies these coefficients. -/
namespace KiwiLean.S0004

open Polynomial MeasureTheory
open scoped Polynomial BigOperators

variable {τ Ω : Type*} [MeasurableSpace Ω]

noncomputable def clusterPolynomial (s : Finset τ) (m : ℕ) (W : ℝ)
    (b : τ → ℝ) (k : τ → ℕ) : ℝ[X] :=
  ∑ j ∈ s, C (b j) * X^(k j) * (C W-X)^(m-k j)

lemma clusterPolynomial_eval (s : Finset τ) (m : ℕ) (W : ℝ)
    (b : τ → ℝ) (k : τ → ℕ) (u : ℝ) :
    (clusterPolynomial s m W b k).eval u = ∑ j ∈ s, b j * u^(k j) * (W-u)^(m-k j) := by
  simp [clusterPolynomial,eval_finsetSum]

/-- The nontrivial chain assignments yield a polynomial vanishing at zero and
strictly positive at W/2, so no constant polynomial can result. -/
theorem clusterPolynomial_nonconstant (s : Finset τ) (hs : s.Nonempty)
    (m : ℕ) (W : ℝ) (hW : 0 < W) (b : τ → ℝ) (k : τ → ℕ)
    (hb : ∀ j ∈ s, 0 < b j) (hk : ∀ j ∈ s, 0 < k j ∧ k j < m) :
    0 < (clusterPolynomial s m W b k).natDegree := by
  let P := clusterPolynomial s m W b k
  have h0 : P.eval 0 = 0 := by
    change (clusterPolynomial s m W b k).eval 0 = 0
    rw [clusterPolynomial_eval]
    apply Finset.sum_eq_zero
    intro j hj
    simp [zero_pow (ne_of_gt (hk j hj).1)]
  have hp : 0 < P.eval (W/2) := by
    change 0 < (clusterPolynomial s m W b k).eval (W/2)
    rw [clusterPolynomial_eval]
    apply Finset.sum_pos (fun j hj => ?_) hs
    have hb' := hb j hj
    have hW' : 0 < W-W/2 := by linarith
    positivity
  by_contra hn
  have hdeg : P.natDegree = 0 := Nat.eq_zero_of_not_pos hn
  have hC := eq_C_of_natDegree_eq_zero hdeg
  rw [hC,eval_C] at hp h0
  linarith

/-- The strict cluster gain once the integral is even and its root is concave.
All polynomial/averaging algebra needed for strictness is discharged; the
concavity input belongs to the mixed-volume theorem and the cluster limit. -/
theorem strict_cluster_average (μ : Measure Ω) (s : Finset τ) (hs : s.Nonempty)
    (m : ℕ) (W : ℝ) (hW : 0 < W) (b : τ → ℝ) (k : τ → ℕ)
    (hb : ∀ j ∈ s, 0 < b j) (hk : ∀ j ∈ s, 0 < k j ∧ k j < m)
    (a : Ω → ℝ) (δ : ℝ) (hd : δ ≠ 0) (hm : μ.real Set.univ ≠ 0)
    (hint : ∀ j ∈ Finset.range ((clusterPolynomial s m W b k).natDegree+1),
      Integrable (fun ω => ((clusterPolynomial s m W b k).comp (C (a ω)+C δ*X)).coeff j) μ)
    {g : ℝ → ℝ} (hg : ConcaveOn ℝ (Set.Icc (-1) 1) g)
    (he : ∀ t, t ∈ Set.Icc (-1 : ℝ) 1 → g (-t) = g t)
    (hval : ∀ t ∈ Set.Icc (-1 : ℝ) 1,
      (∫ ω, (clusterPolynomial s m W b k).eval (a ω+δ*t) ∂μ) = (g t)^(m+2)) :
    g 1 < g 0 := by
  let P := clusterPolynomial s m W b k
  have hp : 0 < P.natDegree := clusterPolynomial_nonconstant s hs m W hW b k hb hk
  exact strict_midpoint_of_polynomial_power (shiftedAverage μ P a δ) (m+2)
    (shiftedAverage_nonconstant μ P a δ hd hm hp) hg he
    (fun t ht => (eval_shiftedAverage μ P a δ hd hint t).trans (hval t ht))

end KiwiLean.S0004
