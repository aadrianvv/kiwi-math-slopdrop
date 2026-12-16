import KiwiLean.R552.Occupancy
import KiwiLean.R552.LocalSlack

/-! # Exact occupancy discrepancy in terms of finite matching slack

Normalized tilted sums are the actual Gibbs expectations: the weight
of each matching of size t is x^t divided by the partition function.
No probabilistic comparison or approximation has been assumed.
-/

set_option autoImplicit false

open Set Finset SimpleGraph
open scoped BigOperators
noncomputable section
namespace KiwiLean.R552

variable {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableEq V] [DecidableRel G.Adj]

omit [DecidableRel G.Adj] in
def gibbsMean (x : ℝ) (F : Finset (Sym2 V) → ℝ) : ℝ :=
  (∑ t ∈ range (matchLimit V+1), x^t * ∑ M : SizedMatching G t, F M.1) / matchValue G x

omit [DecidableEq V] [DecidableRel G.Adj] in
theorem gibbsMean_one {x : ℝ} (hx : 0 ≤ x) :
    gibbsMean G x (fun _ => 1) = 1 := by
  rw [gibbsMean,div_eq_one_iff_eq (matchValue_pos G hx).ne', matchValue_sum]
  simp only [Finset.sum_const, nsmul_eq_mul,Finset.card_univ, mul_one, matchingCount_eq_card]

private theorem weighted_slack {d : ℕ} (hr : G.IsRegularOfDegree d) (x : ℝ) (h : ℕ → ℝ) :
    weightedStatistic G x (leftTest d h) - x * weightedStatistic G x (rightTest h) =
      x * ∑ t ∈ range (matchLimit V+1), x^t * ∑ M : SizedMatching G t, graphSlack G M.1 h := by
  rw [show weightedStatistic G x (leftTest d h) =
    x * ∑ t ∈ range (matchLimit V+1), x^t * deletionStatistic G (t+1) (leftTest d h)
      from weightedLeftShift G hr x h]
  rw [weightedStatistic,← mul_sub]
  apply congrArg (x * ·)
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [← mul_sub]
  exact congrArg (x^t * ·) (deletionStatistic_slack G hr h)

theorem discrepancy_derivative_of_test {q d : ℕ}
    (hn : Fintype.card V = 2*q*d) (hr : G.IsRegularOfDegree d)
    {x : ℝ} (hx : 0 < x) (h : ℕ → ℝ) {c : ℝ} (hc : 0 ≤ c)
    (he : ∀ r ≤ d, leftTest d h r-x*rightTest h r = c-r) :
    x * deriv (logDiscrepancy G q d) x =
      x^2 / (2*(1+x*c)) * gibbsMean G x (fun M => graphSlack G M h) := by
  let H := blockGraph q d
  let A := 2*(1+x*c)
  let n := (Fintype.card V : ℝ)
  let S := ∑ t ∈ range (matchLimit V+1), x^t * ∑ M : SizedMatching G t, graphSlack G M.1 h
  have hA : 0 < A := by dsimp [A]; positivity
  have hP := matchValue_pos G hx.le
  have hQ := matchValue_pos H hx.le
  have hG := (weighted_slack G hr x h).symm.trans (test_identity G hr x c h he)
  change x * S = n*c*matchValue G x - A*matchDerivative G x at hG
  have hH := test_identity H (blockGraph_regular q d) x c h he
  have hB : x * weightedStatistic H x (rightTest h) =
      weightedStatistic H x (leftTest d h) := weighted_deletion_block q d x h
  have hNV : Fintype.card V = Fintype.card (BlockVertices q d) := by
    rw [hn,Fintype.card_prod,Fintype.card_sum,Fintype.card_fin,Fintype.card_fin]
    ring
  have hratio : matchDerivative H x / matchValue H x = n*c/A := by
    apply (div_eq_div_iff hQ.ne' hA.ne').mpr
    have hNcast : n = (Fintype.card (BlockVertices q d) : ℝ) := by
      dsimp only [n]
      exact_mod_cast hNV
    rw [hNcast]
    change matchDerivative H x * A = _
    rw [mul_comm (matchDerivative H x) A]
    exact sub_eq_zero.mp (hH.symm.trans (sub_eq_zero.mpr hB.symm)) |>.symm
  rw [(logDiscrepancy_hasDerivAt G q d hx.le).deriv]
  change x * (matchDerivative H x / matchValue H x - matchDerivative G x / matchValue G x) =
    x^2 / A * (S / matchValue G x)
  rw [hratio]
  calc
    _ = x * ((n*c*matchValue G x - A*matchDerivative G x) / (A*matchValue G x)) := by
      field_simp [hP.ne', hA.ne']
    _ = _ := by rw [← hG]; field_simp [hP.ne', hA.ne']

/-- Eq. (4) of QUADRATIC, with the exact solved local test and the
actual normalized sum over all finite matchings. -/
theorem exists_discrepancy_derivative_slack {q D : ℕ}
    (hn : Fintype.card V = 2*q*(D+1)) (hr : G.IsRegularOfDegree (D+1))
    {x : ℝ} (hx : 0 < x) :
    ∃ h : ℕ → ℝ, Antitone h ∧ (∀ i ≤ D, 0 < h i) ∧ (∀ i < D, h (i+1) < h i) ∧
      x * deriv (logDiscrepancy G q (D+1)) x =
        x^2 / (2*(1+x*(((D+1:ℕ):ℝ)*h 0))) * gibbsMean G x (fun M => graphSlack G M h) := by
  obtain ⟨h,hh,hp,hs,he⟩ := exists_occupancyTest D hx
  refine ⟨h,hh,hp,hs,discrepancy_derivative_of_test G hn hr hx h
    (c := (((D+1:ℕ):ℝ)*h 0)) (by have hp' := hp 0 (Nat.zero_le _); positivity) ?_⟩
  intro r hr
  rw [leftTest,rightTest]
  convert he r hr using 1
  ring

#print axioms exists_discrepancy_derivative_slack
end KiwiLean.R552
