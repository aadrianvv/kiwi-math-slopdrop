import KiwiLean.R552.GeneratingDeletion
import KiwiLean.R552.LocalTestSolution
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-! # The uniform occupancy inequality and the real discrepancy

The exact finite matching polynomials and the solved local test give
the inequality for every positive activity, without a lower bound
on order (but with the reference block divisibility). This is
TRANSFER §2, independent of the later coefficient-transfer estimates.
-/

set_option autoImplicit false

open Set Finset SimpleGraph
open scoped BigOperators Polynomial
noncomputable section
namespace KiwiLean.R552

variable {V : Type*} [Fintype V] (G : SimpleGraph V)

theorem matchValue_zero : matchValue G 0 = 1 := by
  rw [matchValue_sum,Finset.sum_eq_single 0]
  · simp
  · intro t _ ht
    simp [zero_pow (Nat.pos_of_ne_zero ht).ne']
  · intro h
    exact (h (Finset.mem_range.mpr (Nat.zero_lt_succ _))).elim

variable [DecidableEq V] [DecidableRel G.Adj]

def leftTest (d : ℕ) (h : ℕ → ℝ) (r : ℕ) := ((d:ℝ)-r)*h r
def rightTest (h : ℕ → ℝ) (r : ℕ) := (r:ℝ) * (↑(r-1):ℝ) * h (r-1)

theorem test_identity {d : ℕ} (hr : G.IsRegularOfDegree d)
    (x c : ℝ) (h : ℕ → ℝ)
    (he : ∀ r ≤ d, leftTest d h r-x*rightTest h r = c-r) :
    weightedStatistic G x (leftTest d h) - x*weightedStatistic G x (rightTest h) =
      (Fintype.card V : ℝ)*c*matchValue G x - 2*(1+x*c)*matchDerivative G x := by
  have H := weightedStatistic_congr G hr (x := x)
    (F := fun r => 1 * leftTest d h r + (-x) * rightTest h r)
    (H := fun r => c * 1 + (-1) * (r:ℝ))
    (fun r hr => by simpa only [one_mul,mul_one,neg_mul, ← sub_eq_add_neg] using he r hr)
  rw [weightedStatistic_lin,weightedStatistic_lin,weightedStatistic_const_one,weightedStatistic_degree] at H
  simp only [one_mul,neg_mul, ← sub_eq_add_neg] at H
  rw [H]
  ring

/-- Comparison of logarithmic derivatives at every positive real activity. -/
theorem matchDerivative_ratio_le {q d : ℕ}
    (hd : 0 < d) (hn : Fintype.card V = 2 * q * d) (hr : G.IsRegularOfDegree d)
    {x : ℝ} (hx : 0 < x) :
    matchDerivative G x / matchValue G x ≤
      matchDerivative (blockGraph q d) x / matchValue (blockGraph q d) x := by
  obtain ⟨D,rfl⟩ : ∃ D : ℕ, d = D+1 := ⟨d-1,by omega⟩
  let H := blockGraph q (D+1)
  obtain ⟨h,hh,hp,_,he⟩ := exists_occupancyTest D hx
  let c : ℝ := ((D+1:ℕ):ℝ)*h 0
  have hc : 0 ≤ c := mul_nonneg (Nat.cast_nonneg _) (hp 0 (Nat.zero_le _)).le
  have hi (r : ℕ) (hr : r ≤ D+1) : leftTest (D+1) h r - x*rightTest h r = c-r := by
    have := he r hr
    dsimp [leftTest,rightTest,c]
    linarith
  have hG := test_identity G hr x c h hi
  have hH := test_identity H (blockGraph_regular q (D+1)) x c h hi
  have hs : 0 ≤ (Fintype.card V : ℝ)*c*matchValue G x - 2*(1+x*c)*matchDerivative G x := by
    rw [← hG]
    exact sub_nonneg.mpr (weighted_deletion G hr hx.le h hh)
  have heq : (Fintype.card V : ℝ)*c*matchValue H x = 2*(1+x*c)*matchDerivative H x := by
    have hc' : Fintype.card V = Fintype.card (BlockVertices q (D+1)) := by
      rw [hn,Fintype.card_prod,Fintype.card_sum,Fintype.card_fin,Fintype.card_fin]
      ring
    rw [hc']
    apply sub_eq_zero.mp
    have hB : x * weightedStatistic H x (rightTest h) =
        weightedStatistic H x (leftTest (D+1) h) := weighted_deletion_block q (D+1) x h
    rw [← hH,hB,sub_self]
  have hk : 0 < 2*(1+x*c) := by positivity
  have hP := matchValue_pos G hx.le
  have hQ := matchValue_pos H hx.le
  have hmul := mul_nonneg hs hQ.le
  have hrw :
      ((Fintype.card V : ℝ)*c*matchValue G x - 2*(1+x*c)*matchDerivative G x) *
        matchValue H x =
      (2*(1+x*c)) * (matchDerivative H x * matchValue G x - matchDerivative G x * matchValue H x) := calc
    _ = ((Fintype.card V : ℝ)*c*matchValue H x)*matchValue G x -
        2*(1+x*c)*matchDerivative G x*matchValue H x := by ring
    _ = _ := by rw [heq]; ring
  rw [hrw] at hmul
  exact (div_le_div_iff₀ hP hQ).mpr
    (sub_nonneg.mp (nonneg_of_mul_nonneg_right hmul hk))

def logDiscrepancy (q d : ℕ) (x : ℝ) : ℝ :=
  Real.log (matchValue (blockGraph q d) x) - Real.log (matchValue G x)

omit [DecidableEq V] [DecidableRel G.Adj] in
theorem logDiscrepancy_hasDerivAt (q d : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    HasDerivAt (logDiscrepancy G q d)
      (matchDerivative (blockGraph q d) x / matchValue (blockGraph q d) x -
        matchDerivative G x / matchValue G x) x :=
  (((realMatchingPolynomial (blockGraph q d)).hasDerivAt x).log (matchValue_pos _ hx).ne').sub
    (((realMatchingPolynomial G).hasDerivAt x).log (matchValue_pos _ hx).ne')

theorem logDiscrepancy_mono {q d : ℕ} (hd : 0 < d)
    (hn : Fintype.card V = 2*q*d) (hr : G.IsRegularOfDegree d) :
    MonotoneOn (logDiscrepancy G q d) (Ici 0) := by
  apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
  · intro x hx
    exact (logDiscrepancy_hasDerivAt G q d hx).continuousAt.continuousWithinAt
  · intro x hx
    rw [interior_Ici] at hx
    exact (logDiscrepancy_hasDerivAt G q d (le_of_lt hx)).differentiableAt.differentiableWithinAt
  · intro x hx
    rw [interior_Ici] at hx
    rw [(logDiscrepancy_hasDerivAt G q d (le_of_lt hx)).deriv]
    exact sub_nonneg.mpr (matchDerivative_ratio_le G hd hn hr hx)

theorem logDiscrepancy_nonneg {q d : ℕ} (hd : 0 < d)
    (hn : Fintype.card V = 2*q*d) (hr : G.IsRegularOfDegree d) {x : ℝ} (hx : 0 ≤ x) :
    0 ≤ logDiscrepancy G q d x := by
  have := logDiscrepancy_mono G hd hn hr (Set.mem_Ici.mpr (le_rfl : (0:ℝ) ≤ 0))
    (Set.mem_Ici.mpr hx) hx
  simpa [logDiscrepancy,matchValue_zero] using this

theorem matchValue_le_blocks {q d : ℕ} (hd : 0 < d)
    (hn : Fintype.card V = 2*q*d) (hr : G.IsRegularOfDegree d) {x : ℝ} (hx : 0 ≤ x) :
    matchValue G x ≤ matchValue (blockGraph q d) x := by
  have he := sub_nonneg.mp (logDiscrepancy_nonneg G hd hn hr hx)
  exact (Real.strictMonoOn_log.le_iff_le (matchValue_pos _ hx) (matchValue_pos _ hx)).1 he

#print axioms logDiscrepancy_mono
#print axioms matchValue_le_blocks
end KiwiLean.R552
