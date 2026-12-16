import KiwiLean.R552.GibbsSums
import KiwiLean.R552.CubicLocalSlack
import KiwiLean.R552.GraphSlackStrict

/-! # Exact isolated-vacancy identity

Use the single-row test h*=1 at zero and 0 otherwise. Its right test
vanishes; its left test counts isolated free vertices, so the exact
deletion slack counts them with the indicated activity factor.
-/

set_option autoImplicit false

open Set Finset
open scoped BigOperators Classical
noncomputable section
namespace KiwiLean.R552

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

def isolatedFreeCount (M : Finset (Sym2 V)) : ℝ :=
  (((free M).filter (fun u => freeDegree G M u = 0)).card:ℝ)

def isolateTest (i : ℕ) : ℝ := if i=0 then 1 else 0

theorem isolateTest_antitone : Antitone isolateTest := by
  intro i j h
  by_cases hj : j=0
  · have hi : i=0 := by omega
    simp [hi,hj]
  · unfold isolateTest
    rw [show (if j=0 then (1:ℝ) else 0) = 0 by simp [hj]]
    split <;> norm_num

private theorem rightTest_isolate (r : ℕ) : rightTest isolateTest r = 0 := by
  cases r with
  | zero => simp [rightTest]
  | succ r =>
    by_cases h : r=0 <;> simp [rightTest,isolateTest,h]

private theorem leftTest_isolate (d r : ℕ) :
    leftTest d isolateTest r = if r=0 then (d:ℝ) else 0 := by
  by_cases h : r=0 <;> simp [leftTest,isolateTest,h]

private theorem free_sum_left_isolate (d : ℕ) (M : Finset (Sym2 V)) :
    ∑ u ∈ free M, leftTest d isolateTest (freeDegree G M u) = (d:ℝ)*isolatedFreeCount G M := by
  simp only [leftTest_isolate,← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul,isolatedFreeCount,mul_comm]

/-- The deletion-slack formula applies to arbitrary h, not only the
solution of the occupancy recurrence. -/
theorem gibbs_deletion_slack (x : ℝ) {d : ℕ} (hreg : G.IsRegularOfDegree d) (h : ℕ → ℝ) :
    ((weightedStatistic G x (leftTest d h)-x*weightedStatistic G x (rightTest h)) / matchValue G x) =
      x*gibbsMean G x (fun M => graphSlack G M h) := by
  rw [gibbsMean,← mul_div_assoc]
  apply congrArg (· / matchValue G x)
  rw [show weightedStatistic G x (leftTest d h) =
    x * ∑ t ∈ range (matchLimit V+1), x^t * deletionStatistic G (t+1) (leftTest d h)
      from weightedLeftShift G hreg x h]
  rw [weightedStatistic,← mul_sub]
  apply congrArg (x * ·)
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [← mul_sub]
  exact congrArg (x^t * ·) (deletionStatistic_slack G hreg h)

theorem isolatedFree_exact (x : ℝ) {d : ℕ} (hreg : G.IsRegularOfDegree d) :
    (d:ℝ)*gibbsMean G x (isolatedFreeCount G) =
      x*gibbsMean G x (fun M => graphSlack G M isolateTest) := by
  rw [← gibbs_deletion_slack G x hreg isolateTest,gibbsMean,← mul_div_assoc]
  apply congrArg (· / matchValue G x)
  have hR : rightTest isolateTest = fun r => 0 := funext rightTest_isolate
  rw [hR]
  simp only [weightedStatistic,deletionStatistic,Finset.sum_const_zero,mul_zero,sub_zero]
  simp only [Finset.mul_sum,free_sum_left_isolate]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

/-- Linearity in the test, in the form used to extract the first slope. -/
theorem graphSlack_sub_scale (M : Finset (Sym2 V)) (h g : ℕ → ℝ) (a : ℝ) :
    graphSlack G M (fun i => h i-a*g i) = graphSlack G M h-a*graphSlack G M g := by
  have hw :
      wedgeCorrection G M (fun i => h i-a*g i) =
        wedgeCorrection G M h-a*wedgeCorrection G M g := by
    simp only [wedgeCorrection,Finset.mul_sum,← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ =>
      Finset.sum_congr rfl fun w _ => ?_
    split <;> ring
  have hd :
      degreeCorrection G M (fun i => h i-a*g i) =
        degreeCorrection G M h-a*degreeCorrection G M g := by
    unfold degreeCorrection
    rw [← mul_assoc a,mul_comm a (1/2:ℝ),mul_assoc (1/2:ℝ),← mul_sub]
    unfold freeEdgeSum
    simp only [Finset.mul_sum,← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
    ring
  simp only [graphSlack,hw,hd]
  ring

theorem antitone_sub_isolate {h : ℕ → ℝ} (hh : Antitone h) {a : ℝ}
    (ha : a ≤ h 0-h 1) : Antitone (fun i => h i-a*isolateTest i) := by
  apply antitone_nat_of_succ_le
  intro i
  cases i with
  | zero =>
    simp [isolateTest]
    linarith only [ha]
  | succ i =>
    simpa only [isolateTest,Nat.succ_ne_zero,ite_false,mul_zero,sub_zero] using hh (Nat.le_succ (i+1))

theorem gibbs_graphSlack_ge_isolate {x : ℝ} (hx : 0 ≤ x) {h : ℕ → ℝ} (hh : Antitone h)
    {a : ℝ} (ha : a ≤ h 0-h 1) :
    a*gibbsMean G x (fun M => graphSlack G M isolateTest) ≤
      gibbsMean G x (fun M => graphSlack G M h) := by
  rw [← gibbsMean_const_mul]
  refine gibbsMean_mono G hx (f := fun M => a*graphSlack G M isolateTest)
    (g := fun M => graphSlack G M h) fun M => ?_
  apply sub_nonneg.mp
  rw [← graphSlack_sub_scale G M.1 h isolateTest a]
  exact graphSlack_nonneg G (antitone_sub_isolate hh ha)

#print axioms isolatedFree_exact

end KiwiLean.R552
