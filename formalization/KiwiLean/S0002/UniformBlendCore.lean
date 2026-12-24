import KiwiLean.S0002.ActualNonellipsoid
import Mathlib.Topology.Compactness.Compact

/-! Uniform closeness to the Euclidean metric on the complete interpolation
family, in a form that tends to one as ε→0. -/
namespace KiwiLean.S0002.PhysicalFourier
open Real Set Metric NormedSpace NegativeTrial Filter
open scoped ContDiff Topology
open _root_.KiwiLean.S0002.Pullback
noncomputable section

theorem interpolant_smooth (s : ℝ) (k : WithTop ℕ∞) : ContDiff ℝ k (interpolant s) :=
  (contDiff_const.mul (q_smooth k)).add (contDiff_const.mul (fEuclidean_smooth k))

theorem interpolant_radial_analytic (s ε : ℝ) : ContDiff ℝ ⊤ (radial (interpolant s) ε) :=
  (contDiff_const.mul (interpolant_smooth s ⊤)).exp.smul contDiff_id

theorem blend_uniform_comparison : ∃ M : ℝ,0≤M ∧ ∀ s∈Icc (0:ℝ) 1,∀ ε : ℝ,∀x : E,
    Real.exp (-(M*|ε|))*‖x‖ ≤ Pullback.gauge (interpolant s) ε x ∧
    Pullback.gauge (interpolant s) ε x ≤ Real.exp (M*|ε|)*‖x‖ := by
  obtain ⟨A,hA⟩ := (isCompact_closedBall (0:E) 1).exists_bound_of_continuousOn (q_smooth 1).continuous.continuousOn
  obtain ⟨B,hB⟩ := (isCompact_closedBall (0:E) 1).exists_bound_of_continuousOn (fEuclidean_smooth 1).continuous.continuousOn
  let M := |A|+|B|
  refine ⟨M,by positivity,?_⟩
  intro s hs ε x
  by_cases z : x=0
  · simp [z,Pullback.gauge]
  have nx : normalize x∈closedBall (0:E) 1 := by simp [mem_closedBall,dist_zero_right,norm_normalize z]
  have qa : |q (normalize x)|≤|A| := (hA _ nx).trans (le_abs_self _)
  have fb : |fEuclidean (normalize x)|≤|B| := (hB _ nx).trans (le_abs_self _)
  have L : |interpolant s (normalize x)|≤M := by
    change |(1-s)*q (normalize x)+s*fEuclidean (normalize x)|≤_
    calc
      _ ≤ |(1-s)*q (normalize x)|+|s*fEuclidean (normalize x)| := abs_add_le _ _
      _ = (1-s)*|q (normalize x)|+s*|fEuclidean (normalize x)| := by rw [abs_mul,abs_mul,abs_of_nonneg (sub_nonneg.mpr hs.2),abs_of_nonneg hs.1]
      _ ≤ (1-s)*|A|+s*|B| := add_le_add (mul_le_mul_of_nonneg_left qa (sub_nonneg.mpr hs.2)) (mul_le_mul_of_nonneg_left fb hs.1)
      _ ≤ M := add_le_add (by
        calc (1-s)*|A|≤1*|A| := mul_le_mul_of_nonneg_right (by linarith [hs.1]) (abs_nonneg A)
             _=|A| := one_mul _) (by
        calc s*|B|≤1*|B| := mul_le_mul_of_nonneg_right hs.2 (abs_nonneg B)
             _=|B| := one_mul _)
  have H : |(-ε) * interpolant s (normalize x)|≤M*|ε| := by
    rw [abs_mul,abs_neg,mul_comm M];exact mul_le_mul_of_nonneg_left L (abs_nonneg ε)
  obtain ⟨l,u⟩ := abs_le.mp H
  unfold Pullback.gauge
  constructor
  · rw [mul_comm (Real.exp _)]
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr l) (norm_nonneg _)
  · rw [mul_comm (Real.exp (M*|ε|))]
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr u) (norm_nonneg _)



#print axioms blend_uniform_comparison
#print axioms interpolant_radial_analytic
end
end KiwiLean.S0002.PhysicalFourier
