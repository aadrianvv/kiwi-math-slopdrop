import KiwiLean.R033.AtomPrefactor
import KiwiLean.R033.StationaryPrice

/-! Convergent prefactors against any positive reference with consecutive ratio tending to one survive arbitrary losses of degree. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R033
open Set ProbabilityTheory MeasureTheory Filter Real KiwiLean.P4b KiwiLean.P4b.FBM
open scoped ENNReal NNReal Topology MeasureTheory ProbabilityTheory symmDiff



theorem iid_avoid_equivalent {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {X : ℕ → Ω → ℝ} (ind : iIndepFun X μ) (mx : ∀ i, Measurable (X i))
    (iid : ∀ i, IdentDistrib (X i) (X 0) μ μ) (v : Var[X 0;μ] ≠ 0)
    {p : ℕ → ℝ} (pos : ∀ k, 0 < p k)
    (smooth : Tendsto (fun k => p k / p (k+1)) atTop (𝓝 1)) {a : ℝ} (ap : 0 < a)
    (lead : Tendsto (fun k => μ.real (leadingAvoid X k) / p k) atTop (𝓝 a)) :
    ∃ c : ℝ, 0 < c ∧ Tendsto (fun k => μ.real (avoidAt X (2*k+1)) / p k) atTop (𝓝 c) := by
  let r := atom μ X ^ 2
  have bound : r < 1 := by
    have low : 0 ≤ atom μ X := measureReal_nonneg
    have hi := atom_lt_one (mx 0) v
    unfold r
    nlinarith
  refine ⟨a/(1-r),div_pos ap (sub_pos.mpr bound),?_⟩
  apply affine_stability _ (fun k => μ.real (leadingAvoid X (k+1)) / p (k+1))
    (fun k => r * (p k / p (k+1))) a r
  · intro k
    rw [iid_degree_recursion ind mx iid]
    unfold r
    field_simp [(pos k).ne',(pos (k+1)).ne']
  · exact (tendsto_add_atTop_iff_nat 1).mpr lead
  · simpa only [mul_one] using smooth.const_mul r
  · rwa [abs_of_nonneg (show 0 ≤ r from sq_nonneg _)]

#print axioms iid_avoid_equivalent
end KiwiLean.R033
