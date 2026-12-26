import KiwiLean.R033.ReverseSlabExp
import KiwiLean.R033.ReverseWindowPosterior

/-! Bound a weighted exponential moment by individual exponential moments, regardless of dependence. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R033
open Set ProbabilityTheory MeasureTheory Filter Real KiwiLean.P4b KiwiLean.P4b.FBM
open scoped ENNReal NNReal Topology MeasureTheory ProbabilityTheory symmDiff

theorem weighted_exp_price {Y : Type*} [MeasurableSpace Y] (W : Measure Y) (A : Set Y)
    {ι : Type} [Fintype ι] (g : ι → Y → ℝ) (w : ι → ℝ) (wp : ∀ i, 0 ≤ w i)
    (norm : ∑ i, w i = 1) (mg : ∀ i, Measurable (g i))
    (int : ∀ i, Integrable (fun z => exp (g i z)) W) {C : ℝ}
    (cap : ∀ i, (∫ z in A, exp (g i z) ∂W)/W.real A ≤ C) :
    let h := fun z => exp (∑ i, w i * g i z)
    Integrable h W ∧ (∫ z in A, h z ∂W)/W.real A ≤ C := by
  intro h
  let f := fun z => ∑ i, w i * exp (g i z)
  have bd (z : Y) : h z ≤ f z := by
    simpa only [smul_eq_mul] using
      convexOn_exp.map_sum_le (w:=w) (p:=fun i => g i z)
        (fun i _ => wp i) norm (fun _ _ => Set.mem_univ _)
  have fi : Integrable f W := integrable_finsetSum _ (fun i _ => (int i).const_mul _)
  have hi : Integrable h W := by
    refine fi.mono' (by unfold h; fun_prop) (Eventually.of_forall fun z => ?_)
    rw [Real.norm_of_nonneg (exp_pos _).le]
    exact bd z
  refine ⟨hi,le_trans (div_le_div_of_nonneg_right
    (setIntegral_mono hi.integrableOn fi.integrableOn bd) measureReal_nonneg) ?_⟩
  unfold f
  rw [integral_finsetSum _ (fun i _ => (int i).integrableOn.const_mul _), Finset.sum_div]
  simp_rw [integral_const_mul,mul_div_assoc]
  refine (Finset.sum_le_sum (fun i _ => mul_le_mul_of_nonneg_left (cap i) (wp i))).trans_eq ?_
  rw [← Finset.sum_mul,norm,one_mul]

#print axioms weighted_exp_price
end KiwiLean.R033
