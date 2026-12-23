import KiwiLean.R404.Dec23GPSPivotalThinning

/-! A bound *uniform* in the size and weights of the random cutoff set:
the conditional Laplace transform differs from Poisson's transform by at
most twice the single-site marking probability. In particular no moment
bound on the number of eligible sites is needed for annealing. -/
noncomputable section
open Real MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal Topology BigOperators
namespace KiwiLean.R404.GPSPoisson

theorem uniform_product_poisson {ι : Type*} (S : Finset ι) (w : ι → ℝ)
    {u : ℝ} (hu : 0 ≤ u) (hh : u ≤ 1/2) (hw : ∀ i ∈ S, w i ∈ Icc (0:ℝ) 1) :
    |(∏ i ∈ S, (1-u*w i)) - Real.exp (-(u * ∑ i ∈ S, w i))| ≤ 2*u := by
  let A := u * ∑ i ∈ S, w i
  let L := ∏ i ∈ S, (1-u*w i)
  have hc (i) (hi : i ∈ S) : 0 < 1-u*w i := by
    have := mul_le_of_le_one_right hu (hw i hi).2
    linarith
  have hL : 0 < L := Finset.prod_pos hc
  have logUpper : Real.log L ≤ -A := by
    unfold L A
    rw [Real.log_prod (fun i hi => (hc i hi).ne'), Finset.mul_sum, ← Finset.sum_neg_distrib]
    apply Finset.sum_le_sum
    intro i hi
    linarith only [Real.log_le_sub_one_of_pos (hc i hi)]
  have logLower := (abs_le.mp (log_product_bound S w hu hh hw)).1
  change -(2*u*A) ≤ A + Real.log L at logLower
  have upper : L ≤ Real.exp (-A) := (Real.log_le_iff_le_exp hL).mp logUpper
  have drop : 1-Real.exp (A+Real.log L) ≤ -(A+Real.log L) := by
    linarith only [Real.add_one_le_exp (A+Real.log L)]
  have multiply : (Real.exp (-A)) * (Real.exp (A+Real.log L)) = L := by
    rw [← Real.exp_add,neg_add_cancel_left,Real.exp_log hL]
  have bounded := Real.mul_exp_neg_le_exp_neg_one A
  have eBound : Real.exp (-1) ≤ 1 := Real.exp_le_one_iff.mpr (by norm_num)
  change |L-Real.exp (-A)| ≤ 2*u
  rw [abs_of_nonpos (sub_nonpos.mpr upper)]
  have pos := (Real.exp_pos (-A)).le
  have first := mul_le_mul_of_nonneg_left (drop.trans (neg_le.mpr logLower)) pos
  rw [mul_sub,mul_one,multiply] at first
  calc
    _ ≤ Real.exp (-A) * (2*u*A) := by linarith
    _ = (2*u)*(A*Real.exp (-A)) := by ring
    _ ≤ 2*u := mul_le_of_le_one_right (by positivity) (bounded.trans eBound)

theorem markedLaplace_uniform {ι : Type*} (S : Finset ι) (p : Icc (0:ℝ) 1) (f : ι → ℝ)
    (hh : (p:ℝ) ≤ 1/2) (hf : ∀ i ∈ S, 0 ≤ f i) :
    |markedLaplace S p f - Real.exp (-((p:ℝ) * ∑ i ∈ S, (1-Real.exp (-f i))))| ≤ 2*(p:ℝ) := by
  rw [markedLaplace_eq]
  refine uniform_product_poisson S _ p.property.1 hh ?_
  intro i hi
  exact ⟨sub_nonneg.mpr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (hf i hi))),by linarith only [Real.exp_pos (-f i)]⟩

#print axioms markedLaplace_uniform
end KiwiLean.R404.GPSPoisson
