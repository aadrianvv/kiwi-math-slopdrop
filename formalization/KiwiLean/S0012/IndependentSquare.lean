import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Probability.Moments.Variance
import Mathlib.Probability.HasLaw
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! Independent finite-coordinate estimates for the actual product law.
The same variance identity controls centered GW innovations and missed
successful-child counts at a visited fresh marker. -/
namespace KiwiLean.S0012
open Set Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Classical BigOperators
noncomputable section

variable {ι Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]

def sampleSum (A : Finset ι) (g : Ω → ℝ) (x : ι → Ω) : ℝ := ∑ i ∈ A, g (x i)

private theorem eval_law (i : ι) : HasLaw (fun x : ι → Ω => x i) μ (Measure.infinitePi (fun _ : ι => μ)) :=
  ⟨(measurable_pi_apply i).aemeasurable,(measurePreserving_eval_infinitePi (fun _ : ι => μ) i).map_eq⟩

theorem sampleSum_mean (A : Finset ι) {g : Ω → ℝ} (hg : Integrable g μ) :
    ∫ x, sampleSum A g x ∂Measure.infinitePi (fun _ : ι => μ) = A.card * ∫ z, g z ∂μ := by
  unfold sampleSum
  rw [integral_finsetSum]
  · have he (i : ι) : ∫ x : ι→Ω, g (x i) ∂Measure.infinitePi (fun _ : ι=>μ) = ∫ z,g z ∂μ :=
      (eval_law μ i).integral_comp hg.aestronglyMeasurable
    simp only [he,Finset.sum_const,nsmul_eq_mul]
  · intro i _; exact (measurePreserving_eval_infinitePi (fun _ : ι=>μ) i).integrable_comp_of_integrable hg

theorem sampleSum_variance (A : Finset ι) {g : Ω → ℝ} (hm : Measurable g) (hg : MemLp g 2 μ) :
    variance (sampleSum A g) (Measure.infinitePi (fun _ : ι => μ)) = A.card * variance g μ := by
  let X (i : ι) := fun x : ι → Ω => g (x i)
  have he : sampleSum A g = ∑ i ∈ A, X i := by funext x; simp [sampleSum,X]
  rw [he,IndepFun.variance_sum]
  · have h (i : ι) := (measurePreserving_eval_infinitePi (fun _ : ι => μ) i).variance_fun_comp hm.aemeasurable
    simp only [X,h,Finset.sum_const,nsmul_eq_mul]
  · exact fun i _ => hg.comp_measurePreserving (measurePreserving_eval_infinitePi _ i)
  · intro i _ j _ hij; exact (iIndepFun_infinitePi (P := fun _ : ι => μ) (X := fun _ => g) (fun _ => hm)).indepFun hij

theorem sampleSum_square_centered (A : Finset ι) {g : Ω → ℝ} (hm : Measurable g) (hg : MemLp g 2 μ)
    (hz : ∫ z, g z ∂μ = 0) :
    ∫ x, (sampleSum A g x)^2 ∂Measure.infinitePi (fun _ : ι => μ) = A.card * ∫ z, (g z)^2 ∂μ := by
  have hI : Integrable g μ := hg.integrable (by norm_num)
  have hS : Measurable (sampleSum A g) := Finset.measurable_sum _ fun i _ => hm.comp (measurable_pi_apply i)
  simpa only [variance_eq_integral hS.aemeasurable,sampleSum_mean μ A hI,variance_eq_integral hm.aemeasurable,hz,mul_zero,sub_zero] using sampleSum_variance μ A hm hg

/-- Chebyshev bound with only reciprocal expected-count loss. The star
success sizes grow fast enough that no exponential Chernoff estimate is needed. -/
theorem sampleSum_lower_tail (A : Finset ι) {g : Ω → ℝ} (hm : Measurable g) (hg : MemLp g 2 μ)
    {q : ℝ} (hq : ∫ z, g z ∂μ=q) (hv : variance g μ ≤ q) (hpos : 0 < A.card*q) :
    Measure.infinitePi (fun _ : ι => μ) {x | sampleSum A g x < A.card*q/2} ≤
      ENNReal.ofReal (4/(A.card*q)) := by
  let P := Measure.infinitePi (fun _ : ι => μ)
  have hs : MemLp (sampleSum A g) 2 P := memLp_finsetSum _ (fun i _ => hg.comp_measurePreserving (measurePreserving_eval_infinitePi _ i))
  have hmean : ∫ x, sampleSum A g x ∂P = A.card*q := (sampleSum_mean μ A (hg.integrable (by norm_num))).trans (by rw [hq])
  have hV : variance (sampleSum A g) P ≤ A.card*q := (sampleSum_variance μ A hm hg).trans_le (mul_le_mul_of_nonneg_left hv (Nat.cast_nonneg _))
  have h := meas_ge_le_variance_div_sq hs (half_pos hpos)
  apply (measure_mono (t := {x | A.card*q/2 ≤ |sampleSum A g x - ∫ y, sampleSum A g y ∂P|}) ?_).trans (h.trans ?_)
  · intro x hx; change A.card*q/2 ≤ |sampleSum A g x - _|
    change sampleSum A g x < A.card*q/2 at hx
    rw [hmean,abs_of_nonpos (by linarith)]; linarith
  · apply ENNReal.ofReal_le_ofReal
    calc
      _ ≤ (A.card*q) / (A.card*q/2)^2 := div_le_div_of_nonneg_right hV (sq_nonneg _)
      _ = _ := by field_simp [hpos.ne']; ring

#print axioms sampleSum_square_centered
#print axioms sampleSum_lower_tail
end
end KiwiLean.S0012
