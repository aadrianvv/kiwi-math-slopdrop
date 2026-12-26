import KiwiLean.S0009.Simple
import Mathlib.Probability.CentralLimitTheorem

/-! Standard normal convergence of one block of a simple walk. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.S0009
open Set Filter Real MeasureTheory ProbabilityTheory
open scoped Topology NNReal ENNReal

namespace Grid
variable {μ : Measure Path} [IsProbabilityMeasure μ]

def coin (i : ℕ) (w : Path) : ℝ := w i

@[fun_prop] lemma measurable_coin (i : ℕ) : Measurable (coin i) :=
  (measurable_of_countable (fun z : ℤ => (z:ℝ))).comp (measurable_pi_apply i)

omit [IsProbabilityMeasure μ] in
lemma independent (S : Simple μ) : iIndepFun coin μ :=
  S.independent.comp (fun _ z => (z : ℝ)) (fun _ => measurable_of_countable _)

lemma coin_law (S : Simple μ) (i : ℕ) : IdentDistrib (coin i) (coin 0) μ μ := by
  classical
  refine ⟨(measurable_coin i).aemeasurable, (measurable_coin 0).aemeasurable, ?_⟩
  ext s hs
  have E (j : ℕ) : μ.map (coin j) s =
      (if (1 : ℝ) ∈ s then (1:ℝ≥0∞)/2 else 0) +
      (if (-1 : ℝ) ∈ s then (1:ℝ≥0∞)/2 else 0) := by
    let A := {w : Path | w j = 1}
    have me : MeasurableSet A := measurableSet_eq_fun (measurable_pi_apply j) measurable_const
    have H : μ A = 1/2 := by
      apply ENNReal.toReal_eq_toReal_iff' (measure_ne_top μ A) (by finiteness) |>.mp
      simpa [Measure.real, A] using S.fair j
    have G : μ Aᶜ = 1/2 := by
      rw [prob_compl_eq_one_sub me, H, ENNReal.sub_half (by simp)]
    rw [Measure.map_apply (measurable_coin j) hs, ← measure_inter_add_sdiff _ me]
    congr 1
    · split_ifs with h
      · convert H using 2
        ext w
        simp only [mem_inter_iff, mem_preimage, A, mem_ofPred_eq, coin]
        by_cases e : w j = 1 <;> simp [e,h]
      · have : coin j ⁻¹' s ∩ A = ∅ := by
          ext w
          simp only [mem_inter_iff, mem_preimage, A, mem_ofPred_eq, coin]
          by_cases e : w j = 1 <;> simp [e,h]
        rw [this, measure_empty]
    · have eq : coin j ⁻¹' s \ A =ᵐ[μ] if (-1:ℝ) ∈ s then Aᶜ else ∅ := by
        filter_upwards [S.step j] with w hw
        apply propext
        rcases hw with h | h <;> split_ifs with e <;> simp [coin,A,h,e]
      rw [measure_congr eq]
      split <;> simp [G]
  rw [E, E]

def normSum (m : ℕ) (w : Path) := (√(m:ℝ))⁻¹ * ∑ k ∈ Finset.range m, coin k w

lemma normSum_clt (S : Simple μ) :
    TendstoInDistribution normSum atTop id (fun _ => μ) (gaussianReal 0 1) := by
  apply tendstoInDistribution_inv_sqrt_mul_sum (X := coin) (Y := id)
    (show HasLaw id (gaussianReal 0 1) (gaussianReal 0 1) from ⟨aemeasurable_id, Measure.map_id⟩)
    (S.mean_zero 0) _ (independent S) (coin_law S)
  have E : (coin 0 ^ 2) =ᵐ[μ] fun _ => (1:ℝ) := by
    filter_upwards [S.step 0] with w h
    rcases h with h | h <;> simp [coin,h]
  rw [integral_congr_ae E]
  simp

end Grid

end KiwiLean.S0009
