import KiwiLean.S0012.IndependentSquare
import KiwiLean.S0012.GenerationFresh
import KiwiLean.S0012.GenerationMean

/-! Actual centered reproduction sums have second moment equal to the true
expected generation size times the one-observation second moment. Only the
truncated observable needs an L² assumption, not the offspring itself. -/
namespace KiwiLean.S0012
open Set Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Classical BigOperators
noncomputable section

variable (ν : Measure ℕ) [IsProbabilityMeasure ν]

theorem level_card_law (n : ℕ) :
    ∑' A : Finset Address, gw ν {T | level T n=A} * (A.card:ℝ≥0∞)=(offspringMean ν)^n := by
  have h := generation_fresh ν n (fun A _ => (A.card:ℝ≥0∞)) (fun _ => measurable_const)
  simp only [lintegral_const,measure_univ,mul_one] at h
  exact h.symm.trans (generation_expected ν n)

theorem level_centered_sq (n : ℕ) {g : ℕ → ℝ} (hg : MemLp g 2 ν) (hz : ∫ k, g k ∂ν=0) :
    ∫⁻ T, ENNReal.ofReal ((∑ v∈level T n,g (T v))^2) ∂gw ν =
      (offspringMean ν)^n * ENNReal.ofReal (∫ k, (g k)^2 ∂ν) := by
  let valid := fun A : Finset Address => ∀ v∈A,v.length=n
  let H (A : Finset Address) (T : Tree) :=
    if valid A then ENNReal.ofReal ((sampleSum A g T)^2) else 0
  have hm (A : Finset Address) : Measurable[coords (exactLevel n)] (H A) := by
    by_cases h : valid A
    · simp only [H,h,ite_true]
      apply Measurable.ennreal_ofReal; apply Measurable.pow_const
      exact Finset.measurable_sum _ fun v hv => (measurable_of_countable g).comp (measurable_coordOn (h v hv))
    · simp [H,h,measurable_const]
  have he (T : Tree) : ENNReal.ofReal ((∑ v∈level T n,g (T v))^2)=H (level T n) T := by
    have hl : valid (level T n) := fun v hv => ((mem_level T n v).mp hv).1
    simp [H,hl,sampleSum]
  simp_rw [he]
  rw [generation_fresh ν n H hm,← level_card_law ν n,← ENNReal.tsum_mul_right]
  apply tsum_congr; intro A
  by_cases hv : valid A
  · simp only [H,hv,ite_true,mul_assoc]
    have hS : MemLp (sampleSum A g) 2 (gw ν) := memLp_finsetSum _ (fun v _ => hg.comp_measurePreserving (measurePreserving_eval_infinitePi _ v))
    rw [←ofReal_integral_eq_lintegral_ofReal hS.integrable_sq (ae_of_all _ (fun _ => sq_nonneg _)),
       show (∫ T, (sampleSum A g T)^2 ∂gw ν) = _ from sampleSum_square_centered ν A (measurable_of_countable g) hg hz,
       ENNReal.ofReal_mul (Nat.cast_nonneg _),ENNReal.ofReal_natCast]
  · have hh : {T : Tree | level T n=A}=∅ := by
      apply Set.eq_empty_iff_forall_notMem.mpr; intro T ht
      exact hv (fun v hv => ((mem_level T n v).mp (ht.symm ▸ hv)).1)
    simp [hh]

#print axioms level_centered_sq
end
end KiwiLean.S0012
