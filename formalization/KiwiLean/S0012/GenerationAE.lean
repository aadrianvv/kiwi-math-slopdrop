import KiwiLean.S0012.GenerationTests
import Mathlib.MeasureTheory.Integral.Lebesgue.Markov

/-! Any full-probability property of an iid descendant tree holds at all
actual legal descendants simultaneously. No conditioning on survival of
a particular descendant subtree is smuggled into this argument. -/
namespace KiwiLean.S0012
open Set Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology MeasureTheory Classical BigOperators
noncomputable section

variable (ν : Measure ℕ) [IsProbabilityMeasure ν]

theorem ae_every_legal_descendant (A : Set Tree) (hA : MeasurableSet A)
    (h : ∀ᵐ T ∂gw ν,T∈A) :
    ∀ᵐ T ∂gw ν,∀ n : ℕ,∀ v∈level T n,below T v∈A := by
  let f : Tree→ℝ≥0∞ := Aᶜ.indicator (fun _=>1)
  have hf : Measurable f := measurable_const.indicator hA.compl
  have hfzero : f =ᵐ[gw ν] (fun _=>0) := by
    filter_upwards [h] with T ht
    simp [f,ht]
  have hi : ∫⁻ T,f T ∂gw ν=0 := by rw [lintegral_congr_ae hfzero,lintegral_zero]
  have hz (n : ℕ) : ∀ᵐ T ∂gw ν,generationTest T n f=0 := by
    apply (lintegral_eq_zero_iff (measurable_generationTest n hf)).mp
    rw [generationTest_expected ν n hf,hi,mul_zero]
  filter_upwards [ae_all_iff.2 hz] with T ht
  intro n v hv
  by_contra hn
  have H : f (below T v)≤generationTest T n f :=
    Finset.single_le_sum (f:=fun i=>f (below T i)) (fun _ _=>zero_le _) hv
  rw [ht n] at H
  have E : f (below T v)=1 := by simp [f,hn]
  rw [E] at H
  exact one_ne_zero (le_antisymm H (zero_le _))

#print axioms ae_every_legal_descendant
end
end KiwiLean.S0012
