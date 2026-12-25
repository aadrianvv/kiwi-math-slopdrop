import KiwiLean.R033.SechBrownianRate
import KiwiLean.R033.IntegratedQuarterWitness
/-! Reuses the existing fully proved Kiwi integrated-Brownian persistence
benchmark. This certifies the nonzero bracket 1/8 ≤ b ≤ 1/4 for the real
stationary Kac persistence exponent, not the known exact value 3/16. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R033
open Filter MeasureTheory ProbabilityTheory Set Real KiwiLean.P4b
open scoped Topology
theorem sech_rate_bracket (L:PathLaw stationary):∃b:ℝ,b∈Icc (1/8:ℝ) (1/4) ∧ HasRate L.samples L.μ b :=by
  obtain ⟨b,_,h⟩:=sech_rate_exists L
  have rate : HasRate L.samples L.μ b := ⟨(eventually_ge_atTop (0:ℝ)).mono (fun _ ht=>sech_survival_pos L ht),h⟩
  obtain ⟨B,hB⟩:=integrated_quarter_witness
  have K:=sech_versus_brownian_rate L B rate hB
  refine ⟨b,⟨?_,K.2⟩,rate⟩
  linarith only [K.1]
#print axioms sech_rate_bracket
end KiwiLean.R033

