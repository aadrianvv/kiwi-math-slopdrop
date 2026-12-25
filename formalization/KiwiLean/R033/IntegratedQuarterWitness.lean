import KiwiLean.P4b.FBMCanonical
import KiwiLean.P4b.QuarterBenchmark
/-! An actual normalized Brownian Lamperti process with its internally checked
one-quarter persistence rate. No named Brownian exponent is assumed. -/
noncomputable section
namespace KiwiLean.R033
open Set KiwiLean.P4b
theorem integrated_quarter_witness : ∃B:LampertiLaw.{0} (1/2),HasRate B.samples B.μ (1/4):=by
  obtain ⟨θ,hθ,_⟩:=canonical_stationary_rates.{0}
  obtain ⟨B,hB⟩:=hθ (1/2) (by constructor <;> norm_num)
  obtain ⟨F⟩:=exists_fbm (1/2) (by constructor <;> norm_num)
  rw [hθ.quarter F] at hB
  exact ⟨B,hB⟩
#print axioms integrated_quarter_witness
end KiwiLean.R033
