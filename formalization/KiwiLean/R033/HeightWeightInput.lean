import KiwiLean.P4b.FBMQuarterLaw
/-! Contract for a genuine Brownian block height. Kept in a light module
so the Gaussian-survival comparison need not load the unrelated scaling
proof in the same compiler unit. Its unconditional inhabitant is separate. -/
noncomputable section
namespace KiwiLean.R033
open Set ProbabilityTheory MeasureTheory Filter Real KiwiLean.P4b KiwiLean.P4b.FBM
def canonicalHeight (F:FBM (1/2))(q:ℝ)(w:F.Ω):ℝ:=‖F.block q w‖/sqrt q
def HeightWeightInput (F:FBM (1/2)):Prop:=∀{A K:ℝ},0<A→0≤K→
  ∃D d C:ℝ,0≤D ∧ 0<d ∧ 0<C ∧ ∃w:ℝ→F.Ω→ℝ,∀{q:ℝ},0<q→
    Measurable (w q) ∧ (∀z,0≤w q z) ∧ Integrable (fun z=>w q z^2) F.μ ∧
    (∫z,w q z^2 ∂F.μ)≤C ∧ F.μ.real {z|sqrt 2*canonicalHeight F q z≤D}=d ∧
    (∀z,A*(1+(sqrt 2*canonicalHeight F q z+D))^K≤w q z*d)
#print axioms HeightWeightInput
end KiwiLean.R033
