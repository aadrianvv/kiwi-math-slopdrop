import KiwiLean.R033.HeightWeightInput
/-! All finite moment orders of the per-selected-block conditional density
are required for a logarithmic moment only just above exponent three. -/
noncomputable section
namespace KiwiLean.R033
open Set ProbabilityTheory MeasureTheory Filter Real KiwiLean.P4b KiwiLean.P4b.FBM
def SparseWeightInput (F:FBM (1/2)):Prop:=∀{A K:ℝ},0<A→0≤K→
  ∃D d:ℝ,0≤D ∧ 0<d ∧ ∃W:ℝ→F.Ω→ℝ,
    (∀q:ℝ,0<q→Measurable (W q) ∧ (∀z,0≤W q z) ∧
      F.μ.real {z|sqrt 2*canonicalHeight F q z≤D}=d ∧
      ∀z,A*(1+(sqrt 2*canonicalHeight F q z+D))^K≤W q z*d) ∧
    ∀j:ℕ,∃C:ℝ,0<C ∧ ∀q:ℝ,0<q→Integrable (fun z=>W q z^j) F.μ ∧ (∫z,W q z^j ∂F.μ)≤C
#print axioms SparseWeightInput
end KiwiLean.R033