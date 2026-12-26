import KiwiLean.R033.PathLaw
import KiwiLean.R033.TruncatedCorrelation
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R033
open Set ProbabilityTheory MeasureTheory Filter Real
def WindowPositiveInput : Prop :=
  ∀{a b:ℝ},0<a→a<b→∀(Q:PathLaw (windowKernel a b))(S:Set ℝ),(∀x∈S,a≤exp x ∧ exp x≤b)→
  ∀k:ℝ→ℝ,(∀x∈S,0≤k x)→0<Q.μ.real {w|∀t∈S,Q.X t w≤k t}
#print axioms WindowPositiveInput
end KiwiLean.R033
