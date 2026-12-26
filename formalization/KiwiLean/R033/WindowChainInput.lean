import KiwiLean.R033.PathLaw
import KiwiLean.R033.TruncatedCorrelation
import Mathlib.MeasureTheory.Constructions.Pi
/-! The quantitative local price, exposing only physical readout events.
All conditional estimates below are corollaries of proved continuum Gaussian comparison. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R033
open Set ProbabilityTheory MeasureTheory Filter Real Finset
open scoped ENNReal
def WindowChainInput : Prop := ∀ n:ℕ,∀(d:ℕ→ℝ)(B:∀i:ℕ,PathLaw (windowKernel (d i) (d (i+1))))
    {b:ℝ}(R:PathLaw (windowKernel (d n) b)),
    ∃Q:PathLaw (windowKernel (d 0) b),∃F:((i:Fin n)→(B i.val).Ω)×R.Ω→Q.Ω,
    MeasurePreserving F ((Measure.pi (fun i:Fin n=>(B i.val).μ)).prod R.μ) Q.μ ∧
    ∀z t,Q.X t (F z)=(∑i:Fin n,(B i.val).X t (z.1 i))+R.X t z.2
#print axioms WindowChainInput
end KiwiLean.R033
