import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Probability.HasLaw
/-! An original common-coupling scalar L² convergence theorem preserves the natural means.
The measures need not be defined on a common sample until the coupling is supplied. -/
noncomputable section
namespace KiwiLean.R404.GPSBump
open Set Filter MeasureTheory ProbabilityTheory Topology
open scoped ENNReal
def CoupledL2 {I:Type*} (l:Filter I)(laws:I→Measure ℝ):Prop:=
 ∃Ω:Type, ∃m:MeasurableSpace Ω, ∃P: @ProbabilityMeasure Ω m,
 ∃Y:Ω→ℝ, ∃X:I→Ω→ℝ, (∀i,HasLaw (X i) (laws i) (P:Measure Ω)) ∧
 (∀ᶠ i in l,MemLp (X i) 2 (P:Measure Ω)) ∧
 Tendsto (fun i=>eLpNorm (X i-Y) 2 (P:Measure Ω)) l (𝓝 0)
theorem CoupledL2.means {I:Type*} {l:Filter I}{laws:I→Measure ℝ}(h:CoupledL2 l laws):
    ∃a:ℝ,Tendsto (fun i=>∫x,x ∂laws i) l (𝓝 a):=by
 obtain ⟨Ω,m,P,Y,X,hX,hi,lim⟩:=h
 refine ⟨∫w,Y w ∂(P:Measure Ω),?_⟩
 have cmp:∀i,eLpNorm (X i-Y) 1 (P:Measure Ω)≤eLpNorm (X i-Y) 2 (P:Measure Ω):=
   fun _=>eLpNorm_le_eLpNorm_of_exponent_le (by norm_num)
 have L:Tendsto (fun i=>eLpNorm (X i-Y) 1 (P:Measure Ω)) l (𝓝 0):=
   tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds lim (fun _=>bot_le) cmp
 exact (tendsto_integral_of_L1' Y (hi.mono (fun _ v=>v.integrable (by norm_num))) L).congr
   (fun i=>(hX i).integral_eq)
#print axioms CoupledL2.means
end KiwiLean.R404.GPSBump
