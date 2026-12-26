import KiwiLean.R404.Dec26OrdinaryScalarRingCover
import KiwiLean.R404.Dec26RankedRoadActualFloor

/-! Binding the single unconditional coverage deficit to the true
ranked alternating-ring experiment. The normalization is paid
geometrically for arbitrary (deterministic) moving marks. The
ordinary red source and a one-sided cover are not asserted here. -/
noncomputable section
namespace KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment.Seam.IntegerBags
open Set Filter MeasureTheory RimRead TopologicalSpace CCKInterface Arms
open KiwiLean.R398.Arm (critical)
open scoped Classical Topology
variable {X Z E:Type*} [MetricSpace Z] [SecondCountableTopology Z] [MetricSpace E] [MeasurableSpace E]
    [BorelSpace E] [SecondCountableTopology E] [CompleteSpace E]

theorem ranked_conditional_laws_of_ordinary_coverage {I:Type*}[Fintype I](Q:I→Query)
    {ρ η:ℝ}(ip:0<η)(thin:2*η<ρ)(A:ℕ→Finset Site)(k:ℕ)
    (regular:∀ᶠ n:ℕ in atTop,(A n).card≤k ∧ ∀i∈A n,∀j∈A n,i≠j→2*⌊3*ρ*mesh n⌋₊+1≤latticeDist i j)
    (covered:ContainedRoadCover (fun n=>genuineDiskRings (ρ*mesh n) ⌊η*mesh n⌋₊ (A n)))
    (ν:Measure E)[IsProbabilityMeasure ν](compactify:(ℝ×ℝ)→X)(loops:ℕ→Config→E)(flip:E→E)
    (native:ClippedPresentation (Z:=Z) mesh compactify loops flip)
    (source:∀a b o:ℝ×ℝ,aboutKernel o a b→OrdinaryRedRoom ν loops a b):
    let R n:=genuineDiskRings (ρ*mesh n) ⌊η*mesh n⌋₊ (A n)
    ∃p:ℝ,0<p ∧ Tendsto (fun n=>(siteLaw critical).real (R n)) atTop (𝓝 p) ∧
     ∀score:(I→Bool)→Prop,∃v:ℝ,Tendsto (fun n=>
      (siteLaw critical).real (R n∩trueDecision Q score n)/(siteLaw critical).real (R n)) atTop (𝓝 v):=by
  obtain ⟨c,cp,rate⟩:=separated_actual_rings_floor ip thin k
  have paid:∀ᶠ n:ℕ in atTop,c≤(siteLaw critical).real (genuineDiskRings (ρ*mesh n) ⌊η*mesh n⌋₊ (A n)):=by
    filter_upwards [mesh_inf.eventually rate,regular] with n ok marks
    exact ok (A n) marks.1 marks.2
  obtain ⟨p,hp,measure,reads⟩:=conditional_laws_from_ordinary_scalar_cover Q _ covered cp paid ν compactify loops flip native source
  exact ⟨p,cp.trans_le hp,measure,reads⟩

#print axioms ranked_conditional_laws_of_ordinary_coverage
end KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment.Seam.IntegerBags
end
