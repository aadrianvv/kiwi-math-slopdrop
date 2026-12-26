import KiwiLean.R404.Dec26SimultaneousCoupledRoomScale
import KiwiLean.R404.Dec26OrdinaryGraphEnclosure
import KiwiLean.R404.Dec26OriginalRingsMeasurable
import KiwiLean.R404.Dec26ConditionedScaleSampling
import KiwiLean.R404.Dec26PositiveRoadConditionalLaw

/-! No CCK claim for the raw digital rectangle is required: choose one
regular dilation for an entire countable catalogue on the original
critical field. The only other stochastic comparison when conditioning
is the ordinary, unpainted annular indicator at that same dilation,
not the probability of its intersection with any terminal. -/
noncomputable section
namespace KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment.Seam.IntegerBags
open Set Filter MeasureTheory RimRead KiwiLean.R404.GPSRoom Arms
open KiwiLean.R398 (flipColors)
open KiwiLean.R398.Arm (critical)
open scoped Topology Classical
variable {Ω E I:Type*} [MeasurableSpace Ω] [MetricSpace E] [MeasurableSpace E]
    [BorelSpace E] [SecondCountableTopology E] [CompleteSpace E] [Countable I]

theorem coupled_dilation_from_one_red (μ:Measure Ω)[IsProbabilityMeasure μ](F:ℕ→Ω→Config)
    (mp:∀n,MeasurePreserving (F n) μ (siteLaw critical))(ν:Measure E)[IsProbabilityMeasure ν]
    (loops:ℕ→Config→E)(ml:∀n,Measurable (loops n))(X:Ω→E)(mx:Measurable X)(J:E→E)(iso:Isometry J)
    (rev:∀n,∀ᵐ u ∂siteLaw critical,loops n (flipColors u)=J (loops n u))
    (base:TendstoInMeasure μ (fun n z=>loops n (F n z)) atTop X)
    (src:∀a b o:ℝ×ℝ,aboutKernel o a b→OrdinaryRedRoom ν loops a b)(Q:I→Query):
    ∃s∈Ioo (3/4:ℝ) 1,∀i,eventCauchy μ (fun n=>F n ⁻¹' (Q i).hit (subMesh s n)):=by
  apply common_coupled_sharp_dilation μ F mp
  intro i
  apply provider_of_enclosures (Q i)
  intro a b o good
  let B:=src a b o good
  exact ⟨B.sites,B.finite,B.encloses,B.boundary,
   OrdinaryRedGraphList.from_original_loops μ F mp ν loops ml X mx J iso rev base B.sites B.finite B.red (Q i).colour⟩

private theorem score_measured {L:Type*}[Fintype L](C:L→Query)(score:(L→Bool)→Prop)(n:ℕ):
    MeasurableSet (trueDecision C score n):=by
  let bits (u:Config)(i:L):Bool:=decide (u∈(C i).hit n)
  have mb:Measurable bits:=by
    apply Measurable.of_eval;intro i
    have eqn:(fun u=>bits u i)=(fun u=>if u∈(C i).hit n then true else false):=by
      funext u;by_cases z:u∈(C i).hit n <;> simp [bits,z]
    rw [eqn]
    exact Measurable.ite (measurable_colourCross ..) measurable_const measurable_const
  exact (Set.to_countable {b:L→Bool|score b}).measurableSet.preimage mb

theorem ranked_observations_from_two_coupled_reads (μ:Measure Ω)[IsProbabilityMeasure μ](F:ℕ→Ω→Config)
    (mp:∀n,MeasurePreserving (F n) μ (siteLaw critical))(ν:Measure E)[IsProbabilityMeasure ν]
    (loops:ℕ→Config→E)(ml:∀n,Measurable (loops n))(X:Ω→E)(mx:Measurable X)(J:E→E)(iso:Isometry J)
    (rev:∀n,∀ᵐ u ∂siteLaw critical,loops n (flipColors u)=J (loops n u))
    (base:TendstoInMeasure μ (fun n z=>loops n (F n z)) atTop X)
    (src:∀a b o:ℝ×ℝ,aboutKernel o a b→OrdinaryRedRoom ν loops a b)(Q:I→Query):
    ∃s∈Ioo (3/4:ℝ) 1,∀R:ℕ→ℝ,Tendsto R atTop atTop→∀A:ℕ→Finset Site,∀ρ η:ℝ,0<η→2*η<ρ→∀k:ℕ,
     (∀ᶠ n in atTop,(A n).card≤k ∧ ∀i∈A n,∀j∈A n,i≠j→2*⌊3*ρ*R n⌋₊+1≤latticeDist i j)→
     let G:=fun n=>genuineDiskRings (ρ*R n) ⌊η*R n⌋₊ (A n)
     eventCauchy μ (fun n=>F n ⁻¹' G (subMesh s n))→
     ∀l:ℕ,∀sel:Fin l→I,∀score:(Fin l→Bool)→Prop,∃d v:ℝ,0<d ∧ 0≤v ∧ v≤1 ∧
       Tendsto (fun n=>(siteLaw critical).real (G n)) atTop (𝓝 d) ∧ Tendsto (fun n=>
        (siteLaw critical).real (G n∩trueDecision (Q ∘ sel) score n)/(siteLaw critical).real (G n)) atTop (𝓝 v):=by
  obtain ⟨s,range,read⟩:=coupled_dilation_from_one_red μ F mp ν loops ml X mx J iso rev base src Q
  refine ⟨s,range,?_⟩
  intro R inf A ρ η ip thin k sep
  dsimp only
  intro ring l sel score
  let G:=fun n=>genuineDiskRings (ρ*R n) ⌊η*R n⌋₊ (A n)
  obtain ⟨c,cp,floor⟩:=separated_actual_rings_floor ip thin k
  have positive:∀ᶠ n in atTop,c≤(siteLaw critical).real (G n):=by
    filter_upwards [inf.eventually floor,sep] with n ok sv
    exact ok _ sv.1 sv.2
  have panel : eventCauchy μ (fun n=>F n ⁻¹' trueDecision (Q ∘ sel) score (subMesh s n)) :=
    eventCauchy_formula μ _ (fun j=>read (sel j)) score
  have sp:0<s:=by linarith only [range.1]
  obtain ⟨d,lower,den,v,nn,up,law⟩:=conditioned_prices_from_one_scale μ (siteLaw critical) F mp sp range.2.le
    G (trueDecision (Q ∘ sel) score) (fun _=>measurable_actual_rings ..) (score_measured _ _) ring panel cp positive
  exact ⟨d,v,cp.trans_le lower,nn,up,den,law⟩

#print axioms ranked_observations_from_two_coupled_reads
end KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment.Seam.IntegerBags
end
