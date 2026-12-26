import KiwiLean.R404.Dec26SharpRedCommonCoupling
import KiwiLean.R404.Dec26OriginalRingsMeasurable
import KiwiLean.R404.Dec26PositiveRoadConditionalLaw

/-! No independence of the signed panel and its conditioning rings.
A common ordinary coupling, one red graph law in each *raw* rectangular
room, and convergence in measure algebra of the unobserved, unpainted
annulus alone suffice. All the actual conditional probabilities then
converge, including arbitrary finite scores and overlapping rooms. -/
noncomputable section
namespace KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment.Seam.IntegerBags
open Set MeasureTheory Filter RimRead KiwiLean.R404.GPSRoom Arms
open KiwiLean.R398 (flipColors)
open KiwiLean.R398.Arm (critical)
open scoped Topology Classical
variable {Ω E:Type*} [MeasurableSpace Ω] [MetricSpace E] [MeasurableSpace E]
    [BorelSpace E] [SecondCountableTopology E] [CompleteSpace E]

private theorem meet_read {Ξ:Type*}[MeasurableSpace Ξ](μ:Measure Ξ)[IsFiniteMeasure μ]
    {A B:ℕ→Set Ξ}(a:eventCauchy μ A)(b:eventCauchy μ B):
    eventCauchy μ (fun n=>A n∩B n):=by
  intro ε pos
  filter_upwards [a _ (half_pos pos),b _ (half_pos pos)] with p first last
  have sub:errors (A p.1∩B p.1) (A p.2∩B p.2)⊆errors (A p.1) (A p.2)∪errors (B p.1) (B p.2):=by
    intro x h
    simp only [errors,Set.mem_union,Set.mem_sdiff,mem_inter_iff] at h ⊢
    tauto
  exact (measureReal_mono sub).trans ((measureReal_union_le ..).trans ((add_le_add first last).trans_eq (add_halves ε)))

private theorem program_meas {I:Type*}[Fintype I](Q:I→Query)(score:(I→Bool)→Prop)(n:ℕ):
    MeasurableSet (trueDecision Q score n):=by
  let bits (u:Config)(i:I):Bool:=decide (u∈(Q i).hit n)
  have mb:Measurable bits:=by
    apply Measurable.of_eval
    intro i
    have eqn:(fun u=>bits u i)=(fun u=>if u∈(Q i).hit n then true else false):=by
      funext u;by_cases z:u∈(Q i).hit n <;> simp [bits,z]
    rw [eqn]
    exact Measurable.ite (measurable_colourCross ..) measurable_const measurable_const
  exact (Set.to_countable {b:I→Bool|score b}).measurableSet.preimage mb

theorem conditional_actual_rings_from_common_red {I:Type*}[Fintype I]
    (μ:Measure Ω)[IsProbabilityMeasure μ](F:ℕ→Ω→Config)(mp:∀n,MeasurePreserving (F n) μ (siteLaw critical))
    (ν:Measure E)[IsProbabilityMeasure ν](loops:ℕ→Config→E)(ml:∀n,Measurable (loops n))
    (X:Ω→E)(mx:Measurable X)(J:E→E)(iso:Isometry J)
    (rev:∀n,∀ᵐ u ∂siteLaw critical,loops n (flipColors u)=J (loops n u))
    (base:TendstoInMeasure μ (fun n z=>loops n (F n z)) atTop X)(Q:I→Query)
    (red:∀i,OrdinaryRedGraphList ν loops (fun n=>(room (Q i).domain n).sites) (fun n=>(room (Q i).domain n).finite_sites))
    (R:ℕ→ℝ)(inf:Tendsto R atTop atTop)(A:ℕ→Finset Site){ρ η:ℝ}(ip:0<η)(thin:2*η<ρ)(k:ℕ)
    (sep:∀ᶠ n in atTop,(A n).card≤k ∧ ∀i∈A n,∀j∈A n,i≠j→2*⌊3*ρ*R n⌋₊+1≤latticeDist i j)
    (arm:eventCauchy μ (fun n=>F n ⁻¹' genuineDiskRings (ρ*R n) ⌊η*R n⌋₊ (A n))):
    let G:=fun n=>genuineDiskRings (ρ*R n) ⌊η*R n⌋₊ (A n)
    ∃d:ℝ,0<d ∧ Tendsto (fun n=>(siteLaw critical).real (G n)) atTop (𝓝 d) ∧
      ∀score:(I→Bool)→Prop,∃v:ℝ,0≤v ∧ v≤1 ∧ Tendsto (fun n=>
      (siteLaw critical).real (G n∩trueDecision Q score n)/(siteLaw critical).real (G n)) atTop (𝓝 v):=by
  let G:=fun n=>genuineDiskRings (ρ*R n) ⌊η*R n⌋₊ (A n)
  have mg(n:ℕ):MeasurableSet (G n):=measurable_actual_rings ..
  obtain ⟨d,hd⟩:=eventCauchy_has_mass μ arm
  have den:Tendsto (fun n=>(siteLaw critical).real (G n)) atTop (𝓝 d):=
    hd.congr (fun n=>(mp n).measureReal_preimage (mg n).nullMeasurableSet)
  obtain ⟨c,cp,floor⟩:=separated_actual_rings_floor ip thin k
  have lower:c≤d:=by
    apply le_of_tendsto_of_tendsto tendsto_const_nhds den
    filter_upwards [inf.eventually floor,sep] with n ok sv
    exact ok _ sv.1 sv.2
  have dp:=cp.trans_le lower
  refine ⟨d,dp,den,?_⟩
  intro score
  have panel : eventCauchy μ (fun n=>F n ⁻¹' trueDecision Q score n) :=
    eventCauchy_formula μ _ (fun i=>coupled_sharp_from_single_red μ F mp ν loops ml X mx J iso rev base (Q i) (red i)) score
  obtain ⟨u,hu⟩:=eventCauchy_has_mass μ (meet_read μ arm panel)
  have joint:Tendsto (fun n=>(siteLaw critical).real (G n∩trueDecision Q score n)) atTop (𝓝 u):=
    hu.congr (fun n=>(mp n).measureReal_preimage ((mg n).inter (program_meas Q score n)).nullMeasurableSet)
  refine ⟨u/d,?_,?_,joint.div den dp.ne'⟩
  · exact div_nonneg (le_of_tendsto_of_tendsto tendsto_const_nhds joint (Eventually.of_forall (fun n=>measureReal_nonneg))) dp.le
  exact (div_le_one dp).mpr (le_of_tendsto_of_tendsto joint den (Eventually.of_forall (fun n=>measureReal_mono inter_subset_left)))

#print axioms conditional_actual_rings_from_common_red
end KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment.Seam.IntegerBags
end
