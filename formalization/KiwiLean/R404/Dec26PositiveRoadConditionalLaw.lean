import KiwiLean.R404.Dec26OrdinaryLiteralSharpTerminals

/-! A true conditional limit, not a division of independent marginals:
condition on a (possibly Boolean or signed) finite road certificate
read in the same fixed critical field as the observer. The sole extra
requirement besides the ordinary red source is a genuine positive
denominator, e.g. supplied by actual disjoint RSW roads. -/
noncomputable section
namespace KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment.Seam.IntegerBags
open Set Filter MeasureTheory RimRead TopologicalSpace CCKInterface
open KiwiLean.R398.Arm (critical)
open scoped Topology Classical
variable {X Z E:Type*} [MetricSpace Z] [SecondCountableTopology Z] [MetricSpace E] [MeasurableSpace E]
    [BorelSpace E] [SecondCountableTopology E] [CompleteSpace E]

def trueDecision {I:Type*}(Q:I→Query)(score:(I→Bool)→Prop)(n:ℕ):Set Config:=
 {ω|score (fun i=>decide (ω∈(Q i).hit n))}

theorem conditional_law_of_positive_road_panel {I J:Type*}[Fintype I][Fintype J]
    (Q:I→Query)(roads:J→Query)(condition:(J→Bool)→Prop)(ν:Measure E)[IsProbabilityMeasure ν]
    (compactify:(ℝ×ℝ)→X)(loops:ℕ→Config→E)(flip:E→E)
    (native:ClippedPresentation (Z:=Z) mesh compactify loops flip)
    (source:∀a b o:ℝ×ℝ,aboutKernel o a b→OrdinaryRedRoom ν loops a b)
    {c:ℝ}(cp:0<c)(floor:∀ᶠ n:ℕ in atTop,c≤(siteLaw critical).real (trueDecision roads condition n)):
    ∃p:ℝ,c≤p ∧ Tendsto (fun n=>(siteLaw critical).real (trueDecision roads condition n)) atTop (𝓝 p) ∧
     ∀score:(I→Bool)→Prop,∃v:ℝ, 0≤v ∧ v≤1 ∧ Tendsto (fun n=>
      (siteLaw critical).real (trueDecision roads condition n∩trueDecision Q score n)/(siteLaw critical).real (trueDecision roads condition n))
        atTop (𝓝 v):=by
  obtain ⟨p,hp⟩:=finite_sharp_from_literal_red_law ν compactify loops flip native source roads condition
  have lower:c≤p:=le_of_tendsto_of_tendsto tendsto_const_nhds hp floor
  have pos:=cp.trans_le lower
  refine ⟨p,lower,hp,?_⟩
  intro score
  obtain ⟨d,hd⟩:=finite_sharp_from_literal_red_law ν compactify loops flip native source (Sum.elim Q roads)
    (fun bits=>condition (fun j=>bits (Sum.inr j)) ∧ score (fun i=>bits (Sum.inl i)))
  have joint:Tendsto (fun n=>(siteLaw critical).real (trueDecision roads condition n∩trueDecision Q score n)) atTop (𝓝 d):=by
    apply hd.congr fun n=>?_ 
    apply congrArg (siteLaw critical).real
    ext u
    simp [trueDecision]
    apply and_congr
    · apply iff_of_eq
      apply congrArg condition
      funext j
      exact Bool.decide_congr Iff.rfl
    apply iff_of_eq
    apply congrArg score
    funext i
    exact Bool.decide_congr Iff.rfl
  refine ⟨d/p,?_,?_,joint.div hp pos.ne'⟩
  · exact div_nonneg (le_of_tendsto_of_tendsto tendsto_const_nhds joint (Eventually.of_forall (fun n=>measureReal_nonneg))) pos.le
  exact (div_le_one pos).mpr (le_of_tendsto_of_tendsto joint hp (Eventually.of_forall (fun n=>measureReal_mono inter_subset_left)))

#print axioms conditional_law_of_positive_road_panel
end KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment.Seam.IntegerBags
end
