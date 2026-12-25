import KiwiLean.R033.EventualCoordinateTight
import KiwiLean.R033.ConditionalStreamLaw
/-! Multiplicative local domination after genuine rare-event conditioning
yields joint compactness of the entire original coefficient stream. A
coordinate is tested only once its own horizon has been reached. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R033
open Set ProbabilityTheory MeasureTheory Filter Real
open scoped ENNReal Topology

theorem priced_stream_compact {Y:Type*}[MeasurableSpace Y]
    (W:Measure Y)[IsProbabilityMeasure W](ν:Measure ℝ)[IsProbabilityMeasure ν]
    (X:Y→ℕ→ℝ)(raw:MeasurePreserving X W (Measure.infinitePi (fun _:ℕ=>ν)))
    (A:ℕ→Set Y)(ap:∀n,W (A n)≠0)(C:ℕ→ℝ)(cp:∀m,0≤C m)
    (price:∀m:ℕ,0<m→∀E:Set (Fin m→ℝ),MeasurableSet E→∀ᶠ n in atTop,
       (W.real (A n∩(fun y=>seqPrefix m (X y)) ⁻¹' E)/W.real (A n))^2≤
          C m*W.real ((fun y=>seqPrefix m (X y)) ⁻¹' E)):
    IsCompact (closure (Set.range (fun n=>conditionalStreamLaw W X (A n) (ap n)))):=by
  let P:=fun n=>conditionalStreamLaw W X (A n) (ap n)
  apply compact_of_eventual_coordinate_squares P (fun _=>ν) (fun i=>C (i+1)) (fun i=>cp (i+1))
  intro i U mu
  let j:Fin (i+1):=Fin.last i
  let E:Set (Fin (i+1)→ℝ):=(fun c=>c j) ⁻¹' U
  have me:MeasurableSet E:=measurable_pi_apply j mu
  have Xj:MeasurePreserving (fun z:Y=>X z i) W ν:=(measurePreserving_eval_infinitePi (fun _:ℕ=>ν) i).comp raw
  have iu:W.real ((fun y=>seqPrefix (i+1) (X y)) ⁻¹' E)=ν.real U:=
    congrArg ENNReal.toReal (Xj.measure_preimage mu.nullMeasurableSet)
  filter_upwards [price (i+1) (Nat.succ_pos _) E me] with n priceN
  have eq:=conditional_prefix_mass W X raw.measurable (A n) (ap n) (i+1) E me
  have eq':(((P n).map (seqPrefix (i+1)):Measure (Fin (i+1)→ℝ)).real E)=
       (P n:Measure (ℕ→ℝ)).real ((fun z=>z i) ⁻¹' U):=
    congrArg ENNReal.toReal ((P n).map_apply' (seqPrefix_cont _).measurable.aemeasurable me)
  rw [←eq',eq,←iu]
  exact priceN

#print axioms priced_stream_compact
end KiwiLean.R033
