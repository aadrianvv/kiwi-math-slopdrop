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
def SingleSectionInput (η K A:ℝ):Prop:=
  ∀ {a b:ℝ},0<a→2*a≤b→∀(Q:PathLaw (windowKernel a b)) (S:Set ℝ),S.Nonempty→
    ∀(k:ℝ→ℝ),Continuous k→(∀x∈S,a≤exp x ∧ exp x≤b)→(∀x∈S,0≤k x)→
    ∀{W V:Type}[MeasurableSpace W][MeasurableSpace V](μ:Measure W)(ν:Measure V)
    [IsProbabilityMeasure μ][IsProbabilityMeasure ν] (F:W×V→Q.Ω),MeasurePreserving F (μ.prod ν) Q.μ →
    ∀(H:V→ℝ) (s:ℝ), (∀v,0≤H v) →
    (∀w v u t,t∈S→Q.X t (F (w,u))-Q.X t (F (w,v)) ≤ (H v+H u)*exp (-η*|t-s|))→
    ∀ {D:ℝ},0≤D→∀v:V,
    μ.real {w|F (w,v)∈{z:Q.Ω|∀t∈S,Q.X t z≤k t}}*ν.real {u|H u≤D}
    ≤ (A*(1+(H v+D))^K)*Q.μ.real ({z:Q.Ω|∀t∈S,Q.X t z≤k t}) 
def FamilySectionInput (η K A:ℝ):Prop:=
  ∀ {a b:ℝ},0<a→2*a≤b→∀(Q:PathLaw (windowKernel a b)) (S:Set ℝ),S.Nonempty→
    (∀x∈S,a≤exp x ∧ exp x≤b)→∀(k:ℝ→ℝ),Continuous k→(∀x∈S,0≤k x)→
    ∀{ι W Y:Type}[Fintype ι][MeasurableSpace W][MeasurableSpace Y]
    (μ:Measure W)(ν:ι→Measure Y)[IsProbabilityMeasure μ][∀i,IsProbabilityMeasure (ν i)]
    (F:W×(ι→Y)→Q.Ω),MeasurePreserving F (μ.prod (Measure.pi ν)) Q.μ→
    ∀(H:ι→Y→ℝ) (c D:ι→ℝ), (∀i y,0≤H i y)→(∀i,0≤D i)→
    (∀w v u t,t∈S→Q.X t (F (w,u))-Q.X t (F (w,v)) ≤ (∑i,(H i (v i)+H i (u i))*exp (-η*|t-c i|)))→
    ∀v:ι→Y,μ.real {w|F (w,v)∈{z:Q.Ω|∀t∈S,Q.X t z≤k t}}*(∏i,(ν i).real {y|H i y≤D i})≤
      (∏i,(A*(1+(H i (v i)+D i))^K))*Q.μ.real ({z:Q.Ω|∀t∈S,Q.X t z≤k t})
theorem light_window_below_meas {a b:ℝ} (Q:PathLaw (windowKernel a b)) (S:Set ℝ) (ne:S.Nonempty)
    {k:ℝ→ℝ} (ck:Continuous k):MeasurableSet (({ω:Q.Ω|∀t∈S,Q.X t ω≤k t})):=by
  let := ne.to_subtype
  obtain ⟨z,hz⟩:=TopologicalSpace.exists_dense_seq (↥S)
  have E:({ω:Q.Ω|∀t∈S,Q.X t ω≤k t})={w|∀i:ℕ,Q.X (z i) w≤k (z i)}:=by
    ext w
    constructor
    · exact fun g i=>g _ (z i).2
    · intro h x hx
      exact hz.induction_on (p:=fun v=>Q.X v w≤k v) ⟨x,hx⟩
        (isClosed_le ((Q.cont w).comp continuous_subtype_val) (ck.comp continuous_subtype_val)) h
  rw [E,ofPred_forall]
  exact MeasurableSet.iInter (fun i=>measurableSet_le (Q.meas _) measurable_const)

#print axioms light_window_below_meas
end KiwiLean.R033
