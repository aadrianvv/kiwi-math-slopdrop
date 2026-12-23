import Mathlib.MeasureTheory.Measure.Prokhorov
import Mathlib.MeasureTheory.Measure.Portmanteau
import Mathlib.Topology.Sequences
/-! Closure and antisymmetry of stochastic comparison by genuine monotone
couplings of compact observations. Countably many increasing measurable
tests need only separate individual observations, not generate a
convergence-determining class for probability laws. -/
noncomputable section
namespace KiwiLean.R404.OrderedRead
open Set Filter MeasureTheory Metric
open scoped ENNReal Topology
variable {X:Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    [SecondCountableTopology X] [CompactSpace X]
def Dom (r:X→X→Prop)(u v:ProbabilityMeasure X):Prop:=
  ∃q:ProbabilityMeasure (X×X),q.map Prod.fst=u ∧ q.map Prod.snd=v ∧
    ∀ᵐ z ∂(q:Measure (X×X)),r z.1 z.2

omit [MetricSpace X] [BorelSpace X] [SecondCountableTopology X] [CompactSpace X] in
theorem test_le {r:X→X→Prop}{u v:ProbabilityMeasure X}(h:Dom r u v)
    (A:Set X)(meas:MeasurableSet A)(up:∀{x y},r x y→x∈A→y∈A):
    (u:Measure X) A≤(v:Measure X) A:=by
  obtain ⟨q,rfl,rfl,good⟩:=h
  change (q:Measure (X×X)).map Prod.fst A≤(q:Measure (X×X)).map Prod.snd A
  rw [Measure.map_apply measurable_fst meas,Measure.map_apply measurable_snd meas]
  apply measure_mono_ae
  filter_upwards [good] with z hz
  exact up hz

omit [MetricSpace X] [BorelSpace X] [SecondCountableTopology X] [CompactSpace X] in
theorem antisymm {I:Type*}[Countable I]{r:X→X→Prop}(A:I→Set X)
    (meas:∀i,MeasurableSet (A i))(up:∀i {x y},r x y→x∈A i→y∈A i)
    (separate:∀x y,(∀i,x∈A i↔y∈A i)→x=y)
    {u v:ProbabilityMeasure X}(h:Dom r u v)(rev:Dom r v u):u=v:=by
  obtain ⟨q,uq,vq,ord⟩:=h
  have bits (i:I):∀ᵐ z ∂(q:Measure (X×X)),z.1∈A i↔z.2∈A i:=by
    let B:Set (X×X):=Prod.fst ⁻¹' A i
    let C:Set (X×X):=Prod.snd ⁻¹' A i
    have le:B ≤ᵐ[(q:Measure (X×X))] C:=ord.mono (fun _ z=>up i z)
    have back: (q:Measure (X×X)) C ≤ (q:Measure (X×X)) B:=by
      have H:=test_le rev (A i) (meas i) (up i)
      rw [←vq,←uq] at H
      change (q:Measure (X×X)).map Prod.snd _ ≤ (q:Measure (X×X)).map Prod.fst _ at H
      rwa [Measure.map_apply measurable_snd (meas i),Measure.map_apply measurable_fst (meas i)] at H
    exact (ae_eq_of_ae_subset_of_measure_ge le back ((meas i).preimage measurable_fst).nullMeasurableSet (measure_ne_top _ _)).mono
      (fun _ eq=>Iff.of_eq eq)
  have both:∀ᵐ z ∂(q:Measure (X×X)),z.1=z.2:=(ae_all_iff.mpr bits).mono (fun z hz=>separate _ _ hz)
  rw [←uq,←vq]
  exact Subtype.ext (Measure.map_congr both)

theorem dom_limit {r:X→X→Prop}(closedR:IsClosed {z:X×X|r z.1 z.2})
    {a b:ℕ→ProbabilityMeasure X}{u v:ProbabilityMeasure X}
    (first:Tendsto a atTop (𝓝 u))(last:Tendsto b atTop (𝓝 v))(links:∀ᶠ n in atTop,Dom r (a n) (b n)):
    Dom r u v:=by
  obtain ⟨N,hn⟩:=eventually_atTop.mp links
  choose q left right good using fun n:ℕ=>hn (n+N) (by omega)
  obtain ⟨m,_,j,ij,lim⟩:=isCompact_univ.tendsto_subseq (fun n=>mem_univ (q n))
  have sub:= (tendsto_add_atTop_nat N).comp ij.tendsto_atTop
  have fst:m.map Prod.fst=u:=by
    apply tendsto_nhds_unique (((ProbabilityMeasure.continuous_map (continuous_fst:Continuous (@Prod.fst X X))).tendsto m).comp lim)
    exact (first.comp sub).congr (fun n=>(left _).symm)
  have snd:m.map Prod.snd=v:=by
    apply tendsto_nhds_unique (((ProbabilityMeasure.continuous_map (continuous_snd:Continuous (@Prod.snd X X))).tendsto m).comp lim)
    exact (last.comp sub).congr (fun n=>(right _).symm)
  refine ⟨m,fst,snd,?_⟩
  let B:Set (X×X):={z|r z.1 z.2}
  have zero (n:ℕ):(q n:Measure (X×X)) Bᶜ=0:=ae_iff.mp (good n)
  apply ae_iff.mpr
  change (m:Measure (X×X)) Bᶜ=0
  apply le_zero_iff.mp
  apply (ProbabilityMeasure.le_liminf_measure_open_of_tendsto lim closedR.isOpen_compl).trans
  exact liminf_le_of_frequently_le (Eventually.of_forall (fun n=>(zero (j n)).le)).frequently

#print axioms antisymm
#print axioms dom_limit
end KiwiLean.R404.OrderedRead