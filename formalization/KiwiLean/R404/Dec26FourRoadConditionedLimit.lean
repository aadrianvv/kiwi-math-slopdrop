import KiwiLean.R404.Dec26FourRoadIntegerQueries
import KiwiLean.R404.Dec26PositiveRoadConditionalLaw
import KiwiLean.R404.Dec26RankedRoadOriginalRings
import KiwiLean.R404.Dec25CorridorFourRoadFloor

/-! A genuinely conditioned stochastic limit on a geometric subset
of the ranked ring event, with no assumed sharp denominator, no
conditional weak limit and no independence of the tested decisions.
This does not identify conditioning on these four particular roads
with conditioning on *all* four-arm configurations. -/
noncomputable section
namespace KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment.Seam.IntegerBags
open Set Filter MeasureTheory RimRead TopologicalSpace CCKInterface Arms
open KiwiLean.R398.Arm (critical)
open scoped Topology Classical
variable {X Z E:Type*} [MetricSpace Z] [SecondCountableTopology Z] [MetricSpace E] [MeasurableSpace E]
    [BorelSpace E] [SecondCountableTopology E] [CompleteSpace E]

def trueFourRoads (n:ℕ):Set Config:=⋂i:Fin 4,rayEvent (2*(n+1)) (30*(n+1)) (n+1) i

theorem trueFourRoads_as_program (n:ℕ):trueFourRoads n=trueDecision roadQuery (fun bits=>∀i,bits i=true) n:=by
  ext u
  simp only [trueFourRoads,trueDecision,mem_iInter,mem_ofPred_eq,decide_eq_true_eq,road_query_hit]

theorem trueFourRoads_positive:
    ∃c:ℝ,0<c ∧ ∀ᶠ n:ℕ in atTop,c≤(siteLaw critical).real (trueFourRoads n):=by
  obtain ⟨c,cp,price⟩:=KiwiLean.R398.Arm.critical_fixed_aspect 15 (by decide)
  refine ⟨c^4,pow_pos cp _,?_⟩
  filter_upwards [eventually_ge_atTop (16:ℕ)] with n large
  dsimp only [trueFourRoads]
  rw [four_roads_probability (by omega : n+1<2*(n+1))]
  apply pow_le_pow_left₀ cp.le _ 4
  rw [show 30*(n+1)=15*(2*(n+1)) by omega]
  exact price _ (by omega) _ _

theorem trueFourRoads_force_ring:
    ∀ᶠ n:ℕ in atTop,trueFourRoads n⊆{u|Nonempty (ActualDiskRoutes (12*(n+1:ℕ):ℝ) (4*(n+1)) u)}:=by
  filter_upwards [eventually_ge_atTop (2:ℕ)] with n large
  apply four_roads_original_ring (by omega) (by omega) (by omega)
  · push_cast
    linarith
  push_cast
  have large':(2:ℝ)≤n:=by exact_mod_cast large
  linarith

theorem conditioned_on_actual_four_roads {I:Type*}[Fintype I](Q:I→Query)(ν:Measure E)[IsProbabilityMeasure ν]
    (compactify:(ℝ×ℝ)→X)(loops:ℕ→Config→E)(flip:E→E)
    (native:ClippedPresentation (Z:=Z) mesh compactify loops flip)
    (source:∀a b o:ℝ×ℝ,aboutKernel o a b→OrdinaryRedRoom ν loops a b):
    ∃p:ℝ,0<p ∧ Tendsto (fun n=>(siteLaw critical).real (trueFourRoads n)) atTop (𝓝 p) ∧
     ∀score:(I→Bool)→Prop,∃v:ℝ,0≤v ∧ v≤1 ∧ Tendsto (fun n=>
      (siteLaw critical).real (trueFourRoads n∩trueDecision Q score n)/(siteLaw critical).real (trueFourRoads n))
        atTop (𝓝 v):=by
  obtain ⟨c,cp,paid⟩:=trueFourRoads_positive
  simp only [trueFourRoads_as_program] at paid ⊢
  obtain ⟨p,hp,limit,every⟩:=conditional_law_of_positive_road_panel Q roadQuery _ ν compactify loops flip native source cp paid
  exact ⟨p,cp.trans_le hp,limit,every⟩

#print axioms trueFourRoads_positive
#print axioms trueFourRoads_force_ring
#print axioms conditioned_on_actual_four_roads
end KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment.Seam.IntegerBags
end
