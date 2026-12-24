import KiwiLean.R404.Dec23JointRegularDisks
import KiwiLean.R404.Dec23InteriorPairConvergence

/-! R404 actual pair-test reduction with only the accessible INTERIOR subarc chart.
No arbitrary global endpoint straightening is assumed. The local mathematical
steps are the unchanged physical shortcut and probability arguments. -/
noncomputable section
open Set Filter Function Metric MeasureTheory ProbabilityTheory
open scoped ENNReal Topology Classical symmDiff
namespace KiwiLean.R404.Triangular

theorem ordinary_signed_pair_vector_interior {X State κ:Type*} [MeasurableSpace X] [TopologicalSpace State]
    [MeasurableSpace State] [OpensMeasurableSpace State] [Fintype κ]
    {μ:Measure X} [IsFiniteMeasure μ]{D:ShortcutQuadTopology State}
    {R:ℕ→ℝ}{p:ℝ→Icc (0:ℝ) 1}
    (K:ShortcutQuadCoupling μ D R p)(rp:∀n,0<R n)(grow:Tendsto R atTop atTop)
    (topology:GPSArc.InteriorArcCharts PhysicalPlane)
    {q C β:ℝ}(qp:0<q)(q1:q≤1)(C0:0≤C)(bp:0<β)(physical:ShortcutUnitPublishedInputs p q C β)
    {ν:Measure State} [IsFiniteMeasure ν](law:MeasurePreserving K.limit μ ν)
    (z w:κ→PhysicalPlane){a b:ℝ}(ap:0<a)(ab:a<b)(sep:∀i,2*b<dist (z i) (w i)):
    ∃r∈Ioo a b,Tendsto (fun n=>μ.real {x|∃i,¬(shortcutConnection (R n) (closedBall (z i) r) (closedBall (w i) r) (K.config n x) ↔
      K.limit x∈D.limitPair (z i) (w i) r)}) atTop (𝓝 0):=by
  obtain ⟨r,rr,good⟩:=shared_right_good_radius (fun i s=>ν.real (D.limitPair (z i) (w i) s))
    (fun i _ _ h=>measureReal_mono (fun _ hp=>D.hits_mono (ball_subset_ball h) (ball_subset_ball h) hp)) ab
  refine ⟨r,rr,?_⟩
  exact joint_finite_event_mismatch (fun _=>μ)
    (fun n i=>K.connectionEvent (closedBall (z i) r) (closedBall (w i) r) n)
    (fun _ i=>K.limit ⁻¹' D.limitPair (z i) (w i) r)
    (fun i=>K.tendsto_pair_disagreement_interior rp grow topology qp q1 C0 bp physical _ _ (ap.trans rr.1)
      (by linarith only [rr.2,sep i]) law (good i))

#print axioms ordinary_signed_pair_vector_interior
end KiwiLean.R404.Triangular
