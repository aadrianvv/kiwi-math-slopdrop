import KiwiLean.R404.Dec23JointRegularDisks
import KiwiLean.R404.TriangularShortcutPairConvergence
/-! Genuine ordinary full-plane disk links in a common coupled signed
state. Wires overlap or may be strongly correlated; nevertheless every
decision in the finite family is correct on one event of probability
tending to one. The endpoints are the same fixed regular-radius disks
used to cover the critical area measurement cells. -/
noncomputable section
namespace KiwiLean.R404.Triangular
open Set Filter Function Metric MeasureTheory ProbabilityTheory
open scoped ENNReal Topology Classical symmDiff

theorem ordinary_signed_pair_vector {X State κ:Type*} [MeasurableSpace X] [TopologicalSpace State]
    [MeasurableSpace State] [OpensMeasurableSpace State] [Fintype κ]
    {μ:Measure X} [IsFiniteMeasure μ]{D:ShortcutQuadTopology State}
    {R:ℕ→ℝ}{p:ℝ→Icc (0:ℝ) 1}
    (K:ShortcutQuadCoupling μ D R p)(rp:∀n,0<R n)(grow:Tendsto R atTop atTop)
    (topology:ShortcutArcStraightening PhysicalPlane)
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
    (fun i=>K.tendsto_pair_disagreement rp grow topology qp q1 C0 bp physical _ _ (ap.trans rr.1)
      (by linarith only [rr.2,sep i]) law (good i))

#print axioms ordinary_signed_pair_vector
end KiwiLean.R404.Triangular
end
