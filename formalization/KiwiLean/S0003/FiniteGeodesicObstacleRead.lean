import KiwiLean.S0003.RiemannianCoreLipschitz
import KiwiLean.S0003.SmoothTrialTransplant
/-! Read all balls in an actual finite geodesic cluster in a single coordinate
chart. Only the inverse chart's derivative on a larger ball is needed: the
path joining a target point to its centre may exit the small ball. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.S0003
open Bundle Set Filter Metric MeasureTheory Manifold
open scoped Bundle ENNReal NNReal Manifold ContDiff Topology
attribute [local instance] normedAddCommGroupTangentSpaceVectorSpace normedSpaceTangentSpaceVectorSpace
variable {E H M ι:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I:ModelWithCorners ℝ E H} [PseudoMetricSpace M] [ChartedSpace H M]
  [RiemannianBundle (fun (x:M)=>TangentSpace I x)] [IsRiemannianManifold I M] [IsManifold I 1 M]

set_option backward.isDefEq.respectTransparency false in
theorem finite_geodesic_obstacle_read (o p:M) (cent:ι→M) (z:ι→E) (F:E→ℝ) {a s:ℝ} (sp:0<s)
    {K:ℝ≥0} (kp:0<K) (hp:a≤s/2) (hc:∀i,cent i∈ball p (s/2))
    (trueSource:ball p (4*s)⊆(extChartAt I o).source)
    (bound:∀q∈ball p (4*s),‖mfderiv I 𝓘(ℝ,E) (extChartAt I o) q‖ₑ≤(K:ℝ≥0∞))
    (coordinates:∀i,(extChartAt I o) (cent i)=z i)
    (one:∀x∈(⋃i,closedBall (z i) ((K:ℝ)*a)),F x=1):
    ∀q∈(⋃i,closedBall (cent i) a),chartTrial I o F q=1:=by
  let e:=extChartAt I o
  have sm (q:M) (hq:q∈ball p (4*s)):ContMDiffAt I 𝓘(ℝ,E) 1 e q:=
    contMDiffAt_extChartAt' (by rw [←extChartAt_source I o];exact trueSource hq)
  have lips:=true_chart_reverse_lipschitz (I:=I) p e sp kp sm bound
  intro q hq
  obtain ⟨i,hi⟩:=mem_iUnion.mp hq
  have ci:=mem_ball.mp (hc i)
  have qq:q∈ball p s:=mem_ball.mpr ((dist_triangle q (cent i) p).trans_lt
    (by linarith only [mem_closedBall.mp hi,hp,ci]))
  have cq:cent i∈ball p s:=ball_subset_ball (by linarith) (hc i)
  have hs:q∈e.source:=trueSource (ball_subset_ball (by linarith) qq)
  rw [(chartTrial_near o F hs).self_of_nhds,Function.comp_apply]
  apply one _ (mem_iUnion.mpr ⟨i,?_⟩)
  rw [←coordinates i]
  exact (lips.dist_le_mul q qq (cent i) cq).trans (mul_le_mul_of_nonneg_left (mem_closedBall.mp hi) K.coe_nonneg)

#print axioms finite_geodesic_obstacle_read
end KiwiLean.S0003
