import KiwiLean.S0003.GenuineChartPatchMass
import KiwiLean.S0003.RiemannianCoreSelection
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
/-! Genuine lower volume of an entire family of all small chart cells,
uniform in their centers. This is the quantitative ingredient for
positive-time smoothing, not just qualitative full support. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.S0003
open Bundle Set Filter Metric MeasureTheory Manifold
open scoped ENNReal NNReal Manifold ContDiff Topology
attribute [local instance] normedAddCommGroupTangentSpaceVectorSpace normedSpaceTangentSpaceVectorSpace
variable {E H M:Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] [TopologicalSpace H] {I:ModelWithCorners ℝ E H}
    [I.Boundaryless] [MetricSpace M] [ChartedSpace H M] [MeasurableSpace M] [BorelSpace M]
    [RiemannianBundle (fun (x:M)=>TangentSpace I x)] [IsManifold I 1 M]
    [IsContinuousRiemannianBundle E (fun (x:M)=>TangentSpace I x)]

set_option backward.isDefEq.respectTransparency false in
theorem true_chart_cell_volume_floor (ν:Measure M) [IsFiniteMeasure ν] (vol:HasRiemannianChartVolume I ν) (o:M):
    let e:=extChartAt I o
    ∃R c:ℝ,0<R ∧ 0<c ∧ ∀a∈closedBall (e o) R,∀τ:ℝ,0<τ→τ<R→
      c*τ^Module.finrank ℝ E≤ν.real (e.symm '' closedBall a τ) := by
  intro e
  let d:=Module.finrank ℝ E
  let v:ℝ:=(volume:Measure E).real (closedBall 0 1)
  have vp:0<v:=ENNReal.toReal_pos (Metric.measure_closedBall_pos (volume:Measure E) (0:E) zero_lt_one).ne'
    (isCompact_closedBall (0:E) 1).measure_lt_top.ne
  obtain ⟨R,K,L,rp,_,lp,tg,fw,bk,_,_⟩:=bounded_physical_chart_core (I:=I) o
  let j:ℝ≥0:=(L^d)⁻¹
  have jp:0<(j:ℝ):=by exact_mod_cast (inv_pos.mpr (pow_pos lp d))
  refine ⟨R,(j:ℝ)*v,rp,mul_pos jp vp,?_⟩
  intro a ha τ tp tr
  let C:=closedBall a τ
  have inside:C⊆ball (e o) (2*R):=by
    intro x hx
    apply mem_ball.mpr
    exact (dist_triangle x a (e o)).trans_lt (by linarith [mem_closedBall.mp hx,mem_closedBall.mp ha])
  have lower:(↑j:ℝ≥0∞)*(volume C)≤ν (e.symm '' C):=
    (true_chart_patch_mass ν vol o C (isCompact_closedBall _ _) (inside.trans tg) lp
      (fun x hx=>fw x (inside hx)) (fun x hx=>bk x (inside hx))).1
  have price:=ENNReal.toReal_mono (measure_ne_top ν _) lower
  rw [ENNReal.toReal_mul,ENNReal.coe_toReal] at price
  change (j:ℝ)*(volume:Measure E).real (closedBall a τ)≤ν.real (e.symm '' closedBall a τ) at price
  rw [Measure.addHaar_real_closedBall' (volume:Measure E) a tp.le] at price
  change ((j:ℝ)*v)*τ^d≤_
  calc
    _ = (j:ℝ)*(τ^d*v) := by ring
    _ ≤ _ := price

#print axioms true_chart_cell_volume_floor
end KiwiLean.S0003
