import KiwiLean.S0003.GenuineVolumeSupport
import KiwiLean.S0003.RiemannianCoreLipschitz
import KiwiLean.S0003.CompactBallGrowth
/-! Global true-volume input for the intrinsic Green convolution. The
density comes from the actual Riemannian Gram determinant and the radius
comparison from lengths of actual curves; no volume-growth law is assumed. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.S0003
open Bundle Set Filter Metric MeasureTheory Manifold
open scoped Bundle ENNReal NNReal Manifold ContDiff Topology
attribute [local instance] normedAddCommGroupTangentSpaceVectorSpace normedSpaceTangentSpaceVectorSpace
variable {E H M:Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] [TopologicalSpace H] {I:ModelWithCorners ℝ E H}
    [I.Boundaryless] [MetricSpace M] [ChartedSpace H M] [MeasurableSpace M] [BorelSpace M]
    [RiemannianBundle (fun (x:M)=>TangentSpace I x)] [IsManifold I 1 M] [IsRiemannianManifold I M]
    [IsContinuousRiemannianBundle E (fun (x:M)=>TangentSpace I x)] [CompactSpace M]

set_option backward.isDefEq.respectTransparency false in
theorem true_local_ball_volume_growth (ν:Measure M) (vol:HasRiemannianChartVolume I ν) (o:M):
    ∃b C:ℝ,0<b ∧ 0≤C ∧ ∀p∈ball o b,∀s:ℝ,0<s→s≤b→
      ν (closedBall p s)≤ENNReal.ofReal (C*s^(Module.finrank ℝ E)):=by
  let e:=extChartAt I o
  let d:=Module.finrank ℝ E
  obtain ⟨R,K,L,rp,kp,lp,chart,fw,bk,_,nh⟩:=bounded_physical_chart_core (I:=I) o
  obtain ⟨w,wp,inside⟩:=Metric.mem_nhds_iff.mp nh
  let b:=w/10
  have bp:0<b:=by dsimp only [b];linarith
  have core(q:M)(hq:q∈ball o w):q∈e.source ∧ e q∈ball (e o) (2*R):=by
    obtain ⟨x,hx,eq⟩:=inside hq
    have hc:x∈ball (e o) (2*R):=mem_ball.mpr ((mem_closedBall.mp hx).trans_lt (by linarith))
    rw [←eq];exact ⟨e.map_target (chart hc),by rwa [e.right_inv (chart hc)]⟩
  have ll:LipschitzOnWith L e (ball o (2*b)):=by
    apply true_chart_reverse_lipschitz (I:=I) o e (by positivity) lp
    · intro x hx
      apply contMDiffAt_extChartAt'
      rw [←extChartAt_source I o]
      exact (core x (ball_subset_ball (by dsimp only [b];linarith) hx)).1
    · intro x hx
      obtain ⟨hit,good⟩:=core x (ball_subset_ball (by dsimp only [b];linarith) hx)
      have v:=bk (e x) good
      rw [e.left_inv hit] at v
      exact_mod_cast v
  let V:=((volume:Measure E).real (closedBall (0:E) 1))
  have vv:0≤V:=ENNReal.toReal_nonneg
  let C:=(K:ℝ)^d*((L:ℝ)^d*V)
  refine ⟨b,C,bp,by dsimp only [C];positivity,?_⟩
  intro p hp s sp sb
  let B:=closedBall p s
  have allb:B⊆ball o (2*b):=by
    intro x hx
    apply mem_ball.mpr
    exact (dist_triangle x p o).trans_lt (by linarith [mem_closedBall.mp hx,mem_ball.mp hp])
  have ends(x:M)(hx:x∈B):x∈e.source ∧ e x∈ball (e o) (2*R):=core x
    (ball_subset_ball (by dsimp only [b];linarith) (allb hx))
  have pm:p∈ball o (2*b):=allb (mem_closedBall_self sp.le)
  let A:=e '' B
  have cmp:IsCompact A:=(isCompact_closedBall _ _).image_of_continuousOn
    ((continuousOn_extChartAt o).mono (fun x hx=>(ends x hx).1))
  have cv:A⊆ball (e o) (2*R):=by rintro x ⟨q,hq,rfl⟩;exact (ends q hq).2
  have eq:e.symm '' A=B:=e.symm_image_image_of_subset_source (fun x hx=>(ends x hx).1)
  have ex:A⊆closedBall (e p) ((L:ℝ)*s):=by
    rintro x ⟨q,hq,rfl⟩
    exact mem_closedBall.mpr ((ll.dist_le_mul q (allb hq) p pm).trans
      (mul_le_mul_of_nonneg_left (mem_closedBall.mp hq) L.coe_nonneg))
  have cost:ν B≤(↑(K^d:ℝ≥0):ℝ≥0∞)*(volume A):=by
    rw [←eq]
    exact (true_chart_patch_mass ν vol o A cmp (cv.trans chart) lp
      (fun x hx=>fw x (cv hx)) (fun x hx=>bk x (cv hx))).2
  apply cost.trans ((mul_le_mul_right (measure_mono (μ:=volume) ex) _).trans ?_)
  rw [Measure.addHaar_closedBall' _ _ (mul_nonneg L.coe_nonneg sp.le)]
  have ev: (volume:Measure E) (closedBall (0:E) 1)=ENNReal.ofReal V:=
    (ENNReal.ofReal_toReal ((isCompact_closedBall _ _).measure_lt_top.ne)).symm
  rw [ev,show (↑(K^d:ℝ≥0):ℝ≥0∞)=ENNReal.ofReal ((K:ℝ)^d) by simp]
  rw [←mul_assoc,←ENNReal.ofReal_mul (pow_nonneg K.coe_nonneg _),←ENNReal.ofReal_mul (mul_nonneg (pow_nonneg K.coe_nonneg _) (pow_nonneg (mul_nonneg L.coe_nonneg sp.le) _))]
  exact le_of_eq (congrArg ENNReal.ofReal (by dsimp only [C];rw [mul_pow];ring))

theorem true_uniform_ball_volume_growth (ν:Measure M) (vol:HasRiemannianChartVolume I ν):
    ∃C:ℝ,0≤C ∧ ∀p:M,∀s:ℝ,0<s→ν (closedBall p s)≤ENNReal.ofReal (C*s^(Module.finrank ℝ E)):=by
  let _ : IsLocallyFiniteMeasure ν:=(true_volume_regular ν vol).1
  exact compact_ball_growth ν _ (true_local_ball_volume_growth ν vol)

#print axioms true_local_ball_volume_growth
#print axioms true_uniform_ball_volume_growth
end KiwiLean.S0003
