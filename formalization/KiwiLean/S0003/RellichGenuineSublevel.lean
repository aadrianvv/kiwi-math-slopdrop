import KiwiLean.S0003.RellichFiniteApproximation
import KiwiLean.S0003.RellichGenuineFiniteFrame
import KiwiLean.S0003.SmoothCoreMajorant
/-! Genuine Rellich compactness: bounded sublevels of the original closed
smooth physical energy epigraph have compact L² closure. No finiteness of
the atlas, compactness of the embedding, or compactness of individual
sublevels is assumed. The approximating smooth functions can have slightly
higher energy than their limit. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.S0003
open Bundle Set Filter Metric MeasureTheory Manifold Bornology
open scoped Classical Bundle ENNReal NNReal Manifold ContDiff Topology
attribute [local instance] normedAddCommGroupTangentSpaceVectorSpace normedSpaceTangentSpaceVectorSpace
variable {E H M:Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] [TopologicalSpace H] {I:ModelWithCorners ℝ E H}
    [I.Boundaryless] [MetricSpace M] [ChartedSpace H M] [MeasurableSpace M] [BorelSpace M]
    [RiemannianBundle (fun (x:M)=>TangentSpace I x)] [IsManifold I 1 M] [IsRiemannianManifold I M]
    [IsContinuousRiemannianBundle E (fun (x:M)=>TangentSpace I x)] [CompactSpace M]

set_option backward.isDefEq.respectTransparency false in
theorem true_compact_energy_sublevels (ν:Measure M) [IsFiniteMeasure ν] (vol:HasRiemannianChartVolume I ν)
    {A:ℝ} (an:0≤A):
    IsCompact (closure {u:Lp ℝ 2 ν|‖u‖≤A ∧ ∃s≤A,(u,s)∈closure (smoothMajorantEpigraph I ν)}):=by
  obtain ⟨R,K,rp,kn,mesh⟩:=true_smooth_finite_rank ν vol
  apply compact_of_finite_dimensional_approximation
  · exact isBounded_iff_forall_norm_le.mpr ⟨A,fun _ h=>h.1⟩
  intro ε ep
  let B:=2*(A+1)
  have bn:0≤B:=by dsimp only [B];linarith
  let L:=1+K+B
  have lp:0<L:=by dsimp only [L];linarith
  have cost:K*B≤L^2:=by dsimp only [L];nlinarith [sq_nonneg K,sq_nonneg B,mul_nonneg kn bn]
  let τ:=min (R/2) (ε/(4*L))
  have tp:0<τ:=lt_min (half_pos rp) (div_pos ep (by positivity))
  have tr:τ<R:=(min_le_left _ _).trans_lt (half_lt_self rp)
  have lim:L*τ≤ε/4:=by
    have d:τ≤ε/(4*L):=min_le_right _ _
    rw [le_div_iff₀ (by positivity:0<4*L)] at d
    linarith
  obtain ⟨V,fd,compress⟩:=mesh τ tp tr
  refine ⟨V,fd,?_⟩
  intro u hu
  obtain ⟨_,s,sa,us⟩:=hu
  let δ:=min (ε/2) 1
  obtain ⟨z,hz,dz⟩:=Metric.mem_closure_iff.mp us δ (lt_min (half_pos ep) zero_lt_one)
  change max (dist u z.1) (dist s z.2)<δ at dz
  have du:dist u z.1<ε/2:=((le_max_left _ _).trans_lt dz).trans_le (min_le_left _ _)
  have dc:dist s z.2<1:=((le_max_right _ _).trans_lt dz).trans_le (min_le_right _ _)
  obtain ⟨f,h,hf,sm,hi,maj,zf,ze⟩:=hz
  have hb:(∫p,h p ∂ν)≤B:=by
    rw [Real.dist_eq] at dc
    dsimp only [B]
    linarith [(abs_lt.mp dc).1]
  obtain ⟨w,wm,hw⟩:=compress f h hf sm hi maj
  have sq:‖z.1-w‖^2≤(L*τ)^2:=by
    rw [zf]
    calc
      _ ≤ K*τ^2*B:=hw.trans (mul_le_mul_of_nonneg_left hb (mul_nonneg kn (sq_nonneg _)))
      _ = (K*B)*τ^2:=by ring
      _ ≤ L^2*τ^2:=mul_le_mul_of_nonneg_right cost (sq_nonneg _)
      _ = _:=by ring
  have near:=((sq_le_sq₀ (norm_nonneg _) (mul_nonneg lp.le tp.le)).mp sq).trans lim
  refine ⟨⟨w,wm⟩,?_⟩
  have tri:=dist_triangle u z.1 w
  rw [dist_eq_norm z.1 w,dist_eq_norm u w] at tri
  linarith

#print axioms true_compact_energy_sublevels
end KiwiLean.S0003
