import KiwiLean.S0003.GenuineLocalPoincare
import KiwiLean.S0003.GenuineVolumeSupport
import KiwiLean.S0003.PoincareCompactCover
/-! Honest compact connected manifold Poincaré inequality on smooth
tests in the Dirichlet form domain. Only the defining coordinate
formula for the original Riemannian volume is supplied. No positive
gap, normalizing mass, chart constant, finite coloring or overlap
bound is a premise. -/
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
    [IsContinuousRiemannianBundle E (fun (x:M)=>TangentSpace I x)] [CompactSpace M] [ConnectedSpace M]

set_option backward.isDefEq.respectTransparency false in
theorem true_compact_majorant_poincare (ν:Measure M) (vol:HasRiemannianChartVolume I ν):
    ∃C:ℝ,0<C ∧ ∀(f h:M→ℝ),ContMDiff I 𝓘(ℝ,ℝ) 1 f →
      Integrable h ν → (∀p,‖mvfderiv I f p‖^2≤h p) →
      (∫x,(f x-(∫z,f z ∂ν)/ν.real univ)^2 ∂ν)≤C*(∫p,h p ∂ν):=by
  classical
  have : IsLocallyFiniteMeasure ν:=(true_volume_regular ν vol).1
  have : Measure.IsOpenPosMeasure ν:=(true_volume_regular ν vol).2
  have pos:0<ν.real univ:=ENNReal.toReal_pos (isOpen_univ.measure_pos ν univ_nonempty).ne' (measure_ne_top ν univ)
  let A:Type _:= {fh:(M→ℝ)×(M→ℝ) // ContMDiff I 𝓘(ℝ,ℝ) 1 fh.1 ∧ Integrable fh.2 ν ∧ ∀p,‖mvfderiv I fh.1 p‖^2≤fh.2 p}
  let F:=fun t:A=>t.val.1
  let G:=fun t:A=>∫x,t.val.2 x ∂ν
  have iF:∀t:A,Integrable (F t) ν:=by
    intro t
    rw [←integrableOn_univ]
    exact t.property.1.continuous.continuousOn.integrableOn_compact isCompact_univ
  have i2:∀t:A,Integrable (fun x=>(F t x)^2) ν:=by
    intro t
    rw [←integrableOn_univ]
    exact (t.property.1.continuous.pow 2).continuousOn.integrableOn_compact isCompact_univ
  choose U cmp nh P p nn using genuine_local_smooth_majorant_gap ν vol
  obtain ⟨C,cp,h⟩:=compact_cover_true_gap ν pos F G (fun t=>integral_nonneg (fun x=>(sq_nonneg _).trans (t.property.2.2 x)))
    iF i2 (fun x=>interior (U x)) U (fun _=>isOpen_interior)
    (fun x=>mem_interior_iff_mem_nhds.mpr (nh x)) (fun x=>(cmp x).measurableSet)
    (fun _=>interior_subset) (fun x=>⟨P x,p x,fun t=>nn x t.val.1 t.val.2 t.property.1 t.property.2.1 t.property.2.2⟩)
  exact ⟨C,cp,fun f w df gi maj=>h ⟨(f,w),df,gi,maj⟩⟩

set_option backward.isDefEq.respectTransparency false in
theorem true_compact_manifold_poincare (ν:Measure M) (vol:HasRiemannianChartVolume I ν):
    ∃C:ℝ,0<C ∧ ∀(f:M→ℝ),ContMDiff I 𝓘(ℝ,ℝ) 1 f →
      Integrable (fun x=>‖mvfderiv I f x‖^2) ν →
      (∫x,(f x-(∫z,f z ∂ν)/ν.real univ)^2 ∂ν)≤C*(∫p,‖mvfderiv I f p‖^2 ∂ν):=by
  obtain ⟨C,p,each⟩:=true_compact_majorant_poincare ν vol
  exact ⟨C,p,fun f df gi=>each f _ df gi (fun _=>le_rfl)⟩

#print axioms true_compact_majorant_poincare
#print axioms true_compact_manifold_poincare
end KiwiLean.S0003
