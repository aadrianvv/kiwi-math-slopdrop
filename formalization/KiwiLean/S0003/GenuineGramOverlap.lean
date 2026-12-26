import KiwiLean.S0003.GenuineGramPatchRead
import KiwiLean.S0003.GenuineVolumeTransition
/-! Full compatibility of arbitrary compact physical patches, using the
genuine smooth coordinate change on their overlap. This includes charts
with different centers, domains, orientations, and grid scales. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.S0003
open Bundle Set Metric MeasureTheory Manifold
open scoped Bundle ENNReal NNReal Manifold ContDiff Topology
attribute [local instance] normedAddCommGroupTangentSpaceVectorSpace normedSpaceTangentSpaceVectorSpace
variable {E H M:Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] [TopologicalSpace H] {I:ModelWithCorners ℝ E H}
    [I.Boundaryless] [TopologicalSpace M] [T2Space M] [ChartedSpace H M] [MeasurableSpace M] [BorelSpace M]
    [RiemannianBundle (fun (x:M)=>TangentSpace I x)] [IsManifold I 1 M]

set_option backward.isDefEq.respectTransparency false in
theorem true_compact_gram_overlap (a b:M) {C D:Set E}
    (cp:IsCompact C) (ct:C⊆(extChartAt I a).target) (dp:IsCompact D) (dt:D⊆(extChartAt I b).target):
    (compactGramPatch I a C).restrict ((extChartAt I b).symm '' D)=
      (compactGramPatch I b D).restrict ((extChartAt I a).symm '' C):=by
  let e:=extChartAt I a
  let f:=extChartAt I b
  let t:=f ∘ e.symm
  let U:=e.symm '' C
  let V:=f.symm '' D
  have um:MeasurableSet U:=(cp.image_of_continuousOn ((continuousOn_extChartAt_symm a).mono ct)).measurableSet
  have vm:MeasurableSet V:=(dp.image_of_continuousOn ((continuousOn_extChartAt_symm b).mono dt)).measurableSet
  ext1 Z mz
  let A:=C∩(e.symm ⁻¹' (Z∩V))
  let B:=D∩(f.symm ⁻¹' (Z∩U))
  have readA:=true_compact_patch_read a cp ct (mz.inter vm)
  have readB:=true_compact_patch_read b dp dt (mz.inter um)
  have away {x:E} (inA:x∈A):e.symm x∈f.source:=by
    obtain ⟨y,hy,q⟩:=inA.2.2
    exact q ▸ f.map_target (dt hy)
  have changeSet:t '' A=B:=by
    ext y;constructor
    · rintro ⟨x,hx,rfl⟩
      obtain ⟨v,hv,hv'⟩:=hx.2.2
      have tv:t x=v:=by change f (e.symm x)=v;rw [←hv',f.right_inv (dt hv)]
      rw [tv]
      exact ⟨hv,hv'.symm ▸ hx.2.1,⟨x,hx.1,hv'.symm⟩⟩
    · intro hy
      obtain ⟨x,hx,hx'⟩:=hy.2.2
      refine ⟨x,⟨hx,hx'.symm ▸ hy.2.1,⟨y,hy.1,hx'.symm⟩⟩,?_⟩
      change f (e.symm x)=y
      rw [hx',f.right_inv (dt hy.1)]
  have it:InjOn t A:=by
    intro x hx y hy eq
    exact e.symm.injOn (ct hx.1) (ct hy.1) (f.injOn (away hx) (away hy) eq)
  have dt' (x:E) (hx:x∈A):DifferentiableAt ℝ t x:=by
    have inverse:MDifferentiableAt 𝓘(ℝ,E) I e.symm x:=by
      have h:=mdifferentiableWithinAt_extChartAt_symm (ct hx.1)
      simpa only [I.range_eq_univ,mdifferentiableWithinAt_univ] using h
    have base:e.symm x∈(chartAt H b).source:=by rw [←extChartAt_source I b];exact away hx
    exact mdifferentiableAt_iff_differentiableAt.mp ((mdifferentiableAt_extChartAt (I:=I) base).comp x inverse)
  have mass:=weighted_overlap_read (volume:Measure E) readA.1 t (fun x=>fderiv ℝ t x)
    (fun x hx=>(dt' x hx).hasFDerivAt.hasFDerivWithinAt) it (chartGramDensity I a) (chartGramDensity I b)
    (fun x hx=>true_transition_density a b x (ct hx.1) (away hx))
  rw [Measure.restrict_apply mz,Measure.restrict_apply mz,readA.2,readB.2]
  change (∫⁻x in A,chartGramDensity I a x ∂volume)=∫⁻x in B,chartGramDensity I b x ∂volume
  rw [←changeSet]
  exact mass.symm

#print axioms true_compact_gram_overlap
end KiwiLean.S0003

