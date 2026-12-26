import KiwiLean.S0003.GenuineGramIntegral
import KiwiLean.S0003.NewtonMollifierWeakLaw
import KiwiLean.S0003.BallChartImage
/-! Genuine approximate charge in the original Riemannian volume, not in
a coordinate volume with an assumed unit Jacobian. In an arbitrary frame
the pole mass is precisely the true Gram density at the pole. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.S0003
open Bundle Set Metric MeasureTheory Real Filter Manifold
open scoped ENNReal Bundle NNReal Manifold ContDiff Topology
attribute [local instance] normedAddCommGroupTangentSpaceVectorSpace normedSpaceTangentSpaceVectorSpace
variable {E H M:Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [Nontrivial E] [MeasurableSpace E] [BorelSpace E] [TopologicalSpace H] {I:ModelWithCorners ℝ E H}
    [TopologicalSpace M] [T2Space M] [ChartedSpace H M] [MeasurableSpace M] [BorelSpace M]
    [RiemannianBundle (fun (x:M)=>TangentSpace I x)]

set_option backward.isDefEq.respectTransparency false in
theorem true_positive_newton_charge (ν:Measure M) (vol:HasRiemannianChartVolume I ν) (o:M)
    {R:ℝ} (rp:0<R) (ct:closedBall ((extChartAt I o) o) R⊆(extChartAt I o).target)
    (jc:ContinuousOn (fun x=>(chartGramDensity I o x).toReal) (closedBall ((extChartAt I o) o) R))
    (F:M→ℝ) (fc:Continuous F) :
    let e:=extChartAt I o
    let a:=e o
    let S:=(volume:Measure E).toSphere.real univ
    let d:=Module.finrank ℝ E
    Tendsto (fun s:ℝ=>∫p in e.symm '' closedBall a R,
      (S⁻¹*newtonMollifier d s ‖e p-a‖)*F p ∂ν) (𝓝[>]0) (𝓝 ((chartGramDensity I o a).toReal*F o)):=by
  intro e a S d
  let C:=closedBall a R
  let B:=closedBall (0:E) R
  let J:=fun x:E=>(chartGramDensity I o x).toReal
  let Z:=fun z:E=>J (a+z)*F (e.symm (a+z))
  have cp:IsCompact C:=isCompact_closedBall _ _
  have cm:MeasurableSet (e.symm '' C):=(cp.image_of_continuousOn ((continuousOn_extChartAt_symm o).mono ct)).measurableSet
  have shift:MapsTo (fun z:E=>a+z) B C:=by
    intro z hz
    simpa only [B,C,mem_closedBall,dist_eq_norm,add_sub_cancel_left,sub_zero] using hz
  have Zc:ContinuousOn Z B:=(jc.mul (fc.comp_continuousOn ((continuousOn_extChartAt_symm o).mono ct))).comp
    (continuous_const.add continuous_id).continuousOn shift
  have zi:IntegrableOn Z B volume:=Zc.integrableOn_compact (isCompact_closedBall _ _)
  have zc:ContinuousAt Z 0:= (Zc 0 (mem_closedBall_self rp.le)).continuousAt (closedBall_mem_nhds _ rp)
  have h0:Z 0=J a*F o:=by dsimp only [Z];rw [add_zero,e.left_inv (mem_extChartAt_source o)]
  have lim:=actual_positive_newton_unit (volume:Measure E) rp Z zi zc
  rw [h0] at lim
  apply lim.congr'
  filter_upwards [self_mem_nhdsWithin (a:=0) (s:=Ioi (0:ℝ))] with s hs
  have sp:0<s:=hs
  let W:=fun x:E=>S⁻¹*newtonMollifier d s ‖x-a‖
  have wc:Continuous W:=by
    exact continuous_const.mul ((newton_mollifier_continuous d sp).comp ((continuous_id.sub continuous_const).norm))
  have chart:ContinuousOn e (e.symm '' C):=(continuousOn_extChartAt o).mono (by rintro _ ⟨x,hx,rfl⟩;exact e.map_target (ct hx))
  let g:=fun p:M=>W (e p)*F p
  have gm:AEStronglyMeasurable g (ν.restrict (e.symm '' C)):=((wc.comp_continuousOn chart).mul fc.continuousOn).aestronglyMeasurable cm
  have xx:=true_chart_integral_price ν vol o C cp ct jc g gm
  change _=∫p in e.symm '' C,g p ∂ν
  rw [xx]
  let V:=fun x:E=>J x*(W x*F (e.symm x))
  have right:(∫x in C,(chartGramDensity I o x).toReal*g (e.symm x) ∂volume)=∫x in C,V x ∂volume:=by
    apply setIntegral_congr_fun cp.measurableSet
    intro x hx
    dsimp only [g,V,J];rw [e.right_inv (ct hx)]
  rw [right]
  have tr:=physical_set_integral (volume:Measure E) a (ρ:=1) zero_lt_one B measurableSet_closedBall V
  rw [show physicalImage a 1 B=C by simpa only [B,C,one_smul,add_zero,one_mul] using physicalImage_closedBall a (0:E) (ρ:=1) zero_lt_one R] at tr
  simp only [one_smul,one_pow,inv_one,one_mul] at tr
  rw [←tr]
  apply setIntegral_congr_fun measurableSet_closedBall
  intro z _
  dsimp only [Z,V,W,smul_eq_mul]
  rw [add_sub_cancel_left]
  ring

#print axioms true_positive_newton_charge
end KiwiLean.S0003
