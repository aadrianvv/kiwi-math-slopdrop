import KiwiLean.S0003.BallGeodesicChart
import KiwiLean.S0003.GenuinePhysicalChartRead
import KiwiLean.S0003.RiemannianVolumePatch
/-! Genuine physical cluster obstacle tested in Riemannian charts. The
centers and their distances are points and intrinsic distances on the
original manifold; covariance costs and the Gram determinant are read
from the actual derivative of each inverse chart, not supplied Jacobian
prices. Only intergroup inner collars have to be disjoint; finite outer
overlap and the logarithmic separation cost remain explicit. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.S0003
open Bundle Set Metric MeasureTheory Manifold
open scoped Bundle ENNReal NNReal Manifold ContDiff Topology BigOperators
attribute [local instance] normedAddCommGroupTangentSpaceVectorSpace normedSpaceTangentSpaceVectorSpace
variable {E H M ι:Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [Nontrivial E] [MeasurableSpace E] [BorelSpace E] [TopologicalSpace H] {I:ModelWithCorners ℝ E H}
    [PseudoMetricSpace M] [ChartedSpace H M] [MeasurableSpace M] [BorelSpace M]
    [RiemannianBundle (fun (x:M)=>TangentSpace I x)] [IsManifold I 1 M] [IsRiemannianManifold I M]
    [Fintype ι]

set_option backward.isDefEq.respectTransparency false in
theorem physical_cluster_chart_floor (ν:Measure M) (vol:HasRiemannianChartVolume I ν)
    (β:ℕ) (bp:0<β) (d:Module.finrank ℝ E=β+2) (f:M→ℝ) (df:ContMDiff I 𝓘(ℝ,ℝ) 1 f)
    (ei:Integrable (fun p=>‖mvfderiv I f p‖^2) ν) (fi:Integrable (fun p=>(f p)^2) ν)
    {r L R ε P:ℝ} {K H₀:ℝ≥0} (rp:0<r) (kp:0<K) (hp:0<H₀) (l50:50≤L) (ep:0<ε) (e1:ε≤1)
    (ou:2*((r/(K:ℝ))*L)≤R) (poin:(∫p,(f p)^2 ∂ν)≤P*(∫p,‖mvfderiv I f p‖^2 ∂ν))
    (o:ι→M) (a b:ι→E) (U:ι→Set E) (uo:∀i,IsOpen (U i)) (uc:∀i,Convex ℝ (U i))
    (ct:∀i,twoChart (a i) (b i) (2*R)⊆U i) (ut:∀i,U i⊆(extChartAt I (o i)).target)
    (fw:∀i,∀x∈U i,‖mfderivWithin 𝓘(ℝ,E) I (extChartAt I (o i)).symm (range I) x‖₊≤K)
    (bk:∀i,∀x∈U i,‖mfderiv I 𝓘(ℝ,E) (extChartAt I (o i)) ((extChartAt I (o i)).symm x)‖₊≤H₀)
    (sep:∀i j:ι,j≠i→∀p∈({(extChartAt I (o i)).symm (a i),(extChartAt I (o i)).symm (b i)}:Set M),
      ∀q∈({(extChartAt I (o j)).symm (a j),(extChartAt I (o j)).symm (b j)}:Set M),
        2*((K:ℝ)*(2*((r/(K:ℝ))*L)))<dist p q)
    (dom:∀i,∀p∈twinCollar ((extChartAt I (o i)).symm (a i)) ((extChartAt I (o i)).symm (b i)) r,1≤f p):
    let j:ℝ≥0:=(H₀^(Module.finrank ℝ E))⁻¹
    (((r/(K:ℝ))^β*((β:ℝ)*(volume:Measure E).toSphere.real univ)*(1-ε))*
      (∑i,(1+twoBallGain (Module.finrank ℝ E)*min
        (dist ((extChartAt I (o i)).symm (a i)) ((extChartAt I (o i)).symm (b i))/r) 1)))≤
      (((K:ℝ)^2/(j:ℝ))+(Fintype.card ι:ℝ)*((16*50^β/(ε*L^β))*((K:ℝ)^2/(j:ℝ))+
       ((4*2^(β+2)*(β:ℝ)*50^β*(r/(K:ℝ))^β)/(ε*R^(β+2)))*(P/(j:ℝ))))*(∫p,‖mvfderiv I f p‖^2 ∂ν):=by
  classical
  intro j
  let C:=fun i=>twoChart (a i) (b i) (2*R)
  have cp:∀i,IsCompact (C i):=fun i=>(isCompact_closedBall _ _).union (isCompact_closedBall _ _)
  choose Φ B meas smooth same lips val der push using
    (fun i=>true_local_riemannian_chart (o i) (cp i) (ct i) (uo i) (uc i) (ut i) f df (fw i))
  have rr:0≤2*R:=by
    have :=(mul_nonneg (by norm_num : (0:ℝ)≤2) (mul_nonneg (div_nonneg rp.le K.coe_nonneg) (by linarith : 0≤L))).trans ou
    linarith
  have xa (i:ι):Φ i (a i)=(extChartAt I (o i)).symm (a i):=same i (Or.inl (mem_closedBall_self rr))
  have xb (i:ι):Φ i (b i)=(extChartAt I (o i)).symm (b i):=same i (Or.inr (mem_closedBall_self rr))
  have ch (i:ι):((volume.restrict (C i)).withDensity (chartGramDensity I (o i))).map (Φ i)≤ν:=by
    rw [push i volume (chartGramDensity I (o i)),vol (o i) (C i) (cp i) ((ct i).trans (ut i))]
    exact Measure.restrict_le_self
  have low (i:ι) (x:E) (hx:x∈C i):(j:ℝ≥0∞)≤chartGramDensity I (o i) x:=
    (true_chart_density_window (o i) x (ut i (ct i hx)) hp (fw i x (ct i hx)) (bk i x (ct i hx))).1
  have Q:=actual_geodesic_target_energy ν Finset.univ (volume:Measure E) β bp d f
    (fun p=>‖mvfderiv I f p‖^2) (fun _=>sq_nonneg _) ei fi a b Φ (fun i _=>meas i) B
    (fun i _=>smooth i) (fun i=>chartGramDensity I (o i)) j (inv_pos.mpr (pow_pos hp _)) rp
    (show (0:ℝ)<K from kp) l50 ep e1 ou (sq_nonneg (K:ℝ)) poin
    (fun i _ k _ nk=>by simpa only [xa,xb] using sep i k nk)
    (fun i _=>by simpa only [xa,xb] using dom i)
    (fun i _ x hx y hy=>(lips i).dist_le_mul x hx y hy)
    (fun i _=>ch i) (fun i _=>low i) (fun i _ x hx=>val i hx) (fun i _=>der i)
  simpa only [xa,xb,Finset.card_univ] using Q

#print axioms physical_cluster_chart_floor
end KiwiLean.S0003

