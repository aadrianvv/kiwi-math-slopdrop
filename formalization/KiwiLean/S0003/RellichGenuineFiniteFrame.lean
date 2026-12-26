import KiwiLean.S0003.RellichGenuineChartNet
import KiwiLean.S0003.RellichCellAssembly
import KiwiLean.S0003.RellichOverlapEnergy
/-! Genuine finite-rank L² approximation of the whole smooth energy epigraph
on a compact Riemannian manifold. There is no assumed finite cover, positive
cell mass or uniform per-cell Poincaré hypothesis. Each approximating space
is fixed before the input function and its majorant are chosen. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.S0003
open Bundle Set Filter Metric MeasureTheory Manifold
open scoped Classical Bundle ENNReal NNReal Manifold ContDiff Topology
attribute [local instance] normedAddCommGroupTangentSpaceVectorSpace normedSpaceTangentSpaceVectorSpace
variable {E H M:Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] [TopologicalSpace H] {I:ModelWithCorners ℝ E H}
    [I.Boundaryless] [MetricSpace M] [ChartedSpace H M] [MeasurableSpace M] [BorelSpace M]
    [RiemannianBundle (fun (x:M)=>TangentSpace I x)] [IsManifold I 1 M] [IsRiemannianManifold I M]
    [IsContinuousRiemannianBundle E (fun (x:M)=>TangentSpace I x)] [CompactSpace M]

set_option backward.isDefEq.respectTransparency false in
theorem true_smooth_finite_rank (ν:Measure M) [IsFiniteMeasure ν] (vol:HasRiemannianChartVolume I ν):
    ∃R K:ℝ,0<R ∧ 0≤K ∧ ∀τ:ℝ,0<τ→τ<R→
      ∃ V:Submodule ℝ (Lp ℝ 2 ν),FiniteDimensional ℝ V ∧
        ∀(f h:M→ℝ) (hf:MemLp f 2 ν), ContMDiff I 𝓘(ℝ,ℝ) 1 f → Integrable h ν →
          (∀p,‖mvfderiv I f p‖^2≤h p) →
          ∃v∈V,‖hf.toLp f-v‖^2≤K*τ^2*(∫p,h p ∂ν):=by
  classical
  choose B nh r P rp pn single using true_chart_rank_mesh ν vol
  obtain ⟨O,covers⟩:=isCompact_univ.elim_finite_subcover (fun o:M=>interior (B o)) (fun _=>isOpen_interior)
    (fun p _=>mem_iUnion.mpr ⟨p,mem_interior_iff_mem_nhds.mpr (nh p)⟩)
  let t:ℝ:=∑i:O,(r i.val)⁻¹
  have tn:0≤t:=Finset.sum_nonneg fun i _=>inv_nonneg.mpr (rp i.val).le
  let R:=1/(1+t)
  have R0:0<R:=by dsimp only [R];positivity
  have Rle (i:O):R≤r i.val:=by
    have qa:(r i.val)⁻¹≤t:=Finset.single_le_sum (f:=fun i:O=>(r i.val)⁻¹)
      (fun j _=>inv_nonneg.mpr (rp j.val).le) (Finset.mem_univ _)
    change 1/(1+t)≤r i.val
    rw [div_le_iff₀ (by linarith:0<1+t)]
    have t1:=mul_le_mul_of_nonneg_left qa (rp i.val).le
    rw [mul_inv_cancel₀ (rp i.val).ne'] at t1
    nlinarith [rp i.val]
  let k:ℕ:=3^Module.finrank ℝ E
  let K:ℝ:=(∑i:O,P i.val)*k
  have kn:0≤K:=mul_nonneg (Finset.sum_nonneg fun i _=>pn i.val) (Nat.cast_nonneg _)
  refine ⟨R,K,R0,kn,?_⟩
  intro τ tp tr
  choose A U cv cmp mult est using (fun i:O=>single i.val τ tp (tr.trans_le (Rle i)))
  let J:Type _:=Σi:O,↥(A i)
  let _:Fintype J:=inferInstanceAs (Fintype (Σi:O,↥(A i)))
  let _:LinearOrder J:=LinearOrder.lift' (Fintype.equivFin J) (Fintype.equivFin J).injective
  let D:J→Set M:=fun j=>U j.1 j.2.val
  have cover (x:M):∃j:J,x∈D j:=by
    obtain ⟨o,oh,xo⟩:=mem_iUnion₂.mp (covers (mem_univ x))
    let i:O:=⟨o,oh⟩
    obtain ⟨a,ah,xa⟩:=mem_iUnion₂.mp (cv i (interior_subset xo))
    exact ⟨⟨i,⟨a,ah⟩⟩,xa⟩
  obtain ⟨V,fd,read⟩:=finite_cells_frame ν D (fun j=>(cmp j.1 j.2.val j.2.property).measurableSet) cover
  refine ⟨V,fd,?_⟩
  intro f h hf df hi maj
  have nn (p:M):0≤h p:=(sq_nonneg _).trans (maj p)
  choose m bound using (fun j:J=>est j.1 f h df hi maj j.2.val j.2.property)
  obtain ⟨v,hv,ap⟩:=read f hf m
  refine ⟨v,hv,ap.trans ?_⟩
  calc
    _ ≤ ∑ j:J,P j.1.val*τ^2*(∫p in D j,h p ∂ν):=Finset.sum_le_sum fun j _=>bound j
    _ = ∑ i:O,P i.val*τ^2*(∑a∈A i,∫p in U i a,h p ∂ν):=by
      rw [Fintype.sum_sigma]
      apply Finset.sum_congr rfl
      intro i _
      rw [Finset.mul_sum,Finset.univ_eq_attach]
      exact Finset.sum_attach (A i) (fun y:E=>P i.val*τ^2*(∫p in U i y,h p ∂ν))
    _ ≤ ∑i:O,P i.val*τ^2*((k:ℝ)*(∫p,h p ∂ν)):=by
      apply Finset.sum_le_sum
      intro i _
      exact mul_le_mul_of_nonneg_left (finite_overlap_energy ν (A i) (U i)
        (fun a z=>(cmp i a z).measurableSet) (mult i) h hi nn) (mul_nonneg (pn i.val) (sq_nonneg _))
    _ = _ :=by dsimp only [K];rw [←Finset.sum_mul,←Finset.sum_mul];ring

#print axioms true_smooth_finite_rank
end KiwiLean.S0003
