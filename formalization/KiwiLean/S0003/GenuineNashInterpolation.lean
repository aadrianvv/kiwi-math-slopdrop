import KiwiLean.S0003.GenuineNashChartMesh
import KiwiLean.S0003.FiniteNashCells
/-! Genuine finite-scale Nash inequality on the original manifold. All
constants are independent of the test function and of the mesh radius. -/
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

theorem finite_positive_safety {ι:Type*} [Fintype ι] (r:ι→ℝ) (rp:∀i,0<r i) :
    ∃R:ℝ,0<R ∧ ∀i,R≤r i:=by
  classical
  let t:ℝ:=∑i,(r i)⁻¹
  have tn:0≤t:=Finset.sum_nonneg fun i _=>inv_nonneg.mpr (rp i).le
  refine ⟨1/(1+t),div_pos zero_lt_one (by linarith),?_⟩
  intro i
  have qa:(r i)⁻¹≤t:=Finset.single_le_sum (f:=fun i:ι=>(r i)⁻¹)
    (fun j _=>inv_nonneg.mpr (rp j).le) (Finset.mem_univ _)
  rw [div_le_iff₀ (by linarith:0<1+t)]
  have t1:=mul_le_mul_of_nonneg_left qa (rp i).le
  rw [mul_inv_cancel₀ (rp i).ne'] at t1
  nlinarith [rp i]

set_option backward.isDefEq.respectTransparency false in
theorem true_smooth_scale_nash (ν:Measure M) [IsFiniteMeasure ν] (vol:HasRiemannianChartVolume I ν):
    ∃R K C:ℝ,0<R ∧ 0≤K ∧ 0≤C ∧ ∀τ:ℝ,0<τ→τ<R→∀(f h:M→ℝ),
    MemLp f 2 ν → ContMDiff I 𝓘(ℝ,ℝ) 1 f → Integrable h ν → (∀p,‖mvfderiv I f p‖^2≤h p) →
    (∫x,(f x)^2 ∂ν)≤K*τ^2*(∫p,h p ∂ν)+C/(τ^Module.finrank ℝ E)*(∫x,|f x| ∂ν)^2 := by
  classical
  choose B nh r P c rp pn cp single using true_nash_chart_mesh ν vol
  obtain ⟨O,covers⟩:=isCompact_univ.elim_finite_subcover (fun o:M=>interior (B o)) (fun _=>isOpen_interior)
    (fun p _=>mem_iUnion.mpr ⟨p,mem_interior_iff_mem_nhds.mpr (nh p)⟩)
  obtain ⟨R,Rp,Rle⟩:=finite_positive_safety (fun i:O=>r i.val) (fun i=>rp _)
  obtain ⟨v,vp,vle⟩:=finite_positive_safety (fun i:O=>c i.val) (fun i=>cp _)
  let d:=Module.finrank ℝ E
  let k:=3^d
  let N:=Fintype.card O*k
  let Q:=∑i:O,P i.val
  have Qp:0≤Q:=Finset.sum_nonneg fun i _=>pn i.val
  have pl (i:O):P i.val≤Q:=Finset.single_le_sum (f:=fun i:O=>P i.val) (fun j _=>pn j.val) (Finset.mem_univ _)
  refine ⟨R,Q*N,(N:ℝ)/v,Rp,mul_nonneg Qp (Nat.cast_nonneg _),div_nonneg (Nat.cast_nonneg _) vp.le,?_⟩
  intro τ tp tr f h fp df hi maj
  have hn:∀x,0≤h x:=fun x=>(sq_nonneg _).trans (maj x)
  choose A U cv cmp mass mult est using (fun i:O=>single i.val τ tp (tr.trans_le (Rle i)))
  let J:Type _:=Σi:O,↥(A i)
  let _:Fintype J:=inferInstanceAs (Fintype (Σi:O,↥(A i)))
  let D:J→Set M:=fun j=>U j.1 j.2.val
  have cover (x:M):∃j∈(Finset.univ:Finset J),x∈D j:=by
    obtain ⟨o,oh,xo⟩:=mem_iUnion₂.mp (covers (mem_univ x))
    let i:O:=⟨o,oh⟩
    obtain ⟨a,ah,xa⟩:=mem_iUnion₂.mp (cv i (interior_subset xo))
    exact ⟨⟨i,⟨a,ah⟩⟩,Finset.mem_univ _,xa⟩
  have price (x:M):(Finset.univ.filter (fun j:J=>x∈D j)).card≤N:=by
    calc
      _ = ∑j:J,if x∈D j then 1 else 0 := (Finset.sum_boole _ _).symm
      _ = ∑i:O,(A i|>.filter fun a=>x∈U i a).card := by
        rw [Fintype.sum_sigma]
        apply Finset.sum_congr rfl
        intro i _
        rw [Finset.univ_eq_attach,Finset.sum_attach (A i) (fun a=>if x∈U i a then 1 else 0),Finset.sum_boole]
        simp only [Nat.cast_id]
      _ ≤ ∑_i:O,k := Finset.sum_le_sum (fun i _=>mult i x)
      _ = N := by simp [N]
  have wide (j:J):v*τ^d≤ν.real (D j):=(mul_le_mul_of_nonneg_right (vle j.1) (pow_nonneg tp.le _)).trans
    (mass j.1 j.2.val j.2.property)
  have fit (j:J):∃m:ℝ,(∫x in D j,(f x-m)^2 ∂ν)≤Q*τ^2*(∫x in D j,h x ∂ν):=by
    obtain ⟨m,le⟩:=est j.1 f h df hi maj j.2.val j.2.property
    exact ⟨m,le.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (pl j.1) (sq_nonneg _)) (integral_nonneg hn))⟩
  have nash:=finite_cells_nash ν (Finset.univ:Finset J) D (fun j _=>(cmp j.1 j.2.val j.2.property).measurableSet)
    cover N price (v*τ^d) (mul_pos vp (pow_pos tp _)) (fun j _=>wide j) f h fp hi hn
    (mul_nonneg Qp (sq_nonneg _)) (fun j _=>fit j)
  calc
    _ ≤ _ := nash
    _ = _ := by dsimp only [d];ring

#print axioms true_smooth_scale_nash
end KiwiLean.S0003

