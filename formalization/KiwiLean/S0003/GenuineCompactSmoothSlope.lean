import KiwiLean.S0003.RiemannianTrialEnergy
import KiwiLean.S0003.RiemannianCoreSelection
import KiwiLean.S0003.LocalChartCutoff
/-! Genuine boundedness of the Riemannian gradient of a fixed smooth
observable on a compact manifold. We use both the actual forward chart
differential and an honest compact chart cutoff, not an assumed global
Lipschitz or gradient-bound axiom. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.S0003
open Bundle Set Filter Metric MeasureTheory Manifold
open scoped ENNReal NNReal Manifold ContDiff Topology
attribute [local instance] normedAddCommGroupTangentSpaceVectorSpace normedSpaceTangentSpaceVectorSpace
variable {E H M:Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace H] (I:ModelWithCorners ℝ E H)
    [I.Boundaryless] [MetricSpace M] [ChartedSpace H M]
    [RiemannianBundle (fun (x:M)=>TangentSpace I x)] [IsManifold I 1 M]
    [IsContinuousRiemannianBundle E (fun (x:M)=>TangentSpace I x)]

set_option backward.isDefEq.respectTransparency false in
theorem true_local_smooth_slope (f:M→ℝ) (sm:ContMDiff I 𝓘(ℝ,ℝ) 1 f) (o:M):
    ∃ (V:Set M) (b:ℝ),IsOpen V ∧ o∈V ∧ 0≤b ∧ ∀p∈V,‖mvfderiv I f p‖^2≤b := by
  let e:=extChartAt I o
  obtain ⟨R,K,L,rp,_,_,Ue,_,der,_,around⟩:=bounded_physical_chart_core (I:=I) o
  let C:=closedBall (e o) R
  let U:=ball (e o) (2*R)
  have incl:C⊆U:=closedBall_subset_ball (by linarith)
  have cp:IsCompact C:=isCompact_closedBall _ _
  have fc:ContDiffOn ℝ 1 (f∘e.symm) U:=contMDiffOn_iff_contDiffOn.mp
    (sm.comp_contMDiffOn ((contMDiffOn_extChartAt_symm o).mono Ue))
  obtain ⟨F,ss,read⟩:=local_chart_derivative_read cp isOpen_ball incl (f∘e.symm) fc
  obtain ⟨N,up⟩:=cp.bddAbove_image (ss.continuous_fderiv one_ne_zero).norm.continuousOn
  let V:=interior (e.symm '' C)
  have agree (p:M) (hp:p∈e.symm '' C):f p=chartTrial I o F p:=by
    obtain ⟨y,hy,rfl⟩:=hp
    rw [chartTrial_exact o F (Ue (incl hy))]
    exact (read y hy).1.symm
  refine ⟨V,(L:ℝ)^2*(max 0 N)^2,isOpen_interior,mem_interior_iff_mem_nhds.mpr around,
    mul_nonneg (sq_nonneg _) (sq_nonneg _),?_⟩
  intro p hp
  have eqv:f=ᶠ[𝓝 p] chartTrial I o F:=by
    filter_upwards [isOpen_interior.mem_nhds hp] with z hz
    exact agree z (interior_subset hz)
  rw [trial_mvfderiv_congr eqv]
  obtain ⟨y,hy,rfl⟩:=interior_subset hp
  have yt:=Ue (incl hy)
  have Llim:‖mfderiv I 𝓘(ℝ,E) e (e.symm y)‖≤(L:ℝ):=by exact_mod_cast der y (incl hy)
  have low:=trial_chart_gradient (I:=I) o ss (e.map_target yt) L.coe_nonneg Llim
  rw [e.right_inv yt] at low
  exact low.trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (norm_nonneg _) ((up ⟨y,hy,rfl⟩).trans (le_max_right _ _)) 2) (sq_nonneg _))

theorem true_global_smooth_slope [CompactSpace M] (f:M→ℝ) (sm:ContMDiff I 𝓘(ℝ,ℝ) 1 f) :
    ∃b:ℝ,0≤b ∧ ∀p:M,‖mvfderiv I f p‖^2≤b := by
  classical
  choose V b op own nn bound using true_local_smooth_slope I f sm
  obtain ⟨S,cover⟩:=isCompact_univ.elim_finite_subcover V op
    (fun p _=>mem_iUnion.mpr ⟨p,own p⟩)
  refine ⟨∑i∈S,b i,Finset.sum_nonneg (fun i _=>nn i),?_⟩
  intro p
  obtain ⟨i,hi,mem⟩:=mem_iUnion₂.mp (cover (mem_univ p))
  exact (bound i p mem).trans (Finset.single_le_sum (fun j _=>nn j) hi)

#print axioms true_local_smooth_slope
#print axioms true_global_smooth_slope
end KiwiLean.S0003
