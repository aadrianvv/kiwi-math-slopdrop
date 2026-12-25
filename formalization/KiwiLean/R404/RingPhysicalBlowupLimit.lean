import KiwiLean.R404.RingPhysicalBlowupLocal
/-! # Full convergence of the rescaled filled physical digitizations
For any bounded connected filled continuum with buffered exterior access, every
open neighborhood contains ALL sufficiently fine digitizations; the converse
inclusion holds exactly already at every mesh. The radii need not be integer. -/
noncomputable section
namespace KiwiLean.R398.Arm.Transform.Stop.Peel
open Set Filter Metric Complex KiwiLean.R404.Triangular
theorem physical_replicas_converge {E:Set ℂ} (conn:IsPreconnected E) (orig:(0:ℂ)∈E)
    {B:ℝ} (bound:∀z∈E,‖z‖≤B) (out:PositiveExteriorEscape E)
    {U:Set ℂ} (op:IsOpen U) (cover:E⊆U) :
    ∀ᶠ c:ℝ in atTop,Domain (physicalBlowup c E) ∧ E⊆normalizedPhysicalBlowup c E ∧
      normalizedPhysicalBlowup c E⊆U := by
  classical
  have bp:0≤B:=by simpa only [norm_zero] using bound 0 orig
  let T:=closedBall (0:ℂ) (B+2)∩Uᶜ
  have comp:IsCompact T:=(isCompact_closedBall (0:ℂ) _).inter_right op.isClosed_compl
  have loc:∀z:T,∃t:ℝ,0<t ∧ ∀ᶠ c:ℝ in atTop,
      Disjoint (ball z.val t) (normalizedPhysicalBlowup c E) :=fun z=>
    blowup_exterior_neighborhood bp bound out (fun he=>z.property.2 (cover he))
  choose t pos discard using loc
  have covers:T⊆⋃z:T,ball z.val (t z):=fun z hz=>mem_iUnion.mpr ⟨⟨z,hz⟩,mem_ball_self (pos _)⟩
  obtain ⟨F,sub⟩:=comp.elim_finite_subcover _ (fun _=>isOpen_ball) covers
  have allgood:= (eventually_all_finset F).mpr fun z _=>discard z
  filter_upwards [allgood,eventually_ge_atTop (1:ℝ)] with c good large
  have cp:0<c:=by linarith only [large]
  obtain ⟨dom,includes,inside⟩:=physical_blowup_domain conn orig bound cp
  refine ⟨dom,fun z hz=>includes ⟨_,hz,rfl⟩,?_⟩
  intro z hz
  by_contra outside
  obtain ⟨x,hx,tilez⟩:=mem_union.mp hz
  have d:=dist_triangle ((c:ℂ)*z) (center x) 0
  rw [dist_zero_right,dist_zero_right,dilate_norm c cp.le,center_norm] at d
  have scale:c*‖z‖≤c*B+2:=by linarith only [d,tile_bound tilez,show euclideanRadius x≤c*B+1 from inside hx]
  have sz:‖z‖≤B+2:=by
    apply (mul_le_mul_iff_right₀ cp).mp
    linarith only [scale,large]
  have tz:z∈T:=⟨mem_closedBall_zero_iff.mpr sz,outside⟩
  obtain ⟨y,hy⟩:=mem_iUnion.mp (sub tz)
  obtain ⟨yf,yz⟩:=mem_iUnion.mp hy
  exact disjoint_left.mp (good y yf) yz hz
#print axioms physical_replicas_converge
end KiwiLean.R398.Arm.Transform.Stop.Peel
