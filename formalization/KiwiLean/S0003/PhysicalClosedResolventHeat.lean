import KiwiLean.S0003.QuadraticProximalResolvent
import KiwiLean.S0003.ResolventDiagonalHeat
/-! Honest heat on the L²-closure of the genuine variational domain.
The ambient resolvent has a kernel, but its actual restriction has none;
every nonzero eigenspace therefore evolves at its physical μ⁻¹−1 rate. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.S0003.ActualShiftedResolvent
open Set Function ContinuousLinearMap
open scoped NNReal RealInnerProductSpace
variable {H:Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  {K:Submodule ℝ H} {Q:NonnegativeQuadraticEnergy K}
local instance completePhysicalClosure : CompleteSpace K.topologicalClosure :=
  K.isClosed_topologicalClosure.completeSpace_coe

def closedR (S:ActualShiftedResolvent Q) : K.topologicalClosure →L[ℝ] K.topologicalClosure :=
  S.R.restrict (fun f _=>K.le_topologicalClosure (S.range_mem f))

omit [CompleteSpace H] in
theorem closedR_compact (S:ActualShiftedResolvent Q):IsCompactOperator S.closedR :=
  IsCompactOperator.restrict (f:=S.R.toLinearMap) S.compact (V:=K.topologicalClosure)
    (fun f _=>K.le_topologicalClosure (S.range_mem f)) K.isClosed_topologicalClosure

theorem closedR_selfadjoint (S:ActualShiftedResolvent Q):IsSelfAdjoint S.closedR :=
  ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mpr (fun f g=>S.symmetric f g)

omit [CompleteSpace H] in
theorem closedR_injective (S:ActualShiftedResolvent Q):Injective S.closedR:=by
  apply LinearMap.ker_eq_bot.mp
  apply le_antisymm _ bot_le
  intro f hf
  have z:S.R (f:H)=0:=congrArg (fun w:K.topologicalClosure=>(w:H)) (show S.closedR f=0 from hf)
  have ortho:(f:H)∈Kᗮ:=(Submodule.mem_orthogonal' K _).mpr (fun v hv=>(S.kernel _).1 z ⟨v,hv⟩)
  rw [←K.orthogonal_closure] at ortho
  have eq:(f:H)=0:=inner_self_eq_zero.mp ((Submodule.mem_orthogonal' K.topologicalClosure _).1 ortho _ f.property)
  exact Subtype.ext eq

omit [CompleteSpace H] in
theorem closedR_contract (S:ActualShiftedResolvent Q): ‖S.closedR‖≤1:=by
  apply S.closedR.opNorm_le_bound zero_le_one
  intro f
  change ‖S.R (f:H)‖≤1*‖(f:H)‖
  exact (S.R.le_opNorm _).trans (mul_le_mul_of_nonneg_right S.contraction (norm_nonneg _))

def physicalHeat (S:ActualShiftedResolvent Q) (t:ℝ≥0) (f:K.topologicalClosure) : K.topologicalClosure:=
  resolventHeat S.closedR S.closedR_compact S.closedR_selfadjoint t f

theorem physical_heat_semigroup (S:ActualShiftedResolvent Q) (t s:ℝ≥0) (f:K.topologicalClosure):
    S.physicalHeat 0 f=f ∧ S.physicalHeat (t+s) f=S.physicalHeat t (S.physicalHeat s f) ∧
    ‖S.physicalHeat t f‖≤‖f‖:=⟨resolventHeat_zero _ _ _ _,resolventHeat_add _ _ _ _ _ _,
      resolventHeat_contract _ _ _ _ _⟩

theorem physical_heat_true_eigenspace (S:ActualShiftedResolvent Q) (t:ℝ≥0) (m:ℝ)
    (f:resolventEigenspace S.closedR m):
    S.physicalHeat t (f:K.topologicalClosure)=Real.exp (-(m⁻¹-1)*(t:ℝ)) • (f:K.topologicalClosure):=by
  apply resolventHeat_eigen _ _ _ S.closedR_injective _ S.closedR_contract t m f
  intro x
  change 0 ≤ ⟪(x:H),S.R (x:H)⟫
  simpa only [real_inner_comm (S.R (x:H)) (x:H)] using S.positive (x:H)

#print axioms closedR_compact
#print axioms closedR_injective
#print axioms physical_heat_semigroup
#print axioms physical_heat_true_eigenspace
end KiwiLean.S0003.ActualShiftedResolvent

