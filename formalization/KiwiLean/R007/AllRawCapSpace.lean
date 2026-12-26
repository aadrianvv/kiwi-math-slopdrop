import KiwiLean.R007.RawIntervalCap
import KiwiLean.R007.WhiteCutSupport
import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm
import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
/-! Full observability, including cells abutting either end. Every L² source
supported on a cap is in the closed span of its position stencils. Indeed a
source orthogonal to the stencils integrates to zero on every strictly
interior interval, hence vanishes there by Lebesgue differentiation. This
removes any smoothness or compact-interior assumption on the actual noise
observations used for microscopic and macroscopic marks. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.Gaussian
open Set ProbabilityTheory MeasureTheory Filter Real
open scoped ENNReal RealInnerProductSpace Topology

theorem cap_orthogonal_vanishes {a b:ℝ}{v:Driving}
    (hv:v∈((Submodule.span ℝ (compactCells a b)).topologicalClosure)ᗮ):
    ∀ᵐx ∂volume,x∈Ioo a b→v x=0:=by
  have int {c d:ℝ}(hc:a<c)(hd:d<b):
      (∫y in Icc c d,v y)=0:=by
    have H:=((Submodule.span ℝ (compactCells a b)).topologicalClosure.mem_orthogonal v).mp hv
      (capIndicator c d) (actual_interval_in_position_span hc hd)
    exact (L2.inner_indicatorConstLp_one measurableSet_Icc isCompact_Icc.measure_lt_top.ne v).symm.trans H
  have D:LocallyIntegrable (v:ℝ→ℝ) volume:=(Lp.memLp v).locallyIntegrable (by norm_num)
  filter_upwards [_root_.LocallyIntegrable.ae_hasDerivAt_integral D] with x H hx
  have near:(fun z=>∫y in x..z,v y)=ᶠ[𝓝 x] fun _=>0:=by
    filter_upwards [Ioo_mem_nhds hx.1 hx.2] with z hz
    rcases le_total x z with h|h
    · rw [intervalIntegral.integral_of_le h,←integral_Icc_eq_integral_Ioc,int hx.1 hz.2]
    · rw [intervalIntegral.integral_symm,intervalIntegral.integral_of_le h,←integral_Icc_eq_integral_Ioc,int hz.1 hx.2,neg_zero]
  exact (H x).unique ((hasDerivAt_const x (0:ℝ)).congr_of_eventuallyEq near)

theorem supported_raw_in_cap_span {a b:ℝ}{u:Driving} (hu:sheetSupported (Ioc a b) u):
    u∈(Submodule.span ℝ (compactCells a b)).topologicalClosure:=by
  let K:Submodule ℝ Driving:=(Submodule.span ℝ (compactCells a b)).topologicalClosure
  change u∈K
  have Kclosed:IsClosed (K:Set Driving):=Submodule.isClosed_topologicalClosure _
  have twice:Kᗮᗮ=K:=K.orthogonal_orthogonal_eq_closure.trans Kclosed.submodule_topologicalClosure_eq
  rw [←twice]
  apply (Kᗮ.mem_orthogonal u).2
  intro v hv
  have no:∀ᵐx:ℝ ∂volume,x≠b:=by simp [ae_iff]
  rw [L2.inner_def]
  apply integral_eq_zero_of_ae
  filter_upwards [hu,cap_orthogonal_vanishes hv,no] with x su sv ne
  rw [Real.inner_apply]
  by_cases hx:x∈Ioc a b
  · rw [sv ⟨hx.1,lt_of_le_of_ne hx.2 ne⟩];simp
  · rw [su hx];simp
#print axioms cap_orthogonal_vanishes
#print axioms supported_raw_in_cap_span
end KiwiLean.R007.Gaussian
