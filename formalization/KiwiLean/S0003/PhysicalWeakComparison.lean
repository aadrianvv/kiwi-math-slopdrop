import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Measure.OpenPos
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.Analysis.Calculus.Deriv.Slope
/-! Genuine weak comparison on a compact physical coordinate domain.
Testing with the smooth nonnegative exp(-1/(f-t)) cutoff, rather than a
nonsmooth positive part, proves the maximum principle for a C¹ solution
and continuous flux. The coefficient need not be symmetric: only the
coercivity in the true derivative direction is used. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.S0003
open Metric MeasureTheory Real Set Filter Function
open scoped ENNReal Topology
variable {H:Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
  [MeasurableSpace H] [BorelSpace H]

set_option backward.isDefEq.respectTransparency false in
theorem physical_weak_maximum (μ:Measure H) [μ.IsAddHaarMeasure]
    (K:Set H) (kc:IsCompact K) (f:H→ℝ) (cf:ContDiff ℝ 1 f) (X:H→H) (cx:Continuous X)
    {c:ℝ} (cp:0<c) (ell:∀x∈K,c*‖fderiv ℝ f x‖^2≤fderiv ℝ f x (X x))
    (p:H) (base:f p≤0) (out:∀x,x∉interior K→f x≤0)
    (weak:∀ψ:H→ℝ,ContDiff ℝ 1 ψ→tsupport ψ⊆interior K→(∀x,0≤ψ x)→
        (∫x in K,fderiv ℝ ψ x (X x) ∂μ)≤0):
    ∀x, f x≤0:=by
  intro y
  by_contra! h
  let t:=f y/2
  have tp:0<t:=half_pos h
  let ψ:=fun x:H=>expNegInvGlue (f x-t)
  have ss:ContDiff ℝ 1 ψ:=(expNegInvGlue.contDiff).comp (cf.sub contDiff_const)
  have sup:tsupport ψ⊆interior K:=by
    have le:tsupport ψ⊆{x|t≤f x}:=by
      apply closure_minimal _ (isClosed_le continuous_const cf.continuous)
      intro x hx
      change t≤f x
      by_contra! lt
      exact hx (expNegInvGlue.zero_of_nonpos (sub_nonpos.mpr lt.le))
    intro x hx
    by_contra z
    exact (not_lt.mpr (out x z)) (tp.trans_le (le hx))
  let k:=fun x:H=>deriv expNegInvGlue (f x-t)
  have kn (x:H):0≤k x:=expNegInvGlue.monotone.deriv_nonneg
  have derivative (x:H):fderiv ℝ ψ x=k x • fderiv ℝ f x:=by
    have v:HasFDerivAt (fun z:H=>f z-t) (fderiv ℝ f x) x:=(cf.differentiable one_ne_zero x).hasFDerivAt.sub_const _
    exact (((expNegInvGlue.contDiff (n:=1)).differentiable one_ne_zero (f x-t)).hasDerivAt.comp_hasFDerivAt x v).fderiv
  let W:=fun x:H=>fderiv ℝ ψ x (X x)
  have wc:Continuous W:=(ss.continuous_fderiv one_ne_zero).clm_apply cx
  have nonneg (x:H) (hx:x∈K):0≤W x:=by
    change 0≤fderiv ℝ ψ x (X x)
    rw [derivative]
    exact mul_nonneg (kn x) ((mul_nonneg cp.le (sq_nonneg _)).trans (ell x hx))
  have ge:0≤ᵐ[μ.restrict K] W:=ae_restrict_of_forall_mem kc.measurableSet nonneg
  have price:(∫x in K,W x ∂μ)=0:=le_antisymm (weak ψ ss sup (fun x=>expNegInvGlue.nonneg _))
    (integral_nonneg_of_ae ge)
  have obs:W=ᵐ[μ.restrict K] 0:=(integral_eq_zero_iff_of_nonneg_ae ge
    (wc.continuousOn.integrableOn_compact kc)).mp price
  have aed:fderiv ℝ ψ=ᵐ[μ] 0:=by
    filter_upwards [(ae_restrict_iff' kc.measurableSet).mp obs] with x hx
    by_cases inK:x∈K
    · have eq:k x*(fderiv ℝ f x (X x))=0:=by
        have v:=hx inK
        change fderiv ℝ ψ x (X x)=0 at v
        rwa [derivative,smul_apply,smul_eq_mul] at v
      rw [derivative]
      obtain z|z:=mul_eq_zero.mp eq
      · simp [z]
      · have d0:fderiv ℝ f x=0:=by
          by_contra nd
          have high:0<c*‖fderiv ℝ f x‖^2:=mul_pos cp (sq_pos_of_pos (norm_pos_iff.mpr nd))
          exact (lt_irrefl (0:ℝ)) ((high.trans_le (ell x inK)).trans_eq z)
        simp [d0]
    · exact fderiv_of_notMem_tsupport ℝ (fun m=>inK (interior_subset (sup m)))
  have all:fderiv ℝ ψ=0:=Measure.eq_of_ae_eq aed (ss.continuous_fderiv one_ne_zero) continuous_const
  have same:=is_const_of_fderiv_eq_zero (ss.differentiable one_ne_zero) (fun x=>congrFun all x) y p
  have pz:ψ p=0:=expNegInvGlue.zero_of_nonpos (by linarith)
  have yp:0<ψ y:=expNegInvGlue.pos_of_pos (by dsimp only [t];linarith)
  exact yp.ne' (same.trans pz)

set_option backward.isDefEq.respectTransparency false in
theorem physical_weak_comparison (μ:Measure H) [μ.IsAddHaarMeasure] (K:Set H)
    (kc:IsCompact K) (u v:H→ℝ) (su:ContDiff ℝ 1 u) (sv:ContDiff ℝ 1 v)
    (U V:H→H) (cu:Continuous U) (cv:Continuous V) {c:ℝ} (cp:0<c)
    (ell:∀x∈K,c*‖fderiv ℝ (u-v) x‖^2≤fderiv ℝ (u-v) x (U x-V x))
    (p:H) (base:u p≤v p) (out:∀x,x∉interior K→u x≤v x)
    (weak:∀ψ:H→ℝ,ContDiff ℝ 1 ψ→tsupport ψ⊆interior K→(∀x,0≤ψ x)→
        (∫x in K,fderiv ℝ ψ x (U x) ∂μ)≤∫x in K,fderiv ℝ ψ x (V x) ∂μ):
    ∀x,u x≤v x:=by
  have cmp:=physical_weak_maximum μ K kc (u-v) (su.sub sv) (U-V) (cu.sub cv)
    cp ell p (sub_nonpos.mpr base) (fun x hx=>sub_nonpos.mpr (out x hx))
  have raw:∀x,(u-v) x≤0:=by
    apply cmp
    intro ψ sψ hs nn
    have d:=sψ.continuous_fderiv one_ne_zero
    have a:IntegrableOn (fun x=>fderiv ℝ ψ x (U x)) K μ:=(d.clm_apply cu).continuousOn.integrableOn_compact kc
    have b:IntegrableOn (fun x=>fderiv ℝ ψ x (V x)) K μ:=(d.clm_apply cv).continuousOn.integrableOn_compact kc
    simp only [Pi.sub_apply,map_sub,integral_sub a b,sub_nonpos]
    exact weak ψ sψ hs nn
  exact fun x=>sub_nonpos.mp (raw x)

#print axioms physical_weak_comparison

#print axioms physical_weak_maximum
end KiwiLean.S0003
