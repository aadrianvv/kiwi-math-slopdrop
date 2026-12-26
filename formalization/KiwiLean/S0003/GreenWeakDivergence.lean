import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.MeasureTheory.Function.LocallyIntegrable
/-! Genuine coordinate weak divergence. The flux arrays may have arbitrary
growth; only the smooth test is compactly supported. In particular Jgⁱʲ∂ⱼu
can be tested without inventing a globally integrable fundamental solution. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.S0003
open MeasureTheory Set Function
open scoped BigOperators Topology
variable {H:Type*} [NormedAddCommGroup H] [NormedSpace ℝ H] [FiniteDimensional ℝ H]
  [MeasurableSpace H] [BorelSpace H]

theorem smooth_test_ibp (μ:Measure H) [μ.IsAddHaarMeasure] {ψ A:H→ℝ}
    (sa:ContDiff ℝ 1 A) (sψ:ContDiff ℝ 1 ψ) (hc:HasCompactSupport ψ) (v:H):
    (∫x, fderiv ℝ ψ x v * A x ∂μ)= -(∫x, ψ x * fderiv ℝ A x v ∂μ):=by
  let da:=fun x:H=>fderiv ℝ A x v
  let dψ:=fun x:H=>fderiv ℝ ψ x v
  have ac:Continuous da:=(sa.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have pc:Continuous dψ:=(sψ.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have pd:HasCompactSupport dψ:=hc.fderiv_apply ℝ v
  have hr:=integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (μ:=μ) (v:=v) (f:=ψ) (g:=A)
    ((pc.mul sa.continuous).integrable_of_hasCompactSupport pd.mul_right)
    ((sψ.continuous.mul ac).integrable_of_hasCompactSupport hc.mul_right)
    ((sψ.continuous.mul sa.continuous).integrable_of_hasCompactSupport hc.mul_right)
    (fun x _=>sψ.differentiable one_ne_zero x) (fun x _=>sa.differentiable one_ne_zero x)
  simpa only [neg_neg] using congrArg Neg.neg hr.symm

theorem smooth_flux_weak_divergence {ι:Type*} [Fintype ι]
    (μ:Measure H) [μ.IsAddHaarMeasure] (v:ι→H) (A:ι→H→ℝ)
    (sa:∀i,ContDiff ℝ 1 (A i)) (ψ:H→ℝ) (sψ:ContDiff ℝ 1 ψ) (hc:HasCompactSupport ψ):
    (∫x, fderiv ℝ ψ x (∑i,A i x • v i) ∂μ)
      = -(∫x, ψ x * ∑i,fderiv ℝ (A i) x (v i) ∂μ):=by
  classical
  have left (i:ι):Integrable (fun x:H=>fderiv ℝ ψ x (v i)*A i x) μ:=
    (((sψ.continuous_fderiv one_ne_zero).clm_apply continuous_const).mul (sa i).continuous).integrable_of_hasCompactSupport
      (hc.fderiv_apply ℝ (v i)).mul_right
  have right (i:ι):Integrable (fun x:H=>ψ x*fderiv ℝ (A i) x (v i)) μ:=
    (sψ.continuous.mul (((sa i).continuous_fderiv one_ne_zero).clm_apply continuous_const)).integrable_of_hasCompactSupport hc.mul_right
  have p (x:H):fderiv ℝ ψ x (∑i,A i x • v i)=∑i,fderiv ℝ ψ x (v i)*A i x:=by
    simp only [map_sum,map_smul,smul_eq_mul,mul_comm (A _ _)]
  simp_rw [p,Finset.mul_sum]
  rw [integral_finsetSum _ (fun i _=>left i),integral_finsetSum _ (fun i _=>right i)]
  simp_rw [smooth_test_ibp μ (sa _) sψ hc,Finset.sum_neg_distrib]

#print axioms smooth_test_ibp
#print axioms smooth_flux_weak_divergence
end KiwiLean.S0003

