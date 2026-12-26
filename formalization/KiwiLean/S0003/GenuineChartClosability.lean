import KiwiLean.S0003.GreenWeakDivergence
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Function.LpSpace.Indicator
/-! Genuine Euclidean chart derivative closability. Convergence of smooth
functions to zero and convergence of one original directional derivative
in the real L² space forces its limit to vanish. The proof uses all actual
compact smooth test functions, not a supplied weak-derivative law. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.S0003
open Set Filter MeasureTheory Function
open scoped ENNReal ContDiff Topology RealInnerProductSpace
variable {E:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]

theorem test_l2_read {X:Type*} [MeasurableSpace X] (μ:Measure X) (F:Lp ℝ 2 μ)
    (ψ:X→ℝ) (ψp:MemLp ψ 2 μ):
    inner ℝ F (ψp.toLp ψ)=∫x,ψ x*F x ∂μ:=by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [ψp.coeFn_toLp] with x hx
  rw [hx,Real.inner_apply,mul_comm]

theorem genuine_chart_derivative_closable (μ:Measure E) [μ.IsAddHaarMeasure] (v:E)
    (f:ℕ→E→ℝ) (sf:∀n,ContDiff ℝ 1 (f n)) (fp:∀n,MemLp (f n) 2 μ)
    (dp:∀n,MemLp (fun x=>fderiv ℝ (f n) x v) 2 μ) (H:Lp ℝ 2 μ)
    (fl:Tendsto (fun n=>(fp n).toLp (f n)) atTop (𝓝 0))
    (dL:Tendsto (fun n=>(dp n).toLp (fun x=>fderiv ℝ (f n) x v)) atTop (𝓝 H)):
    H=0:=by
  have ae:∀ᵐx ∂μ,H x=0:=by
    apply ae_eq_zero_of_integral_contDiff_smul_eq_zero ((Lp.memLp H).locallyIntegrable (by norm_num))
    intro ψ smooth compact
    have one:ContDiff ℝ 1 ψ:=smooth.of_le (by simp)
    let dψ:=fun x=>fderiv ℝ ψ x v
    have p:MemLp ψ 2 μ:=smooth.continuous.memLp_of_hasCompactSupport compact
    have dc:Continuous dψ:=(one.continuous_fderiv one_ne_zero).clm_apply continuous_const
    have q:MemLp dψ 2 μ:=dc.memLp_of_hasCompactSupport (compact.fderiv_apply ℝ v)
    have read (n:ℕ):inner ℝ ((dp n).toLp (fun x=>fderiv ℝ (f n) x v)) (p.toLp ψ)=
        -inner ℝ ((fp n).toLp (f n)) (q.toLp dψ):=by
      rw [test_l2_read μ _ ψ p,test_l2_read μ _ dψ q]
      have a:(∫x,ψ x*(dp n).toLp (fun z=>fderiv ℝ (f n) z v) x ∂μ)
          =∫x,ψ x*fderiv ℝ (f n) x v ∂μ:=
        integral_congr_ae ((dp n).coeFn_toLp.mono fun x hx=>congrArg (fun y:ℝ=>ψ x*y) hx)
      have b:(∫x,dψ x*(fp n).toLp (f n) x ∂μ)=∫x,dψ x*f n x ∂μ:=
        integral_congr_ae ((fp n).coeFn_toLp.mono fun x hx=>congrArg (fun y:ℝ=>dψ x*y) hx)
      rw [a,b]
      have e:=smooth_test_ibp μ (sf n) one compact v
      change (∫x,dψ x*f n x ∂μ)=-(∫x,ψ x*fderiv ℝ (f n) x v ∂μ) at e
      linarith
    have l:Tendsto (fun n=>inner ℝ ((dp n).toLp _) (p.toLp ψ)) atTop (𝓝 (inner ℝ H (p.toLp ψ))):=
      dL.inner tendsto_const_nhds
    have r:Tendsto (fun n=>-inner ℝ ((fp n).toLp (f n)) (q.toLp dψ)) atTop (𝓝 0):=by
      simpa only [inner_zero_left,neg_zero] using (fl.inner (𝕜:=ℝ) (tendsto_const_nhds (x:=q.toLp dψ))).neg
    have lim:=tendsto_nhds_unique l (r.congr (fun n=>(read n).symm))
    simpa only [test_l2_read,smul_eq_mul] using lim
  exact Lp.eq_zero_iff_ae_eq_zero.mpr ae

#print axioms genuine_chart_derivative_closable
end KiwiLean.S0003

