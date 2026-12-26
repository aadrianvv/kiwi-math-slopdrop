import KiwiLean.R007.DurfeeWeightedMixture
/-! Bounded moving observables can be carried through the *actual* law
of the dequantized Durfee side, even when both the observable and the
probability density vary with temperature. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.SideCLT
open MeasureTheory ProbabilityTheory Filter Real Finset Set
open scoped ENNReal Topology

theorem moving_weighted_density {Ω:Type*} [MeasurableSpace Ω] {μ:Measure Ω}
    (D:ℕ→Ω→ℝ) (g:Ω→ℝ) (DI:∀n,Integrable (D n) μ) (GI:Integrable g μ)
    (L:Tendsto (fun n=>∫x,|D n x-g x| ∂μ) atTop (𝓝 0)) 
    (F:ℕ→Ω→ℝ)(f:Ω→ℝ)(mf:∀n,AEStronglyMeasurable (F n) μ)
    (FC:∀ᵐx ∂μ,Tendsto (fun n=>F n x) atTop (𝓝 (f x))) {K:ℝ}
    (bounded:∀ᶠ n in atTop,∀ᵐx ∂μ,‖F n x‖≤K):
    Tendsto (fun n=>∫x,D n x*F n x ∂μ) atTop (𝓝 (∫x,g x*f x ∂μ)):=by
  have B:Tendsto (fun n=>∫x,g x*F n x ∂μ) atTop (𝓝 (∫x,g x*f x ∂μ)):=by
    apply tendsto_integral_filter_of_dominated_convergence (fun x=>‖g x‖*K)
    · exact .of_forall fun n=>GI.aestronglyMeasurable.mul (mf n)
    · filter_upwards [bounded] with n hn
      filter_upwards [hn] with x hx;rw [norm_mul];exact mul_le_mul_of_nonneg_left hx (norm_nonneg _)
    · exact GI.norm.mul_const K
    · filter_upwards [FC] with x hx;exact tendsto_const_nhds.mul hx
  have Z:=L.mul_const K
  rw [zero_mul] at Z
  have E:Tendsto (fun n=>(∫x,D n x*F n x ∂μ)-(∫x,g x*F n x ∂μ)) atTop (𝓝 0):=by
    apply tends_of_error Z
    filter_upwards [bounded] with n hn
    rw [sub_zero,←integral_sub ((DI n).mul_bdd (mf n) hn) (GI.mul_bdd (mf n) hn)]
    apply abs_integral_le_integral_abs.trans
    rw [←integral_mul_const]
    apply integral_mono_ae 
    · exact (((DI n).mul_bdd (mf n) hn).sub (GI.mul_bdd (mf n) hn)).abs
    · exact ((DI n).sub GI).abs.mul_const K
    · filter_upwards [hn] with x hx
      rw [←sub_mul,abs_mul]
      exact mul_le_mul_of_nonneg_left hx (abs_nonneg _)
  have R:=E.add B
  rw [zero_add] at R
  apply R.congr';filter_upwards with n;ring
#print axioms moving_weighted_density
end KiwiLean.R007.SideCLT
