import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic
/-! A final fractional block need not have a uniformly Hilbert--Schmidt free
transition as its length goes to zero. Once the incoming Perron trace X is
fixed, shrinking path-event disagreements cost uniformly little against any
L²-bounded terminal tests, even ones varying with the block length. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.Gaussian
open MeasureTheory Set Filter Real
open scoped ENNReal RealInnerProductSpace Topology

theorem shrinking_trace_price {Ω ι : Type} [MeasurableSpace Ω] {P : Measure Ω}
    {l : Filter ι} (X : Lp ℝ 2 P) (Y : ι → Lp ℝ 2 P) (A : ι → Set Ω)
    (ma : ∀ i, MeasurableSet (A i)) (small : Tendsto (P ∘ A) l (𝓝 0))
    {B : ℝ} (bounded : ∀ i, ‖Y i‖ ≤ B) :
    Tendsto (fun i => ∫ w in A i, X w * Y i w ∂P) l (𝓝 0) := by
  let Z (i : ι) : Lp ℝ 2 P := ((Lp.memLp X).indicator (ma i).nullMeasurableSet).toLp _
  have ez (i : ι) : ⇑(Z i) =ᵐ[P] (A i).indicator X :=
    ((Lp.memLp X).indicator (ma i).nullMeasurableSet).coeFn_toLp
  have en (i : ι) : ‖Z i‖^2 = ∫ w in A i, (X w)^2 ∂P := by
    rw [←real_inner_self_eq_norm_sq,L2.inner_def,←integral_indicator (ma i)]
    apply integral_congr_ae
    filter_upwards [ez i] with w ew
    by_cases hw : w ∈ A i <;> simp [ew,hw,Real.inner_apply,pow_two]
  have hn : Tendsto (fun i => ‖Z i‖) l (𝓝 0) := by
    have H := ((Lp.memLp X).integrable_sq).tendsto_setIntegral_nhds_zero small
    have E := Real.continuous_sqrt.continuousAt.tendsto.comp H
    simpa only [Function.comp_def,←en,Real.sqrt_sq (norm_nonneg _),Real.sqrt_zero] using E
  have price (i : ι) : (∫ w in A i, X w * Y i w ∂P) = ⟪Z i,Y i⟫ := by
    rw [L2.inner_def,←integral_indicator (ma i)]
    apply integral_congr_ae
    filter_upwards [ez i] with w ew
    by_cases hw : w ∈ A i <;> simp [ew,hw,Real.inner_apply,mul_comm]
  rw [tendsto_zero_iff_norm_tendsto_zero]
  apply squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _)
    (Eventually.of_forall fun i => ?_) (by simpa using hn.mul_const B)
  rw [Real.norm_eq_abs,price]
  exact (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left (bounded i) (norm_nonneg _))

#print axioms shrinking_trace_price
end KiwiLean.R007.Gaussian
