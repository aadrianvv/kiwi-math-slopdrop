import KiwiLean.S0012.SpineCharge
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Integral.Lebesgue.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Push
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp

/-! A finite positive power moment dominates the exponential charge moment;
as the cutoff grows the charge moment tends to one. -/
namespace KiwiLean.S0012
open Set Filter MeasureTheory Metric
open scoped ENNReal NNReal Topology MeasureTheory Classical BigOperators
noncomputable section

/-- The exponentially weighted logarithmic charge is measurable. -/
theorem measurable_charge (b A : ℝ) : Measurable (charge b A) := by
  unfold charge
  exact ((Real.measurable_log.comp (measurable_id.div_const A)).div_const (Real.log b)).nat_ceil.ite
    (measurableSet_lt measurable_const measurable_id) measurable_const

theorem charge_exp_bound (b A A₀ x η : ℝ) (hb : 1<b) (hA₀ : 0<A₀) (hA : A₀≤A)
    (hx : 0≤x) (hη : 0<η) :
    Real.exp ((η*Real.log b)*(charge b A x:ℝ)) ≤
      1+Real.exp (η*Real.log b)*(x/A₀)^η := by
  let θ := η*Real.log b
  have θp : 0<θ := mul_pos hη (Real.log_pos hb)
  have Ap := hA₀.trans_le hA
  by_cases h : A<x
  · have xApos := div_pos (Ap.trans h) Ap
    have H := charge_le_log hb Ap h
    have H' := mul_le_mul_of_nonneg_left H θp.le
    have e : θ*(1+Real.log (x/A)/Real.log b)=θ+Real.log (x/A)*η := by
      dsimp [θ]; field_simp [Real.log_pos hb |>.ne']; ring
    have Hpow : (x/A)^η≤(x/A₀)^η := Real.rpow_le_rpow xApos.le
      (div_le_div_of_nonneg_left hx hA₀ hA) hη.le
    calc
      _ = Real.exp (θ*(charge b A x:ℝ)) := rfl
      _ ≤ Real.exp (θ*(1+Real.log (x/A)/Real.log b)) := Real.exp_le_exp.mpr H'
      _ = Real.exp θ*(x/A)^η := by rw [e,Real.exp_add,Real.rpow_def_of_pos xApos]
      _ ≤ Real.exp θ*(x/A₀)^η := mul_le_mul_of_nonneg_left Hpow (Real.exp_nonneg _)
      _ ≤ _ := le_add_of_nonneg_left (by positivity)
  · simp only [charge,h,ite_false,Nat.cast_zero,mul_zero,Real.exp_zero]
    exact le_add_of_nonneg_right (by positivity)

/-- Charge moment tends to 1 under any actual law with a finite positive
power moment (uniformly scaled here by a fixed positive A₀). -/
theorem charge_moment_tendsto {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (X : Ω→ℝ) (hX : Measurable X) (hXpos : ∀ᵐ ω ∂P, 0≤X ω)
    (b A₀ η : ℝ) (hb : 1<b) (hA₀ : 0<A₀) (hη : 0<η)
    (hMoment : ∫⁻ ω, ENNReal.ofReal ((X ω/A₀)^η) ∂P ≠ ∞) :
    Tendsto (fun n : ℕ => ∫⁻ ω, ENNReal.ofReal (Real.exp ((η*Real.log b)*(charge b (A₀*(n+1:ℕ)) (X ω):ℝ))) ∂P)
      atTop (𝓝 1) := by
  let θ := η*Real.log b
  let F (n : ℕ) (ω : Ω) := ENNReal.ofReal (Real.exp (θ*(charge b (A₀*(n+1:ℕ)) (X ω):ℝ)))
  let C := ENNReal.ofReal (Real.exp θ)
  let bound (ω : Ω) := 1+C*ENNReal.ofReal ((X ω/A₀)^η)
  have hM : Measurable (fun ω => ENNReal.ofReal ((X ω/A₀)^η)) := by fun_prop
  have hF (n : ℕ) : Measurable (F n) := by
    unfold F
    have H := (measurable_of_countable (fun k : ℕ => (k:ℝ))).comp ((measurable_charge b _).comp hX)
    exact ((H.const_mul θ).exp).ennreal_ofReal
  have hB (n : ℕ) : F n ≤ᵐ[P] bound := by
    filter_upwards [hXpos] with ω hω
    have hA : A₀≤A₀*(n+1:ℕ) := by
      have H : (1:ℝ)≤((n+1:ℕ):ℝ) := by exact_mod_cast Nat.succ_pos n
      simpa using mul_le_mul_of_nonneg_left H hA₀.le
    have H := ENNReal.ofReal_le_ofReal (charge_exp_bound b _ A₀ (X ω) η hb hA₀ hA hω hη)
    unfold F bound C θ at *
    rwa [ENNReal.ofReal_add (by norm_num) (by positivity),ENNReal.ofReal_one,ENNReal.ofReal_mul (Real.exp_nonneg _)] at H
  have hfin : ∫⁻ ω, bound ω ∂P ≠ ∞ := by
    unfold bound
    rw [lintegral_add_left measurable_const,lintegral_const,measure_univ,mul_one,lintegral_const_mul C hM]
    exact ENNReal.add_ne_top.mpr ⟨ENNReal.one_ne_top,ENNReal.mul_ne_top ENNReal.ofReal_ne_top hMoment⟩
  have hlim : ∀ᵐ ω ∂P, Tendsto (fun n => F n ω) atTop (𝓝 (1:ℝ≥0∞)) := by
    apply Eventually.of_forall
    intro ω
    have ht : Tendsto (fun n : ℕ => A₀*(n+1:ℕ)) atTop atTop := by
      apply Tendsto.const_mul_atTop hA₀
      exact tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1)
    apply tendsto_const_nhds.congr'
    filter_upwards [ht.eventually (eventually_ge_atTop (X ω))] with n hn
    have h := not_lt.mpr hn
    simp [F,charge,h]
  have H := tendsto_lintegral_of_dominated_convergence bound hF hB hfin hlim
  simpa [F,θ] using H

#print axioms charge_exp_bound
#print axioms charge_moment_tendsto
end
end KiwiLean.S0012
