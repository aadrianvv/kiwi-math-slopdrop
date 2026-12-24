import KiwiLean.S0012.SpineCount
import KiwiLean.S0012.SpineChargeMoment
import Mathlib.Probability.Independence.Integration
import Mathlib.MeasureTheory.Integral.Lebesgue.Markov
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Push
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp

/-! Chernoff bound for high visits of an actual autoregressive trajectory
from independent innovations. The first state may have a different law. -/
namespace KiwiLean.S0012
open Set Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology MeasureTheory Classical BigOperators
noncomputable section

variable {Ω : Type*} [MeasurableSpace Ω]

def chargeExp (b A θ : ℝ) (x : ℝ) : ℝ≥0∞ := ENNReal.ofReal (Real.exp (θ*(charge b A x:ℝ)))

theorem measurable_chargeExp (b A θ : ℝ) : Measurable (chargeExp b A θ) := by
  unfold chargeExp
  have H := (measurable_of_countable (fun k : ℕ => (k:ℝ))).comp (measurable_charge b A)
  exact ((H.const_mul θ).exp).ennreal_ofReal

/-- The probability of many high states is bounded using independent charge
moments. Taking K close to 1 by `charge_moment_tendsto` yields exponential
decay for every desired positive visit density. -/
theorem spine_exp_probability_bound (P : Measure Ω) (X W : ℕ→Ω→ℝ)
    (hX : ∀ j, Measurable (X j)) (hInd : iIndepFun X P)
    (m b R θ u : ℝ) (hm : 1<m) (hb : 1<b) (hbm : b<m) (hR : 0<R) (hθ : 0<θ) (_hu : 0<u)
    (hXp : ∀ᵐ ω ∂P, ∀ j,0≤X j ω)
    (hW : ∀ᵐ ω ∂P, ∀ i, W i ω=∑ j∈Finset.range (i+1), X j ω/m^(i-j))
    (C K : ℝ≥0∞)
    (h0 : ∫⁻ ω, chargeExp b ((1-b/m)*R) θ (X 0 ω) ∂P ≤ C)
    (hK : ∀ j>0, ∫⁻ ω, chargeExp b ((1-b/m)*R) θ (X j ω) ∂P ≤ K)
    (n : ℕ) :
    P {ω | u*((n+1:ℕ):ℝ)≤(((Finset.range (n+1)).filter fun i => R<W i ω).card:ℝ)} ≤
      (C*K^n)/ENNReal.ofReal (Real.exp (θ*u*((n+1:ℕ):ℝ))) := by
  let A := (1-b/m)*R
  let V (j : ℕ) := chargeExp b A θ ∘ X j
  have hVm (j : ℕ) : Measurable (V j) := (measurable_chargeExp b A θ).comp (hX j)
  have hiv : iIndepFun V P := hInd.comp (fun _ => chargeExp b A θ) (fun _ => measurable_chargeExp b A θ)
  let F (ω : Ω) := ∏ j∈Finset.range (n+1), V j ω
  have hFm : Measurable F := Finset.measurable_prod _ fun j _ => hVm j
  let E := {ω | u*((n+1:ℕ):ℝ)≤(((Finset.range (n+1)).filter fun i => R<W i ω).card:ℝ)}
  let t := ENNReal.ofReal (Real.exp (θ*u*((n+1:ℕ):ℝ)))
  have hsub : E ≤ᵐ[P] {ω | t≤F ω} := by
    filter_upwards [hXp,hW] with ω hx hw hω
    have H := spine_charge_total (fun j => X j ω) (fun i => W i ω) m b R hm hb hbm hR hx hw (n+1)
    have Hreal : u*((n+1:ℕ):ℝ)≤∑ j∈Finset.range (n+1), (charge b A (X j ω):ℝ) := by
      refine hω.trans ?_
      exact_mod_cast H
    have Eeq : F ω=ENNReal.ofReal (Real.exp (θ*∑ j∈Finset.range (n+1), (charge b A (X j ω):ℝ))) := by
      unfold F V chargeExp
      simp only [Function.comp_apply,Finset.mul_sum,Real.exp_sum]
      rw [ENNReal.ofReal_prod_of_nonneg (fun _ _ => Real.exp_nonneg _)]
    rw [Eeq]
    apply ENNReal.ofReal_le_ofReal
    apply Real.exp_le_exp.mpr
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left Hreal hθ.le
  have intF : ∫⁻ ω, F ω ∂P ≤ C*K^n := by
    unfold F
    rw [lintegral_prod_eq_prod_lintegral_of_indepFun _ V hiv hVm,Finset.prod_range_succ']
    have hh : ∏ j∈Finset.range n, ∫⁻ ω, V (j+1) ω ∂P ≤ K^n := by
      calc
        _ ≤ ∏ _j∈Finset.range n, K := Finset.prod_le_prod' fun j _ => hK (j+1) (Nat.succ_pos j)
        _ = K^n := by simp
    rw [mul_comm]
    exact mul_le_mul' h0 hh
  have hMarkov := meas_ge_le_lintegral_div hFm.aemeasurable (ε:=t)
    (by unfold t; positivity) (by unfold t; exact ENNReal.ofReal_ne_top)
  exact (measure_mono_ae hsub).trans (hMarkov.trans (ENNReal.div_le_div_right intF _))

#print axioms spine_exp_probability_bound
end
end KiwiLean.S0012
