import KiwiLean.S0012.SpineChargeBundle
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.Normed.Algebra.Basic
import Mathlib.Analysis.Normed.Operator.ContinuousLinearMap
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.MeasureTheory.Integral.Lebesgue.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Lebesgue.Markov
import Mathlib.Probability.Independence.Integration
import Mathlib.Probability.Moments.Variance
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Push
import Mathlib.Tactic.Ring

/-! Batched direct probabilistic estimates for stationary spine, preserving exact statements. -/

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
      dsimp [θ]; field_simp [Real.log_pos hb |>.ne']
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
    have H := (measurable_of_countable (fun k : ℕ => (k:ℝ))).comp ((measurable_charge b (A₀*(n+1:ℕ))).comp hX)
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
    simp only [F,charge,h,ite_false,Nat.cast_zero,mul_zero,Real.exp_zero,ENNReal.ofReal_one]
  have H := tendsto_lintegral_of_dominated_convergence bound hF hB hfin hlim
  simpa [F,θ] using H

#print axioms charge_exp_bound
#print axioms charge_moment_tendsto
end
end KiwiLean.S0012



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
        _ ≤ ∏ _j∈Finset.range n, K := Finset.prod_le_prod fun j _ => hK (j+1) (Nat.succ_pos j)
        _ = K^n := by simp
    rw [mul_comm]
    exact mul_le_mul' h0 hh
  have hMarkov := meas_ge_le_lintegral_div (μ:=P) hFm.aemeasurable (ε:=t)
    (by unfold t; positivity) (by unfold t; exact ENNReal.ofReal_ne_top)
  exact (measure_mono_ae hsub).trans (hMarkov.trans (ENNReal.div_le_div_right intF _))

#print axioms spine_exp_probability_bound
end
end KiwiLean.S0012



/-! Weighted denominator truncation for the exact spine averaging operator.
Only the finite sample calculation is used here, allowing arbitrary
Galton–Watson laws at the subsequent probabilistic layer. -/
namespace KiwiLean.S0012
open Set Filter MeasureTheory Finset
open scoped ENNReal NNReal Topology MeasureTheory Classical BigOperators
noncomputable section

variable {ι : Type*}

/-- The weighted Cauchy–Schwarz quotient, for positive total weight. -/
theorem weighted_ratio_cs (I : Finset ι) (w g : ι→ℝ)
    (hw : ∀ i∈I,0≤w i) (hpos : 0<∑ i∈I,w i) :
    (∑ i∈I,w i*g i)^2/(∑ i∈I,w i) ≤ ∑ i∈I,w i*(g i)^2 := by
  have H := sum_mul_sq_le_sq_mul_sq I (fun i => Real.sqrt (w i)) (fun i => Real.sqrt (w i)*g i)
  have e₁ : ∑ i∈I, Real.sqrt (w i)*(Real.sqrt (w i)*g i)=∑ i∈I,w i*g i := by
    apply Finset.sum_congr rfl
    intro i hi; rw [← mul_assoc,Real.mul_self_sqrt (hw i hi)]
  have e₂ : ∑ i∈I,(Real.sqrt (w i))^2=∑ i∈I,w i := Finset.sum_congr rfl fun i hi => Real.sq_sqrt (hw i hi)
  have e₃ : ∑ i∈I,(Real.sqrt (w i)*g i)^2=∑ i∈I,w i*(g i)^2 := by
    apply Finset.sum_congr rfl
    intro i hi; rw [mul_pow,Real.sq_sqrt (hw i hi)]
  rw [e₁,e₂,e₃] at H
  exact (div_le_iff₀ hpos).mpr (by simpa [mul_comm] using H)

/-- On a small denominator, every summand is charged only if the other
weights alone have small total. The large-denominator part uses the
centered numerator. -/
theorem weighted_ratio_truncate [DecidableEq ι] (I : Finset ι) (w g : ι→ℝ) (a : ℝ)
    (ha : 0<a) (hw : ∀ i∈I,0≤w i) (hpos : 0<∑ i∈I,w i) :
    (∑ i∈I,w i*g i)^2/(∑ i∈I,w i) ≤
      (∑ i∈I,w i*g i)^2/a + ∑ i∈I, if (∑ j∈I.erase i,w j)<a then w i*(g i)^2 else 0 := by
  by_cases h : a≤∑ i∈I,w i
  · have H := div_le_div_of_nonneg_left (sq_nonneg (∑ i∈I,w i*g i)) ha h
    apply H.trans
    exact le_add_of_nonneg_right (Finset.sum_nonneg fun i hi => by split; exact mul_nonneg (hw i hi) (sq_nonneg _); exact le_rfl)
  · have hlt : ∑ i∈I,w i<a := lt_of_not_ge h
    have H := weighted_ratio_cs I w g hw hpos
    have e : (∑ i∈I, if (∑ j∈I.erase i,w j)<a then w i*(g i)^2 else 0)=∑ i∈I,w i*(g i)^2 := by
      apply Finset.sum_congr rfl
      intro i hi
      have H' := Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset i I) (fun j hj _ => hw j hj)
      simp only [H'.trans_lt hlt,ite_true]
    rw [e]
    exact H.trans (le_add_of_nonneg_left (by positivity))

variable {Ω : Type*} [MeasurableSpace Ω]

/-- Direct expected truncation inequality for actual random weights and
observables, in extended nonnegative expectation. The inputs needed in the
next layer are exactly the centered second moment and independent-other
small-denominator estimates. -/
theorem expected_weighted_ratio_truncate [DecidableEq ι] (P : Measure Ω) (I : Finset ι)
    (W G : ι→Ω→ℝ) (hW : ∀ i, Measurable (W i)) (hG : ∀ i, Measurable (G i))
    (a : ℝ) (ha : 0<a)
    (hWp : ∀ᵐ ω ∂P, ∀ i∈I,0≤W i ω) (hpos : ∀ᵐ ω ∂P,0<∑ i∈I,W i ω) :
    ∫⁻ ω, ENNReal.ofReal ((∑ i∈I,W i ω*G i ω)^2/(∑ i∈I,W i ω)) ∂P ≤
      (∫⁻ ω, ENNReal.ofReal ((∑ i∈I,W i ω*G i ω)^2/a) ∂P) +
      ∑ i∈I, ∫⁻ ω, (if (∑ j∈I.erase i,W j ω)<a then ENNReal.ofReal (W i ω*(G i ω)^2) else 0) ∂P := by
  let f (ω : Ω) := ENNReal.ofReal ((∑ i∈I,W i ω*G i ω)^2/a)
  let b (i : ι) (ω : Ω) := if (∑ j∈I.erase i,W j ω)<a then ENNReal.ofReal (W i ω*(G i ω)^2) else 0
  have hf : Measurable f := by unfold f; fun_prop
  have hb (i : ι) : Measurable (b i) :=
    ((hW i).mul ((hG i).pow_const 2)).ennreal_ofReal.ite
      (measurableSet_lt (Finset.measurable_sum _ fun j _=>hW j) measurable_const) measurable_const
  have H : ∀ᵐ ω ∂P, ENNReal.ofReal ((∑ i∈I,W i ω*G i ω)^2/(∑ i∈I,W i ω)) ≤ f ω+∑ i∈I,b i ω := by
    filter_upwards [hWp,hpos] with ω hw hp
    have H := ENNReal.ofReal_le_ofReal (weighted_ratio_truncate I (fun i=>W i ω) (fun i=>G i ω) a ha hw hp)
    have hb' (i : ι) (hi : i∈I) : 0≤(if (∑ j∈I.erase i,W j ω)<a then W i ω*(G i ω)^2 else 0) := by split; exact mul_nonneg (hw i hi) (sq_nonneg _); exact le_rfl
    rw [ENNReal.ofReal_add (by positivity) (Finset.sum_nonneg hb'),ENNReal.ofReal_sum_of_nonneg hb'] at H
    simpa only [f,b,apply_ite,ENNReal.ofReal_zero] using H
  calc
    _ ≤ ∫⁻ ω, f ω+∑ i∈I,b i ω ∂P := lintegral_mono_ae H
    _ = _ := by rw [lintegral_add_left hf,lintegral_finsetSum _ (fun i _ => hb i)]

#print axioms weighted_ratio_cs
#print axioms weighted_ratio_truncate
#print axioms expected_weighted_ratio_truncate
end
end KiwiLean.S0012



/-! Independent-sum identities for the truncated spine rank-one estimate.
The numerator is genuinely centered, and the denominator small-tail bound
uses a negative exponential moment rather than a second offspring moment. -/
namespace KiwiLean.S0012
open Set Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology MeasureTheory Classical BigOperators
noncomputable section

variable {Ω ι : Type*} [MeasurableSpace Ω]

theorem centered_second_moment (P : Measure Ω) [IsProbabilityMeasure P] (I : Finset ι)
    (Y : ι→Ω→ℝ) (hLp : ∀ i∈I, MemLp (Y i) 2 P)
    (hI : iIndepFun Y P) (hMean : ∀ i∈I, ∫ ω,Y i ω ∂P=0) :
    ∫⁻ ω, ENNReal.ofReal ((∑ i∈I,Y i ω)^2) ∂P = ∑ i∈I, ∫⁻ ω, ENNReal.ofReal ((Y i ω)^2) ∂P := by
  have hsum : MemLp (∑ i∈I,Y i) 2 P := memLp_finsetSum' I hLp
  have meanSum : ∫ ω, (∑ i∈I,Y i) ω ∂P=0 := by
    simp only [Finset.sum_apply]
    rw [integral_finsetSum I (fun i hi => (hLp i hi).integrable (by norm_num))]
    exact Finset.sum_eq_zero hMean
  have H := IndepFun.variance_sum hLp (fun i _ j _ hne => hI.indepFun hne)
  rw [variance_of_integral_eq_zero hsum.aemeasurable meanSum] at H
  have e : ∑ i∈I, variance (Y i) P = ∑ i∈I, ∫ ω,(Y i ω)^2 ∂P := Finset.sum_congr rfl fun i hi =>
    variance_of_integral_eq_zero (hLp i hi).aemeasurable (hMean i hi)
  rw [e] at H
  simp only [Finset.sum_apply] at H
  have S (i : ι) (hi : i∈I) : ENNReal.ofReal (∫ ω,(Y i ω)^2 ∂P) = ∫⁻ ω,ENNReal.ofReal ((Y i ω)^2) ∂P :=
    ofReal_integral_eq_lintegral_ofReal (hLp i hi).integrable_sq (Eventually.of_forall fun _=>sq_nonneg _)
  calc
    _ = ENNReal.ofReal (∫ ω,(∑ i∈I,Y i ω)^2 ∂P) :=
      (ofReal_integral_eq_lintegral_ofReal (by simpa only [Finset.sum_apply] using hsum.integrable_sq) (Eventually.of_forall fun _=>sq_nonneg _)).symm
    _ = ENNReal.ofReal (∑ i∈I,∫ ω,(Y i ω)^2 ∂P) := congrArg _ H
    _ = ∑ i∈I, ENNReal.ofReal (∫ ω,(Y i ω)^2 ∂P) := ENNReal.ofReal_sum_of_nonneg fun _ _=>integral_nonneg (fun _=>sq_nonneg _)
    _ = _ := Finset.sum_congr rfl S

/-- Genuine Chernoff lower-tail estimate for an independent finite sum,
expressed through the exact product of its negative-exponential moments. -/
theorem lower_denominator_tail (P : Measure Ω) (I : Finset ι) (W : ι→Ω→ℝ)
    (hW : ∀ i, Measurable (W i)) (hI : iIndepFun W P) (a : ℝ) :
    P {ω | ∑ i∈I,W i ω<a} ≤
      (∏ i∈I, ∫⁻ ω, ENNReal.ofReal (Real.exp (-W i ω)) ∂P)/ENNReal.ofReal (Real.exp (-a)) := by
  let E (i : ι) (ω : Ω) := ENNReal.ofReal (Real.exp (-W i ω))
  have he (i : ι) : Measurable (E i) := ((hW i).neg.exp).ennreal_ofReal
  have hE : iIndepFun E P := hI.comp (fun _ x => ENNReal.ofReal (Real.exp (-x))) (fun _ => by fun_prop)
  let F (ω : Ω) := ∏ i∈I,E i ω
  have hf : Measurable F := Finset.measurable_prod _ fun i _=>he i
  let ε := ENNReal.ofReal (Real.exp (-a))
  have sub : {ω | ∑ i∈I,W i ω<a}⊆{ω | ε≤F ω} := by
    intro ω hω
    have H : F ω=ENNReal.ofReal (Real.exp (-(∑ i∈I,W i ω))) := by
      unfold F E
      rw [← Finset.sum_neg_distrib,Real.exp_sum,ENNReal.ofReal_prod_of_nonneg (fun _ _=>Real.exp_nonneg _)]
    change ε≤F ω
    rw [H]
    exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr (neg_le_neg hω.le))
  have H := (measure_mono (μ:=P) sub).trans (meas_ge_le_lintegral_div (μ:=P) hf.aemeasurable (ε:=ε) (by unfold ε; positivity) ENNReal.ofReal_ne_top)
  rwa [lintegral_prod_eq_prod_lintegral_of_indepFun I E hE he] at H

/-- Independent bad-denominator indicator factors exactly from the singled
out nonnegative weighted quadratic term. -/
theorem independent_bad_term (P : Measure Ω) (Y : Ω→ℝ≥0∞) (Z : Ω→ℝ)
    (hY : Measurable Y) (hZ : Measurable Z) (hI : IndepFun Y Z P) (a : ℝ) :
    ∫⁻ ω, (if Z ω<a then Y ω else 0) ∂P = (∫⁻ ω,Y ω ∂P)*P {ω|Z ω<a} := by
  let g (z : ℝ) : ℝ≥0∞ := if z<a then 1 else 0
  have hg : Measurable g := measurable_const.ite (measurableSet_lt measurable_id measurable_const) measurable_const
  have hInd := hI.comp measurable_id hg
  have H := lintegral_mul_eq_lintegral_mul_lintegral_of_indepFun hY (hg.comp hZ) hInd
  have hg' : ∫⁻ ω, g (Z ω) ∂P = P {ω|Z ω<a} := by
    have E : (fun ω=>g (Z ω)) = {ω|Z ω<a}.indicator (fun _=>(1:ℝ≥0∞)) := by funext ω; simp [g,Set.indicator]
    rw [E,lintegral_indicator (measurableSet_lt hZ measurable_const),lintegral_const,Measure.restrict_apply_univ,one_mul]
  change (∫⁻ ω,Y ω*g (Z ω) ∂P) = (∫⁻ ω,Y ω ∂P)*(∫⁻ ω,g (Z ω) ∂P) at H
  rw [hg'] at H
  calc
    _ = ∫⁻ ω,Y ω*g (Z ω) ∂P := by
      apply lintegral_congr
      intro ω; by_cases h : Z ω<a <;> simp [g,h]
    _ = _ := H

#print axioms centered_second_moment
#print axioms lower_denominator_tail
#print axioms independent_bad_term
end
end KiwiLean.S0012



/-! Weighted-path Chernoff proof of exponential avoidance. A contraction
bound of the indicator operator can be combined with a tiny weight on
unrestricted observations, avoiding a separate entropy count. -/
namespace KiwiLean.S0012
open Set Filter MeasureTheory
open scoped ENNReal NNReal Topology MeasureTheory Classical BigOperators
noncomputable section

variable {Ω : Type*} [MeasurableSpace Ω]

/-- Exponential avoidance from the actual tilted-count expectation. The
positive output density is chosen explicitly; no lower bound on it is used. -/
theorem tilted_count_avoidance (P : Measure Ω) (count : ℕ→Ω→ℕ)
    (hmeas : ∀ L, Measurable (count L)) (t r : ℝ) (ht : 0<t) (ht1 : t<1) (hr : 0<r) (hr1 : r<1)
    (hExp : ∀ L : ℕ, ∫⁻ ω, ENNReal.ofReal (Real.exp (Real.log t*(count L ω:ℝ))) ∂P ≤
      ENNReal.ofReal (r^L)) :
    ∃ a>0, ∃ c>0, ∀ L : ℕ, P {ω | (count L ω:ℝ)≤a*(L:ℝ)}≤ENNReal.ofReal (Real.exp (-c*(L:ℝ))) := by
  have lt : Real.log t<0 := Real.log_neg ht ht1
  have lr : Real.log r<0 := Real.log_neg hr hr1
  let a := Real.log r/(2*Real.log t)
  let c := -(Real.log r)/2
  have ha : 0<a := div_pos_of_neg_of_neg lr (mul_neg_of_pos_of_neg (by norm_num) lt)
  have hc : 0<c := by dsimp [c]; linarith
  refine ⟨a,ha,c,hc,fun L => ?_⟩
  let f (ω : Ω) := ENNReal.ofReal (Real.exp (Real.log t*(count L ω:ℝ)))
  have hf : Measurable f := by
    have H := (measurable_of_countable (fun k : ℕ => (k:ℝ))).comp (hmeas L)
    exact ((H.const_mul (Real.log t)).exp).ennreal_ofReal
  let ε := ENNReal.ofReal (Real.exp (Real.log t*(a*(L:ℝ))))
  have εpos : 0<ε := by unfold ε; positivity
  have sub : {ω | (count L ω:ℝ)≤a*(L:ℝ)}⊆{ω|ε≤f ω} := by
    intro ω hω
    change ENNReal.ofReal (Real.exp (Real.log t*(a*(L:ℝ))))≤ENNReal.ofReal (Real.exp (Real.log t*(count L ω:ℝ)))
    apply ENNReal.ofReal_le_ofReal
    apply Real.exp_le_exp.mpr
    exact mul_le_mul_of_nonpos_left hω lt.le
  have H := (measure_mono (μ:=P) sub).trans (meas_ge_le_lintegral_div (μ:=P) hf.aemeasurable εpos.ne' ENNReal.ofReal_ne_top)
  calc
    _ ≤ (∫⁻ ω,f ω ∂P)/ε := H
    _ ≤ (ENNReal.ofReal (r^L))/ε := ENNReal.div_le_div_right (hExp L) _
    _ = _ := by
      unfold ε
      rw [← ENNReal.ofReal_div_of_pos (Real.exp_pos _)]
      rw [← Real.exp_log hr,← Real.exp_nat_mul,← Real.exp_sub]
      congr 2
      have e : Real.log t*a=Real.log r/2 := by
        dsimp [a]
        field_simp [lt.ne']
        rw [mul_comm,mul_div_cancel_right₀ _ lt.ne]
      rw [←mul_assoc,e]
      dsimp [c]
      ring

#print axioms tilted_count_avoidance
end
end KiwiLean.S0012



/-! A sharper operator estimate: retain the finite cutoff mass in the
centered decomposition. It avoids any separate weak law for the normalized
cutoff function; only contraction and truncated centered decay are used. -/
namespace KiwiLean.S0012
open scoped NNReal
noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The norm inequality underlying the bounded-cutoff rank-one estimate.
For h=1_H/Q(H), |c|≤√Q(D)||f|| and ||h||=1/√Q(H); thus the constant
term is sqrt(Q(D)/Q(H)), strictly below 1 for sufficiently large H. -/
theorem truncated_operator_bound (P : E→L[ℝ] E) (g h : E) (c C H ε F : ℝ)
    (_hC : 0≤C) (hH : 0≤H) (hε : 0≤ε) (_hF : 0≤F)
    (hg : ‖g‖≤F) (hh : ‖h‖≤H) (hc : |c|≤C*F)
    (hContraction : ∀ x : E, ‖P x‖≤‖x‖)
    (hCenter : ‖P (g-c•h)‖≤ε*‖g-c•h‖) :
    ‖P g‖≤(C*H+ε*(1+C*H))*F := by
  have hn : ‖g-c•h‖≤(1+C*H)*F := calc
    _ ≤ ‖g‖+‖c•h‖ := norm_sub_le _ _
    _ ≤ F+|c| * H := by rw [norm_smul,Real.norm_eq_abs]; exact add_le_add hg (mul_le_mul_of_nonneg_left hh (abs_nonneg _))
    _ ≤ F+(C*F)*H := add_le_add (le_refl F) (mul_le_mul_of_nonneg_right hc hH)
    _ = _ := by ring
  have e : P g=P (g-c•h)+c•P h := by rw [map_sub,map_smul,sub_add_cancel]
  calc
    ‖P g‖ ≤ ‖P (g-c•h)‖+‖c•P h‖ := by rw [e]; exact norm_add_le _ _
    _ ≤ ε*‖g-c•h‖+|c| * H := by
      rw [norm_smul,Real.norm_eq_abs]
      exact add_le_add hCenter (mul_le_mul_of_nonneg_left ((hContraction h).trans hh) (abs_nonneg _))
    _ ≤ ε*((1+C*H)*F)+(C*F)*H := add_le_add (mul_le_mul_of_nonneg_left hn hε) (mul_le_mul_of_nonneg_right hc hH)
    _ = _ := by ring

/-- Small outside-indicator weight turns the strict cutoff contraction into
a global tilted-operator contraction. This is the operator part of the
Chernoff avoidance proof. -/
theorem tilted_operator_norm (A B : E→L[ℝ] E) (ρ t : ℝ) (hρ : ‖A‖≤ρ) (hB : ‖B‖≤1) (ht : 0≤t) :
    ‖A+t•B‖≤ρ+t := calc
  _ ≤ ‖A‖+‖t•B‖ := norm_add_le _ _
  _ = ‖A‖+t*‖B‖ := by rw [norm_smul,Real.norm_of_nonneg ht]
  _ ≤ ρ+t*1 := add_le_add hρ (mul_le_mul_of_nonneg_left hB ht)
  _ = _ := by ring

#print axioms truncated_operator_bound
#print axioms tilted_operator_norm
end
end KiwiLean.S0012

