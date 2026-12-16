import KiwiLean.R552.BernoulliMoments
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Topology.Order.IntermediateValue

/-! # Bernoulli cumulants in log fugacity and existence of the tilt -/

set_option autoImplicit false

open Set Filter Finset Polynomial
open scoped BigOperators Topology Classical
noncomputable section
namespace KiwiLean.R552

def tiltedRates (s : Multiset ℝ) (x : ℝ) : Multiset ℝ :=
  s.map (fun a => bernoulliParam a x)

def tiltedMean (s : Multiset ℝ) (x : ℝ) : ℝ :=
  bernoulliMean (tiltedRates s x)

def tiltedVariance (s : Multiset ℝ) (x : ℝ) : ℝ :=
  bernoulliVariance (tiltedRates s x)

def tiltedThird (s : Multiset ℝ) (x : ℝ) : ℝ :=
  bernoulliThird (tiltedRates s x)

private theorem hasDerivAt_logRate (a b : ℝ) (ha : 0 ≤ a) :
    HasDerivAt (fun y => Real.log (1+a*Real.exp y)) (bernoulliParam a (Real.exp b)) b := by
  have H := ((Real.hasDerivAt_exp b).const_mul a).const_add 1
  exact H.log (show 1+a*Real.exp b ≠ 0 by positivity)

theorem hasDerivAt_tiltParam (a b : ℝ) (ha : 0 ≤ a) :
    HasDerivAt (fun y => bernoulliParam a (Real.exp y))
      (bernoulliParam a (Real.exp b)*(1-bernoulliParam a (Real.exp b))) b := by
  have H := (Real.hasDerivAt_exp b).const_mul a
  have hD : 0 < 1+a*Real.exp b := by positivity
  have HD := H.div (H.const_add 1) hD.ne'
  unfold bernoulliParam
  convert HD using 1
  field_simp [hD.ne']

private theorem logTiltMean_cons (s : Multiset ℝ) (a x : ℝ) :
    tiltedMean (a ::ₘ s) x = bernoulliParam a x+tiltedMean s x := by
  simp only [tiltedMean,tiltedRates,bernoulliMean,Multiset.map_cons,Multiset.sum_cons]

private theorem logTiltVariance_cons (s : Multiset ℝ) (a x : ℝ) :
    tiltedVariance (a ::ₘ s) x =
      bernoulliParam a x*(1-bernoulliParam a x)+tiltedVariance s x := by
  simp only [tiltedVariance,tiltedRates,bernoulliVariance,Multiset.map_cons,Multiset.sum_cons]

private theorem logTiltThird_cons (s : Multiset ℝ) (a x : ℝ) :
    tiltedThird (a ::ₘ s) x =
      bernoulliParam a x*(1-bernoulliParam a x)*(1-2*bernoulliParam a x)+tiltedThird s x := by
  simp only [tiltedThird,tiltedRates,bernoulliThird,Multiset.map_cons,Multiset.sum_cons]

theorem hasDerivAt_logTiltMean (s : Multiset ℝ) (hS : ∀ a ∈ s, 0 ≤ a) (b : ℝ) :
    HasDerivAt (fun y => tiltedMean s (Real.exp y)) (tiltedVariance s (Real.exp b)) b := by
  induction s using Multiset.induction_on with
  | empty => simpa [tiltedMean,tiltedVariance,tiltedRates,bernoulliMean,bernoulliVariance] using
      hasDerivAt_const b (0:ℝ)
  | cons a t ih =>
    have h := (hasDerivAt_tiltParam a b (hS a (Multiset.mem_cons_self _ _))).add
      (ih (fun r hr => hS r (Multiset.mem_cons_of_mem hr)))
    simp only [logTiltMean_cons,logTiltVariance_cons]
    exact h

theorem hasDerivAt_logTiltVariance (s : Multiset ℝ) (hS : ∀ a ∈ s, 0 ≤ a) (b : ℝ) :
    HasDerivAt (fun y => tiltedVariance s (Real.exp y)) (tiltedThird s (Real.exp b)) b := by
  induction s using Multiset.induction_on with
  | empty => simpa [tiltedVariance,tiltedThird,tiltedRates,bernoulliVariance,bernoulliThird] using
      hasDerivAt_const b (0:ℝ)
  | cons a t ih =>
    have H := hasDerivAt_tiltParam a b (hS a (Multiset.mem_cons_self _ _))
    have h := (H.mul (H.const_sub 1)).add (ih (fun r hr => hS r (Multiset.mem_cons_of_mem hr)))
    simp only [logTiltVariance_cons,logTiltThird_cons]
    convert h using 1
    ring

private theorem eval_positive_rateProduct (s : Multiset ℝ) (hS : ∀ a ∈ s, 0 ≤ a)
    {x : ℝ} (hx : 0 ≤ x) :
    0 < ((s.map fun a => (1:ℝ[X])+Polynomial.C a*X).prod).eval x := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    simp only [Multiset.map_cons,Multiset.prod_cons,eval_mul,eval_add,eval_one,eval_C,eval_X]
    have ha := hS a (Multiset.mem_cons_self _ _)
    exact mul_pos (by positivity) (ih (fun r hr => hS r (Multiset.mem_cons_of_mem hr)))

theorem hasDerivAt_logRateProduct {P : ℝ[X]} {s : Multiset ℝ}
    (hP : P = (s.map fun a => (1:ℝ[X])+Polynomial.C a*X).prod)
    (hS : ∀ a ∈ s, 0 ≤ a) (b : ℝ) :
    HasDerivAt (fun y => Real.log (P.eval (Real.exp y))) (tiltedMean s (Real.exp b)) b := by
  rw [hP]
  clear hP P
  induction s using Multiset.induction_on with
  | empty => simpa [tiltedMean,tiltedRates,bernoulliMean] using hasDerivAt_const b (Real.log 1)
  | cons a t ih =>
    have ha := hS a (Multiset.mem_cons_self _ _)
    have ht (r : ℝ) (hr : r ∈ t) := hS r (Multiset.mem_cons_of_mem hr)
    have H := (hasDerivAt_logRate a b ha).add (ih ht)
    simp only [logTiltMean_cons]
    refine H.congr_of_eventuallyEq (Eventually.of_forall fun y => ?_)
    simp only [Multiset.map_cons,Multiset.prod_cons,eval_mul,eval_add,eval_one,eval_C,eval_X,
      Pi.add_apply]
    exact Real.log_mul (show 1+a*Real.exp y ≠ 0 by positivity)
      (eval_positive_rateProduct t ht (Real.exp_pos y).le).ne'

theorem tiltedMean_zero (s : Multiset ℝ) : tiltedMean s 0 = 0 := by
  induction s using Multiset.induction_on with
  | empty => simp [tiltedMean,tiltedRates,bernoulliMean]
  | cons a t ih => simp only [logTiltMean_cons,ih,bernoulliParam,mul_zero,zero_div,zero_add]

theorem continuousOn_tiltedMean (s : Multiset ℝ) (hS : ∀ a ∈ s, 0 ≤ a) :
    ContinuousOn (tiltedMean s) (Ici 0) := by
  induction s using Multiset.induction_on with
  | empty =>
    rw [show tiltedMean (0:Multiset ℝ) = (fun _ => 0) by funext x; simp [tiltedMean,tiltedRates,bernoulliMean]]
    exact continuousOn_const
  | cons a t ih =>
    have ha := hS a (Multiset.mem_cons_self _ _)
    have h (x : ℝ) (hx : x ∈ Ici (0:ℝ)) : 1+a*x ≠ 0 := by
      have hx0 : 0 ≤ x := hx
      positivity
    have H : ContinuousOn (bernoulliParam a) (Ici 0) :=
      (continuous_const.mul continuous_id).continuousOn.div
        (continuous_const.add (continuous_const.mul continuous_id)).continuousOn h
    rw [show tiltedMean (a ::ₘ t) = (bernoulliParam a + tiltedMean t) from
      funext (logTiltMean_cons t a)]
    exact H.add (ih (fun r hr => hS r (Multiset.mem_cons_of_mem hr)))

theorem tendsto_tiltParam_atTop {a : ℝ} (ha : 0 < a) :
    Tendsto (bernoulliParam a) atTop (𝓝 1) := by
  have hA : Tendsto (fun x => 1+a*x) atTop atTop := by
    refine tendsto_atTop.2 fun B => ?_
    filter_upwards [eventually_ge_atTop ((B-1)/a)] with x hx
    have H := (div_le_iff₀ ha).mp hx
    linarith only [H]
  have hB := (tendsto_const_nhds (x := (1:ℝ))).sub hA.inv_tendsto_atTop
  have hC : Tendsto (fun x => 1-(1+a*x)⁻¹) atTop (𝓝 1) :=
    by simpa only [Pi.inv_apply,sub_zero] using hB
  refine hC.congr' ?_
  filter_upwards [eventually_ge_atTop (0:ℝ)] with x hx
  have H := bernoulliParam_compl ha.le hx
  linarith only [H]

theorem tendsto_tiltedMean_atTop (s : Multiset ℝ) (hS : ∀ a ∈ s, 0 < a) :
    Tendsto (tiltedMean s) atTop (𝓝 (s.card:ℝ)) := by
  induction s using Multiset.induction_on with
  | empty =>
    rw [show tiltedMean (0:Multiset ℝ) = (fun _ => 0) by funext x; simp [tiltedMean,tiltedRates,bernoulliMean]]
    simpa only [Multiset.card_zero,Nat.cast_zero] using tendsto_const_nhds (x := (0:ℝ))
  | cons a t ih =>
    have h := (tendsto_tiltParam_atTop (hS a (Multiset.mem_cons_self _ _))).add
      (ih (fun r hr => hS r (Multiset.mem_cons_of_mem hr)))
    rw [show tiltedMean (a ::ₘ t) = (bernoulliParam a + tiltedMean t) from
      funext (logTiltMean_cons t a),Multiset.card_cons,Nat.cast_add,Nat.cast_one,add_comm _ (1:ℝ)]
    exact h

/-- At every interior expected size the finite Bernoulli tilt exists. -/
theorem exists_positive_tilt (s : Multiset ℝ) (hS : ∀ a ∈ s, 0 < a) {k : ℝ}
    (hk : 0 < k) (hkM : k < s.card) : ∃ x : ℝ, 0 < x ∧ tiltedMean s x = k := by
  have hT := tendsto_tiltedMean_atTop s hS
  have hK : ∀ᶠ x in atTop, k < tiltedMean s x := hT.eventually (Ioi_mem_nhds hkM)
  obtain ⟨y,hy,hym⟩ := ((eventually_gt_atTop (0:ℝ)).and hK).exists
  have hCont : ContinuousOn (tiltedMean s) (Icc 0 y) :=
    (continuousOn_tiltedMean s (fun a ha => (hS a ha).le)).mono (fun x hx => hx.1)
  have HI := intermediate_value_Icc hy.le hCont
  have hT' : k ∈ Icc (tiltedMean s 0) (tiltedMean s y) := by rw [tiltedMean_zero]; exact ⟨hk.le,hym.le⟩
  obtain ⟨x,hx,hxk⟩ := HI hT'
  refine ⟨x,lt_of_le_of_ne hx.1 (fun h => ?_),hxk⟩
  have h0 : x=0 := h.symm
  rw [h0,tiltedMean_zero] at hxk
  exact hk.ne' hxk.symm

#print axioms exists_positive_tilt
#print axioms hasDerivAt_logRateProduct

end KiwiLean.R552
