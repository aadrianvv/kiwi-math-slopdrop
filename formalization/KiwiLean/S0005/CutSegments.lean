import KiwiLean.S0005.BrownianScale
import Mathlib.Probability.ConditionalProbability

/-! S0005. The law of a rescaled Brownian segment conditional on a
positive-probability event determined by the past. Time reversal follows
by exchanging the future and the past at a deterministic time. -/
noncomputable section
namespace KiwiLean.S0005
open Set ProbabilityTheory MeasureTheory
set_option autoImplicit false

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {W : ℝ → Ω → ℂ}
  [IsProbabilityMeasure μ]

def segment (W : ℝ → Ω → ℂ) (a b r : ℝ) (ω : Ω) : ℂ :=
  (Real.sqrt (b-a):ℂ)⁻¹ * (W (a+(b-a)*r) ω - W a ω)

def reverse (W : ℝ → Ω → ℂ) (t : ℝ) (ω : Ω) : ℂ := W 1 ω - W (1-t) ω

private theorem cond_step {X Y Z : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    [MeasurableSpace Z] {P : Ω → X} {D : Ω → Y} {A : Set X} {ν : Measure Y}
    (mP : Measurable P) (mD : Measurable D) (i : IndepFun P D μ) (l : HasLaw D ν μ)
    (mA : MeasurableSet A) (pA : μ (P ⁻¹' A) ≠ 0) {f : X → Z} (mf : Measurable f) :
    IndepFun (f ∘ P) D μ[|P in A] ∧ HasLaw D ν μ[|P in A] := by
  have E (B : Set Y) (mB : MeasurableSet B) : μ[D ⁻¹' B | P in A] = μ (D ⁻¹' B) := by
    rw [cond_apply (mP mA),i.measure_inter_preimage_eq_mul _ _ mA mB,
      ← mul_assoc,ENNReal.inv_mul_cancel pA (measure_ne_top μ _),one_mul]
  constructor
  · rw [indepFun_iff_measure_inter_preimage_eq_mul]
    intro S B mS mB
    rw [E B mB,cond_apply (mP mA),cond_apply (mP mA),← inter_assoc,preimage_comp,
      ← preimage_inter,i.measure_inter_preimage_eq_mul _ _ (mA.inter (mf mS)) mB,mul_assoc]
  · refine ⟨mD.aemeasurable, ?_⟩
    ext B mB
    rw [Measure.map_apply mD mB,E B mB,←l.map_eq,Measure.map_apply mD mB]

private theorem scale_normal {t : ℝ} (ht : 0 < t) (u : ℝ) :
    HasLaw (fun z : ℂ => (Real.sqrt t:ℂ)⁻¹ * z) (planeNormal u) (planeNormal (t*u)) := by
  refine ⟨by fun_prop, ?_⟩
  rw [planeNormal,planeNormal,Measure.map_map (by fun_prop) (planeStep_meas _)]
  congr 1
  funext p
  simp only [Function.comp_apply,planeStep,Real.sqrt_mul ht.le,Complex.ofReal_mul]
  rw [mul_assoc,inv_mul_cancel_left₀ (Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr ht).ne')]

variable {a b : ℝ}

theorem Brownian.conditional_segment (h : Brownian μ W) (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ 1)
    {A : Set (ℝ → ℂ)} (mA : MeasurableSet A) (pA : μ (history W a ⁻¹' A) ≠ 0) :
    Brownian μ[|history W a in A] (segment W a b) := by
  let T (s : ℝ) := a + (b-a)*s
  have hp := sub_pos.mpr hab
  have hT : StrictMono T := fun _ _ hst => add_lt_add_right (mul_lt_mul_of_pos_left hst hp) _
  have h0 (s : ℝ) (hs : 0 ≤ s) : a ≤ T s := le_add_of_nonneg_right (mul_nonneg hp.le hs)
  have h1 (s : ℝ) (hs : s ≤ 1) : T s ≤ 1 :=
    (hT.monotone hs).trans (by simpa [T] using hb)
  have step {s t : ℝ} (hs : 0 ≤ s) (hst : s < t) (ht : t ≤ 1) :
      IndepFun (history (segment W a b) s) (segment W a b t - segment W a b s)
        μ[|history W a in A] ∧
      HasLaw (segment W a b t - segment W a b s) (planeNormal (t-s)) μ[|history W a in A] := by
    let j (p : ℝ → ℂ) (r : ℝ) := p (max 0 (min a r))
    let f (p : ℝ → ℂ) (r : ℝ) :=
      (Real.sqrt (b-a):ℂ)⁻¹ * (p (T (max 0 (min s r))) - p a)
    have mj : Measurable j := by unfold j; fun_prop
    have mf : Measurable f := by unfold f; fun_prop
    have ej : j ∘ history W (T s) = history W a := by
      funext ω r
      exact history_eval ⟨le_max_left ..,(max_le ha (min_le_left ..)).trans (h0 s hs)⟩ ω
    have ef : f ∘ history W (T s) = history (segment W a b) s := by
      funext ω r
      simp only [Function.comp_apply,f,history_eval (s:=a) ⟨ha,h0 s hs⟩,
        history_eval (s:=T (max 0 (min s r)))
          ⟨ha.trans (h0 _ (le_max_left ..)),hT.monotone (max_le hs (min_le_left ..))⟩]
      rfl
    have ed : segment W a b t - segment W a b s =
        (fun z : ℂ => (Real.sqrt (b-a):ℂ)⁻¹ * z) ∘ (W (T t) - W (T s)) := by
      funext ω
      simp [segment,T,mul_sub]
    have cp : history W (T s) ⁻¹' (j ⁻¹' A) = history W a ⁻¹' A := by rw [← preimage_comp,ej]
    have hi := h.indep (ha.trans (h0 s hs)) (hT hst) (h1 t ht)
    have hl := h.increment (ha.trans (h0 s hs)) (hT hst) (h1 t ht)
    have H := cond_step (h.history_meas (T s)) ((h.at_meas _).sub (h.at_meas _))
      hi hl (mj mA) (cp.symm ▸ pA) mf
    rw [cp,ef,show T t - T s = (b-a)*(t-s) by unfold T; ring] at H
    rw [ed]
    exact ⟨H.1.comp measurable_id (measurable_const.mul measurable_id),
      (scale_normal hp _).comp H.2⟩
  constructor
  · exact measurable_const.mul ((h.measurable.comp
      ((measurable_const.add (measurable_const.mul measurable_fst)).prodMk measurable_snd)).sub
        ((h.at_meas a).comp measurable_snd))
  · filter_upwards [h.continuous.filter_mono cond_absolutelyContinuous.ae_le] with ω hw
    exact continuousOn_const.mul ((hw.comp (f := T) (by unfold T; fun_prop)
      (fun s hs => ⟨ha.trans (h0 s hs.1),h1 s hs.2⟩)).sub continuousOn_const)
  · exact Filter.Eventually.of_forall (fun _ => by simp [segment])
  · exact fun hs hst ht => (step hs hst ht).1
  · exact fun hs hst ht => (step hs hst ht).2

theorem Brownian.segment (h : Brownian μ W) (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ 1) :
    Brownian μ (S0005.segment W a b) := by
  simpa using h.conditional_segment ha hab hb MeasurableSet.univ (by simp)

theorem Brownian.future_indep (h : Brownian μ W) (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ 1) :
    IndepFun (history W a) (history (S0005.segment W a b) 1) μ := by
  rw [indepFun_iff_measure_inter_preimage_eq_mul]
  intro A B mA mB
  by_cases hn : μ (history W a ⁻¹' A) = 0
  · rw [measure_inter_null_of_null_left _ hn,hn,zero_mul]
  let := cond_isProbabilityMeasure hn
  have hC := h.conditional_segment ha hab hb mA hn
  have hS := h.segment ha hab hb
  have e := congrArg (fun m => m B) (hC.path_law_unique hS)
  simp only [Measure.map_apply (hS.history_meas 1) mB] at e
  rw [←cond_mul_eq_inter ((h.history_meas a) mA),e,mul_comm]

theorem Brownian.reverse (h : Brownian μ W) : Brownian μ (S0005.reverse W) := by
  have hd (s t : ℝ) : S0005.reverse W t - S0005.reverse W s = W (1-s) - W (1-t) := by
    funext ω
    simp [S0005.reverse]
  constructor
  · exact ((h.at_meas 1).comp measurable_snd).sub (h.measurable.comp
      ((measurable_const.sub measurable_fst).prodMk measurable_snd))
  · filter_upwards [h.continuous] with ω hw
    exact continuousOn_const.sub (hw.comp (f := fun t => 1-t) (by fun_prop)
      (fun t ht => ⟨sub_nonneg.mpr ht.2,sub_le_self _ ht.1⟩))
  · exact Filter.Eventually.of_forall (fun _ => by simp [S0005.reverse])
  · intro s t hs hst ht
    rw [hd]
    rcases hs.eq_or_lt with rfl | hs'
    · have he : history (S0005.reverse W) 0 = fun _ _ => 0 := by
        funext ω r
        simp [history,S0005.reverse]
      rw [he]
      exact indepFun_const_left _ _
    have hi := h.future_indep (sub_nonneg.mpr (hst.le.trans ht))
      (sub_lt_self 1 hs') le_rfl
    let j (p : ℝ → ℂ) := p (1-s) - p (1-t)
    let f (p : ℝ → ℂ) (r : ℝ) :=
      (Real.sqrt s:ℂ) * (p 1 - p ((s-max 0 (min s r))/s))
    have hj : Measurable j := by unfold j; fun_prop
    have hf : Measurable f := by unfold f; fun_prop
    have ej : j ∘ history W (1-s) = W (1-s) - W (1-t) := by
      funext ω
      simp only [Function.comp_apply,j,Pi.sub_apply,
        history_eval (s:=1-s) ⟨sub_nonneg.mpr (hst.le.trans ht),le_rfl⟩,
        history_eval (s:=1-t) ⟨sub_nonneg.mpr ht,sub_le_sub_left hst.le 1⟩]
    have ef : f ∘ history (S0005.segment W (1-s) 1) 1 = history (S0005.reverse W) s := by
      funext ω r
      let x := max 0 (min s r)
      have hx : (s-x)/s ∈ Icc (0:ℝ) 1 :=
        ⟨div_nonneg (sub_nonneg.mpr (max_le hs (min_le_left ..))) hs,
         (div_le_one hs').mpr (sub_le_self _ (le_max_left ..))⟩
      dsimp [x] at hx
      simp only [Function.comp_apply,f,history_eval (s:=1) ⟨zero_le_one,le_rfl⟩,history_eval hx]
      simp only [S0005.segment,sub_sub_cancel,mul_one,sub_add_cancel,←mul_sub,
        mul_inv_cancel_left₀ (Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hs').ne'),
        sub_sub_sub_cancel_right]
      rw [mul_div_cancel₀ _ hs'.ne',show 1-s+(s-max 0 (min s r))=1-max 0 (min s r) by ring]
      rfl
    rw [←ej,←ef]
    exact (hi.comp hj hf).symm
  · intro s t hs hst ht
    rw [hd,← show (1-s)-(1-t)=t-s by ring]
    exact h.increment (sub_nonneg.mpr ht) (sub_lt_sub_left hst 1) (sub_le_self _ hs)

#print axioms Brownian.future_indep
#print axioms Brownian.reverse
end KiwiLean.S0005
