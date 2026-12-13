import KiwiLean.P5a.TinyWindow
import KiwiLean.P5a.UpperReduction
import KiwiLean.P5a.CrossingFresh
import Mathlib.Probability.Independence.CharacteristicFunction

/-! Free displacement estimates in the actual walk notation.
In particular, the all-time global bound has exactly the factor
required by the fresh_joint argument, including degenerate windows. -/
namespace KiwiLean.P5a
open Filter MeasureTheory ProbabilityTheory Finset Set Tiny
open scoped ENNReal

noncomputable section
set_option maxHeartbeats 1000000

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {X : ℕ → Ω → ℝ}

theorem IID.sumLaw (h : IID X μ) (n : ℕ) :
    μ.map (fun ω => walk (sample X ω) n) = Tiny.sumLaw (μ.map (X 0)) n := by
  have : IsProbabilityMeasure μ := h.indep.isProbabilityMeasure
  have : IsProbabilityMeasure (μ.map (X 0)) :=
    (Measure.isProbabilityMeasure_map_iff (h.meas 0).aemeasurable).mpr inferInstance
  apply Measure.ext_of_charFun
  funext t
  change charFun (μ.map (fun ω => ∑ i ∈ range n, X i ω)) t = _
  rw [(h.indep.restrict _).charFun_map_fun_finsetSum_eq_prod
    (fun i _ => (h.meas i).aemeasurable),char_sum]
  have he (i : ℕ) : μ.map (X i) = μ.map (X 0) := (h.law i 0).map_eq
  simp only [Finset.prod_apply,he,prod_const,card_range]

theorem CenteredWalk.bounded_law (h : CenteredWalk X μ) {D : ℝ≥0∞}
    (hd : ∀ U : Set ℝ, MeasurableSet U → μ (X 0 ⁻¹' U) ≤ D * volume U) :
    μ.map (X 0) ≤ D • volume ∧ (∫ x, x ∂μ.map (X 0)) = 0 ∧
    0 < ∫ x, x^2 ∂μ.map (X 0) := by
  refine ⟨Measure.le_iff.2 (fun U hU => ?_),?_,?_⟩
  · rw [Measure.map_apply (h.meas 0) hU,Measure.smul_apply,smul_eq_mul]
    exact hd U hU
  · rw [integral_map (h.meas 0).aemeasurable (by fun_prop)]
    exact h.centered
  · rw [integral_map (h.meas 0).aemeasurable (by fun_prop)]
    exact h.variance

private theorem fixedWindow {ν : Measure ℝ} [IsProbabilityMeasure ν] {D : ℝ≥0∞}
    (hν : ν ≤ D • volume) (hD : D ≠ ∞)
    (hm : (∫ x, x ∂ν) = 0) (hv : 0 < ∫ x, x^2 ∂ν) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 0 < n → ∀ a b : ℝ, a ≤ b →
      (Tiny.sumLaw ν n).real (Icc a b) ≤ C * ((b-a)/√n) := by
  obtain ⟨_,K,_,hk,hu,_⟩ := tiny_windows hν hD hm hv (A := 1) zero_lt_one
  refine ⟨K/2,by positivity,fun n hn a b hab => ?_⟩
  rcases hab.eq_or_lt with he|hl
  · subst b
    have hac : Tiny.sumLaw ν n ≪ volume := by
      obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
      rw [Tiny.sumLaw,Measure.conv_comm]
      exact Measure.conv_absolutelyContinuous (Measure.absolutelyContinuous_of_le_smul hν)
    simp [measureReal_def,hac (measure_singleton a)]
  · let f := (Icc a b).indicator (1 : ℝ → ℝ)
    have hi : Integrable f (Tiny.sumLaw ν n) :=
      (integrable_const (1 : ℝ)).indicator measurableSet_Icc
    have hf (x : ℝ) : f x ≤ 1 := by
      by_cases hx : x ∈ Icc a b
      · simp [f,hx]
      · simp [f,hx]
    have ho (x : ℝ) (hx : (b-a)/2 < |x-(a+b)/2|) : f x = 0 := by
      apply Set.indicator_of_notMem
      intro h
      obtain ⟨h₁,h₂⟩ := h
      exact (not_le.mpr hx) (abs_le.mpr ⟨by linarith,by linarith⟩)
    rw [← integral_indicator_one measurableSet_Icc]
    exact (hu n hn ((b-a)/2) (by linarith) ((a+b)/2) f hi hf ho).trans_eq (by ring)

/-- The displacement may use more than one observation per slot.
The lag comparison for j-i slots therefore remains valid at every
positive multiple, in particular on the even-time band. -/
theorem CenteredWalk.fresh_window (h : CenteredWalk X μ)
    (hd : ∃ D : ℝ≥0∞, D ≠ ∞ ∧ ∀ U : Set ℝ, MeasurableSet U →
      μ (X 0 ⁻¹' U) ≤ D * volume U) :
    ∃ K : ℝ, 0 < K ∧ ∀ i j n : ℕ, i < j → j-i ≤ n → ∀ a b : ℝ, a ≤ b →
      μ.real ((fun ω => walk (sample X ω) n) ⁻¹' Icc a b) ≤
        K * Crossing.lag i j * volume.real (Icc a b) := by
  have : IsProbabilityMeasure μ := h.indep.isProbabilityMeasure
  have : IsProbabilityMeasure (μ.map (X 0)) :=
    (Measure.isProbabilityMeasure_map_iff (h.meas 0).aemeasurable).mpr inferInstance
  obtain ⟨D,hD,hd⟩ := hd
  obtain ⟨hμ,hm,hv⟩ := h.bounded_law hd
  obtain ⟨K,hK,hu⟩ := fixedWindow hμ hD hm hv
  refine ⟨K,hK,fun i j n hij hn a b hab => ?_⟩
  have hp := Nat.sub_pos_of_lt hij
  have hs : (√(j-i:ℕ):ℝ) ≤ √n := Real.sqrt_le_sqrt (by exact_mod_cast hn)
  have he := (hu n (hp.trans_le hn) a b hab)
  rw [← h.toIID.sumLaw n,measureReal_def,
    Measure.map_apply (show Measurable (fun ω => walk (sample X ω) n) from
      (measurable_walk n).comp h.toIID.sample_meas) measurableSet_Icc] at he
  rw [Real.volume_real_Icc_of_le hab,Crossing.lag]
  refine he.trans ((mul_le_mul_of_nonneg_left
    (div_le_div₀ (sub_nonneg.mpr hab) le_rfl (by positivity) hs) hK.le).trans_eq ?_)
  ring

/-- Eventual central lower estimate for actual open windows, with no
lower bound on their positive lengths. -/
theorem CenteredWalk.central_window (h : CenteredWalk X μ)
    (hd : ∃ D : ℝ≥0∞, D ≠ ∞ ∧ ∀ U : Set ℝ, MeasurableSet U →
      μ (X 0 ⁻¹' U) ≤ D * volume U) {A : ℝ} (hA : 0 < A) :
    ∃ k : ℝ, 0 < k ∧ ∀ᶠ n : ℕ in atTop, ∀ a b : ℝ,
      -(A*√n) ≤ a → a < b → b ≤ A*√n →
      k * ((b-a)/√n) ≤ μ.real ((fun ω => walk (sample X ω) n) ⁻¹' Ioo a b) := by
  have : IsProbabilityMeasure μ := h.indep.isProbabilityMeasure
  have : IsProbabilityMeasure (μ.map (X 0)) :=
    (Measure.isProbabilityMeasure_map_iff (h.meas 0).aemeasurable).mpr inferInstance
  obtain ⟨D,hD,hd⟩ := hd
  obtain ⟨hμ,hm,hv⟩ := h.bounded_law hd
  obtain ⟨k,_,hk,_,_,hl⟩ := tiny_windows hμ hD hm hv hA
  refine ⟨k/2,by positivity,?_⟩
  filter_upwards [hl] with n hn
  intro a b ha hab hb
  let f := (Ioo a b).indicator (1 : ℝ → ℝ)
  have hi : Integrable f (Tiny.sumLaw (μ.map (X 0)) n) :=
    (integrable_const (1 : ℝ)).indicator measurableSet_Ioo
  have hf (x : ℝ) : 0 ≤ f x := Set.indicator_nonneg (fun _ _ => zero_le_one) x
  have ho (x : ℝ) (hx : |x-(a+b)/2| < (b-a)/2) : f x = 1 := by
    obtain ⟨h₁,h₂⟩ := abs_lt.mp hx
    exact Set.indicator_of_mem (show x ∈ Ioo a b from ⟨by linarith,by linarith⟩) _
  have H := hn ((b-a)/2) (by linarith) (by linarith) ((a+b)/2)
    (abs_le.mpr ⟨by linarith,by linarith⟩) f hi hf ho
  unfold f at H
  rw [integral_indicator_one measurableSet_Ioo,← h.toIID.sumLaw n,measureReal_def,
    Measure.map_apply (show Measurable (fun ω => walk (sample X ω) n) from
      (measurable_walk n).comp h.toIID.sample_meas) measurableSet_Ioo] at H
  rw [show k/2*((b-a)/√n) = k*((b-a)/2/√n) by ring]
  exact H

#print axioms CenteredWalk.fresh_window
#print axioms CenteredWalk.central_window
end
end KiwiLean.P5a
