import KiwiLean.P4a.KernelCompose
import Mathlib.MeasureTheory.Function.LpOrder

/-! Lift the nonnegative-price composition identity to real L² operators.
The same formulation applies to all versions of an a.e. density. -/
namespace KiwiLean.P4a
open Set MeasureTheory ProbabilityTheory Filter
open scoped ENNReal
noncomputable section

variable {S : Type} [MeasurableSpace S] {ν : Measure S}
    {K L M : S × S → ℝ} {T U V : Lp ℝ 2 ν →L[ℝ] Lp ℝ 2 ν}

structure KernelAction (ν : Measure S) (K : S × S → ℝ)
    (T : Lp ℝ 2 ν →L[ℝ] Lp ℝ 2 ν) : Prop where
  meas : Measurable K
  nonneg : ∀ᵐ p ∂ν.prod ν, 0 ≤ K p
  row : ∀ f : Lp ℝ 2 ν, ∀ᵐ x ∂ν, Integrable (fun y ↦ K (x,y) * f y) ν ∧
    T f x = ∫ y, K (x,y) * f y ∂ν

def liftPos (f : Lp ℝ 2 ν) (x : S) := ENNReal.ofReal (f x)

theorem liftPos_meas (f : Lp ℝ 2 ν) : Measurable (liftPos f) :=
  (Lp.stronglyMeasurable f).measurable.ennreal_ofReal

variable [IsFiniteMeasure ν]

theorem KernelAction.pos_price (h : KernelAction ν K T) {f : Lp ℝ 2 ν} (hf : 0 ≤ f) :
    0 ≤ T f ∧ liftPos (T f) =ᵐ[ν] price ν K (liftPos f) := by
  have he : ∀ᵐ x ∂ν, 0 ≤ T f x ∧ liftPos (T f) x = price ν K (liftPos f) x := by
    filter_upwards [h.row f,Measure.ae_ae_of_ae_prod h.nonneg] with x hx hK
    have hn : 0 ≤ᵐ[ν] (fun y ↦ K (x,y) * f y) := by
      filter_upwards [hK,(Lp.coeFn_nonneg f).mpr hf] with y hy hf'
      exact mul_nonneg hy hf'
    unfold liftPos price
    rw [hx.2,ofReal_integral_eq_lintegral_ofReal hx.1 hn]
    refine ⟨integral_nonneg_of_ae hn,lintegral_congr_ae ?_⟩
    filter_upwards [hK] with y hy
    exact ENNReal.ofReal_mul hy
  exact ⟨(Lp.coeFn_nonneg _).mp (he.mono fun _ hx ↦ hx.1),he.mono fun _ hx ↦ hx.2⟩

theorem KernelAction.compose (h : KernelAction ν K T) (h' : KernelAction ν L U)
    (h'' : KernelAction ν M V)
    (hc : ∀ f : S → ℝ≥0∞, Measurable f →
      price ν M f =ᵐ[ν] price ν K (price ν L f)) :
    V = T.comp U := by
  have he (f : Lp ℝ 2 ν) (hf : 0 ≤ f) : V f = T (U f) := by
    obtain ⟨hf',hl⟩ := h'.pos_price hf
    obtain ⟨hv,hm⟩ := h''.pos_price hf
    obtain ⟨ht,hk⟩ := h.pos_price hf'
    have hq : price ν K (liftPos (U f)) = price ν K (price ν L (liftPos f)) := by
      funext x
      exact lintegral_congr_ae (EventuallyEq.rfl.mul hl)
    rw [hq] at hk
    have he' := (hm.trans (hc _ (liftPos_meas f))).trans hk.symm
    apply Lp.ext
    filter_upwards [he',(Lp.coeFn_nonneg _).mpr hv,(Lp.coeFn_nonneg _).mpr ht]
      with x hx hx' hx''
    exact (ENNReal.ofReal_eq_ofReal_iff hx' hx'').mp hx
  apply ContinuousLinearMap.ext
  intro f
  have hp (x : Lp ℝ 2 ν) : 0 ≤ Lp.posPart x :=
    (Lp.coeFn_nonneg _).mp ((Lp.coeFn_posPart x).mono fun _ hx ↦ (le_max_right _ _).trans_eq hx.symm)
  have he' : f = Lp.posPart f - Lp.posPart (-f) := by
    apply Lp.ext
    filter_upwards [Lp.coeFn_sub (Lp.posPart f) (Lp.posPart (-f)),Lp.coeFn_posPart f,
      Lp.coeFn_posPart (-f),Lp.coeFn_neg f] with x h₁ h₂ h₃ h₄
    rw [h₁,Pi.sub_apply,h₂,h₃,h₄,Pi.neg_apply]
    by_cases h : 0 ≤ f x
    · simp [max_eq_left h,max_eq_right (neg_nonpos.mpr h)]
    simp [max_eq_right (le_of_not_ge h),max_eq_left (neg_nonneg.mpr (le_of_not_ge h))]
  rw [he',map_sub,map_sub,he _ (hp f),he _ (hp (-f))]
  rfl

#print axioms KernelAction.compose
end
end KiwiLean.P4a
