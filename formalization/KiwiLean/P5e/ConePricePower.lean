import KiwiLean.P5e.ConeStrip

/-! A single conserved positive price implies the sharp two-sided
survival power. The price is normalized to one at the starting point.
This is a conditional reduction, not a spectral existence theorem. -/
namespace KiwiLean.P5e.Cone
open MeasureTheory Metric Real Set Filter
open scoped ENNReal
noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E]
    [OpensMeasurableSpace E] [ProperSpace E]
    {ν : Measure E} [Measure.InnerRegularCompactLTTop ν] [IsFiniteMeasureOnCompacts ν]
    {K : Set E} {μ : ℝ → Measure E} [∀ t, IsFiniteMeasure (μ t)]
    {D p : ℝ} {f : E → ℝ}

theorem KernelBounds.of_price (h : KernelBounds K ν μ D) (hc : IsClosed K)
    (hp : 0 < p) (hp' : p < 2)
    (hf : Continuous f) (hn : ∀ z, 0 ≤ f z) (hg : ∀ z ∈ Kᶜ, 0 < f z)
    {A : ℝ} (ha : 0 < A) (hl : ∀ z, f z ≤ A*(1+‖z‖))
    (hi : ∀ t, 1 ≤ t → Integrable f (μ t))
    (hprice : ∀ t, 1 ≤ t → t^(p/2)*(∫ z, f z ∂μ t) = 1) :
    ExitPower p (fun t ↦ (μ t).real univ) := by
  let b := (2:ℝ)^(p/2)
  let w := fun t : ℝ ↦ t^(p/2)
  let U := fun t : ℝ ↦ w t*(μ t).real univ
  let V := fun t : ℝ ↦ w t*(∫ z, ‖z‖^2 ∂μ t)
  have hd := h.pos
  have hb : 0 < b := by unfold b; positivity
  have hb' : b < 2 := by
    exact (rpow_lt_rpow_of_exponent_lt (by norm_num : (1:ℝ) < 2)
      (by linarith : p/2 < 1)).trans_eq (rpow_one _)
  have hw (t : ℝ) (ht : 1 ≤ t) : 0 ≤ w t := rpow_nonneg (zero_le_one.trans ht) _
  have hx (t : ℝ) (ht : 1 ≤ t) : w (2*t) = b*w t :=
    mul_rpow (by norm_num) (zero_le_one.trans ht)
  refine bootstrap (U := U) (V := V) hd hb hb' ?_ ?_ ?_ ?_
  · intro t ht ht'
    have hm : w t ≤ b := rpow_le_rpow (zero_le_one.trans ht) ht' (by positivity)
    have hv : (∫ z, ‖z‖^2 ∂μ t) ≤ D := by
      exact (le_mul_of_one_le_left (integral_nonneg (fun _ ↦ sq_nonneg _)) ht).trans
        (h.base t ht ht')
    refine ⟨(mul_le_of_le_one_right (hw t ht) (h.subprob t (zero_lt_one.trans_le ht))).trans hm,?_⟩
    rw [mul_comm D b]
    exact (mul_le_mul_of_nonneg_left hv (hw t ht)).trans (mul_le_mul_of_nonneg_right hm hd.le)
  · intro t ht
    have hh := h.step t ht
    unfold second at hh
    have ht' := zero_lt_one.trans_le ht
    unfold V U
    rw [hx t ht]
    apply le_of_mul_le_mul_left _ ht'
    linarith only [mul_le_mul_of_nonneg_left hh (mul_nonneg hb.le (hw t ht))]
  · intro δ hδ
    obtain ⟨B,hB,hB',hvol,m,hm,hc'⟩ :=
      strip_cover (ν := ν) hc hf hg hδ (by positivity : 0 < δ/(b*D))
    refine ⟨1/m,fun t ht ↦ ?_⟩
    have ht' : 1 ≤ 2*t := by linarith
    have hs := strip_mass hδ hm hn (hi _ ht') (h.int _ ht') B hc'
    rw [h.outside _ ht'] at hs
    have hh : w (2*t)*(μ (2*t)).real B ≤ δ*U t := by
      have hh := h.last _ ht' B hB hB'
      rw [mul_div_cancel_left₀ _ (by norm_num : (2:ℝ) ≠ 0)] at hh
      refine (mul_le_mul_of_nonneg_left hh (hw _ ht')).trans ?_
      rw [hx t ht]
      have hcap : b*D*ν.real B ≤ δ := by rw [mul_comm]; exact (le_div_iff₀ (by positivity)).mp hvol
      unfold U
      linarith only [mul_le_mul_of_nonneg_right hcap
        (mul_nonneg (hw t ht) (measureReal_nonneg (μ := μ t) (s := univ)))]
    have hy : w (2*t) * ((∫ z, f z ∂μ (2*t))/m) = 1/m := by
      rw [← mul_div_assoc]
      exact congrArg (· / m) (hprice _ ht')
    have hz := mul_le_mul_of_nonneg_left hs (hw _ ht')
    rw [mul_add,mul_add _ ((μ (2*t)).real B),hy] at hz
    unfold U at hh ⊢
    unfold V
    linarith only [hz,hh]
  · intro δ hδ
    refine ⟨A+A^2/(4*δ),by positivity,fun t ht ↦ ?_⟩
    have hh := mul_le_mul_of_nonneg_left (price_mass hδ hl (hi _ ht) (h.int _ ht)) (hw t ht)
    rw [← hprice t ht]
    unfold U V
    change w t * _ ≤ _
    linarith only [hh]

#print axioms KernelBounds.of_price
end
end KiwiLean.P5e.Cone
