import KiwiLean.P5e.ConeSurvival

/-! Compact-reserve estimate (1) of the general cone argument.
The only survival-tail hypothesis is the unconditioned exit comparison. -/
namespace KiwiLean.P5e.Cone
open MeasureTheory Metric Real Set Filter
open scoped ENNReal NNReal
noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E]
    [OpensMeasurableSpace E] {K : Set E}

private theorem moment_remove {ρ : Measure E} [IsFiniteMeasure ρ]
    {w c M A : ℝ} (hw : 0 ≤ w) (ha : 0 < A) (ha' : M ≤ A^2*(c/2))
    (hi : Integrable (fun z : E ↦ ‖z‖^2) ρ) (hs : c ≤ w*ρ.real Kᶜ)
    (ht : w * (∫ z, ‖z‖^2 ∂ρ) ≤ M) :
    c/2 ≤ w*ρ.real (Kᶜ ∩ closedBall 0 A) := by
  have hh := mul_meas_ge_le_integral_of_nonneg
    (Eventually.of_forall (fun z ↦ sq_nonneg ‖z‖)) hi (A^2)
  have he : Kᶜ \ closedBall 0 A ⊆ {z : E | A^2 ≤ ‖z‖^2} := by
    intro z hz
    have hu : A < ‖z‖ := by simpa [mem_closedBall] using hz.2
    exact pow_le_pow_left₀ ha.le hu.le 2
  have hx : w*ρ.real (Kᶜ \ closedBall 0 A) ≤ c/2 := by
    apply le_of_mul_le_mul_left _ (sq_pos_of_pos ha)
    rw [mul_left_comm]
    exact (mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_left
      (measureReal_mono he) (sq_nonneg A)).trans hh) hw).trans (ht.trans ha')
  have hy := measureReal_sdiff_add_inter (μ := ρ) (s := Kᶜ)
    (show MeasurableSet (closedBall (0:E) A) from measurableSet_closedBall)
  rw [← hy,mul_add] at hs
  linarith only [hs,hx]

variable [ProperSpace E] {ν : Measure E} [Measure.InnerRegularCompactLTTop ν]
    [IsFiniteMeasureOnCompacts ν] {μ : ℝ → Measure E} [∀ t, IsFiniteMeasure (μ t)]
    {D p : ℝ}

theorem KernelBounds.reserve (h : KernelBounds K ν μ D) (hc : IsClosed K)
    (hp : 0 < p) (hp' : p < 2) (he : ExitPower p (fun t ↦ (μ t).real univ)) :
    ∃ H ⊆ Kᶜ, IsCompact H ∧ ∃ c > (0:ℝ), ∀ R : ℝ, 1 ≤ R →
      c/R^p ≤ (μ (R^2)).real H := by
  obtain ⟨c,hc',M,hM,L,hL,hb⟩ := h.weighted hp hp' he
  let A := 1 + M/(c/2)
  have ha : 0 < A := by unfold A; positivity
  have ha' : M ≤ A^2*(c/2) := by
    apply (div_le_iff₀ (by positivity : 0 < c/2)).mp
    have he' : M/(c/2) ≤ A := le_add_of_nonneg_left zero_le_one
    have ha₁ : 1 ≤ A := le_add_of_nonneg_right (by positivity)
    rw [sq]
    exact he'.trans (le_mul_of_one_le_left ha.le ha₁)
  let W := fun i : Set.Ici (1:ℝ) ↦ (i.val^(p/2)).toNNReal • μ i.val
  have hw (i : Set.Ici (1:ℝ)) (B : Set E) : (W i).real B = i.val^(p/2)*(μ i.val).real B := by
    have h₁ : 0 < i.val := zero_lt_one.trans_le (show (1:ℝ) ≤ i.val from i.property)
    rw [show W i = (i.val^(p/2)).toNNReal • μ i.val from rfl,measureReal_nnreal_smul_apply,
      Real.coe_toNNReal _ (by positivity)]
  let A₀ := Kᶜ ∩ closedBall 0 A
  have hm : MeasurableSet A₀ := hc.measurableSet.compl.inter measurableSet_closedBall
  have hf : ν A₀ ≠ ∞ := measure_ne_top_of_subset inter_subset_right measure_closedBall_lt_top.ne
  have hl (i : Set.Ici (1:ℝ)) : c/2 ≤ (W i).real A₀ := by
    rw [hw]
    obtain ⟨hs,ht,_⟩ := hb i.val i.property
    exact moment_remove (rpow_nonneg (zero_le_one.trans (show (1:ℝ) ≤ i.val from i.property)) _) ha ha'
      (h.int i.val i.property) hs ht
  have hu (i : Set.Ici (1:ℝ)) : ∀ B ⊆ A₀, MeasurableSet B → (W i).real B ≤ L*ν.real B := by
    intro B hBA hB
    rw [hw]
    exact (hb i.val i.property).2.2 B hB (measure_ne_top_of_subset hBA hf)
  obtain ⟨H,hH,hk,hl'⟩ := compact_mass W hm hf (by positivity) hL hl hu
  refine ⟨H,hH.trans inter_subset_left,hk,c/2/2,by positivity,fun R hR ↦ ?_⟩
  have hr := zero_lt_one.trans_le hR
  let i : Set.Ici (1:ℝ) := ⟨R^2,one_le_pow₀ hR⟩
  have hh : (R^2)^(p/2) = R^p := by
    rw [← rpow_natCast,← rpow_mul hr.le,show ((2:ℕ):ℝ)*(p/2) = p by push_cast; ring]
  apply (div_le_iff₀ (by positivity : 0 < R^p)).mpr
  rw [mul_comm,← hh,← show (W i).real H = (R^2)^(p/2)*(μ (R^2)).real H from hw i H]
  exact hl' i

#print axioms KernelBounds.reserve
end
end KiwiLean.P5e.Cone
