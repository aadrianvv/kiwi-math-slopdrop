import KiwiLean.S0005.ModeMeasurable

/-! # Gaussian marginal laws and moment bounds for planar Brownian motion -/
noncomputable section
namespace KiwiLean.S0005
open Set ProbabilityTheory MeasureTheory
set_option autoImplicit false

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {W : ℝ → Ω → ℂ}

@[fun_prop] theorem planeStep_meas (t : ℝ) : Measurable (planeStep t) := by
  unfold planeStep
  fun_prop

theorem planeStep_law (t : ℝ) : HasLaw (planeStep t) (planeNormal t) normalPair :=
  ⟨(planeStep_meas t).aemeasurable,rfl⟩

theorem Brownian.law_eval (h : Brownian μ W) {t : ℝ} (ht : 0 < t) (h1 : t ≤ 1) :
    HasLaw (W t) (planeNormal t) μ := by
  have he := h.increment le_rfl ht h1
  rw [sub_zero] at he
  refine he.congr ?_
  filter_upwards [h.start] with ω hω
  simp [hω]

theorem Brownian.nonzero (h : Brownian μ W) {t : ℝ} (ht : 0 < t) (h1 : t ≤ 1) :
    ∀ᵐ ω ∂μ, W t ω ≠ 0 := by
  have hm : Measurable (fun z : ℂ => z ≠ 0) := measurableSet_setOfPred.mp
    (measurableSet_singleton (0:ℂ)).compl
  rw [(h.law_eval ht h1).ae_iff hm, ← (planeStep_law t).ae_iff hm]
  have hr : ∀ᵐ x ∂gaussianReal 0 1, x ≠ 0 :=
    (gaussianReal_absolutelyContinuous 0 one_ne_zero).ae_le (show ∀ᵐ x ∂(volume : Measure ℝ), x ≠ 0 by simp [ae_iff])
  have hf : MeasurePreserving Prod.fst normalPair (gaussianReal 0 1) := measurePreserving_fst
  filter_upwards [hf.quasiMeasurePreserving.ae hr] with p hp
  apply mul_ne_zero (Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr ht).ne')
  intro he
  exact hp (by simpa using congrArg Complex.re he)

theorem planeStep_moment (m : ℕ) :
    Integrable (fun p => ‖planeStep 1 p‖ ^ m) normalPair := by
  have hi : MemLp id m (gaussianReal 0 1) := memLp_id_gaussianReal' _ (by simp)
  have hf : MemLp Prod.fst m normalPair := hi.comp_measurePreserving measurePreserving_fst
  have hs : MemLp Prod.snd m normalPair := hi.comp_measurePreserving measurePreserving_snd
  apply MemLp.integrable_norm_pow'
  refine (hf.norm.add hs.norm).of_le (planeStep_meas 1).aestronglyMeasurable ?_
  filter_upwards with p
  simp only [Pi.add_apply,planeStep,Real.sqrt_one,Complex.ofReal_one,one_mul]
  refine (norm_add_le _ _).trans ?_
  simpa [Real.norm_eq_abs] using le_abs_self (|p.1| + |p.2|)

def PowerBounds (μ : Measure Ω) (F : ℝ → Ω → ℂ) : Prop :=
  ∀ m : ℕ, ∃ C : ℝ, ∀ t ∈ Icc (0:ℝ) 1,
    Integrable (fun ω => ‖F t ω‖ ^ m) μ ∧ (∫ ω, ‖F t ω‖ ^ m ∂μ) ≤ C

theorem Brownian.terminalBounds [IsProbabilityMeasure μ] (h : Brownian μ W) (a : Mode) :
    PowerBounds μ (fun t ω => a.H (W t ω)) := by
  intro m
  let f (z : ℂ) := ‖a.H z‖ ^ m
  let g (p : ℝ × ℝ) := ‖planeStep 1 p‖ ^ (2*a.p*m)
  have hg : Integrable g normalPair := planeStep_moment _
  have hf : Measurable f := a.measurable_H.norm.pow_const m
  refine ⟨max (f 0) (∫ p, g p ∂normalPair), fun t ht => ?_⟩
  change Integrable (f ∘ W t) μ ∧ (∫ ω, (f ∘ W t) ω ∂μ) ≤ _
  rcases ht.1.eq_or_lt with rfl | ht'
  · have he : f ∘ W 0 =ᵐ[μ] fun _ => f 0 := by
      filter_upwards [h.start] with ω hω
      simp [hω]
    rw [integral_congr_ae he]
    exact ⟨(integrable_const _).congr he.symm, by simp⟩
  have hb (p : ℝ × ℝ) : ‖(f ∘ planeStep t) p‖ ≤ g p := by
    have hc : ‖planeStep t p‖ ≤ ‖planeStep 1 p‖ := by
      simp only [planeStep,norm_mul,Complex.norm_real,Real.norm_eq_abs,
        abs_of_nonneg (Real.sqrt_nonneg _)]
      exact mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt ht.2) (norm_nonneg _)
    simp only [Function.comp_apply,f,g,Real.norm_eq_abs,abs_of_nonneg (show 0 ≤ ‖a.H _‖ ^ m by positivity)]
    rw [pow_mul]
    exact pow_le_pow_left₀ (norm_nonneg _) ((norm_harmonic_le _ _ _).trans
      (pow_le_pow_left₀ (norm_nonneg _) hc _)) _
  have hi : Integrable (f ∘ planeStep t) normalPair :=
    hg.mono' (hf.comp (planeStep_meas t)).aestronglyMeasurable (Filter.Eventually.of_forall hb)
  have hi' : Integrable f (planeNormal t) :=
    (integrable_map_measure hf.aestronglyMeasurable (planeStep_meas t).aemeasurable).mpr hi
  refine ⟨(h.law_eval ht' ht.2).integrable_comp hi', ?_⟩
  rw [(h.law_eval ht' ht.2).integral_comp hi'.aestronglyMeasurable,
    ← (planeStep_law t).integral_comp hi'.aestronglyMeasurable]
  exact (integral_mono hi hg (fun p => (le_abs_self _).trans (hb p))).trans (le_max_right ..)

#print axioms Brownian.nonzero
#print axioms Brownian.terminalBounds
end KiwiLean.S0005
