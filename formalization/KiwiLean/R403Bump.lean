import KiwiLean.R403BandSpace

/-!
# R403: small continuous bumps with transform nonvanishing on a compact set

We use a tent, rather than a smooth bump; continuity and compact support
are sufficient. The tube lemma makes the real part of every Fourier
character on the prescribed compact band positive throughout one
neighbourhood of zero.
-/

open Filter MeasureTheory Set TopologicalSpace Topology FourierTransform
open scoped ENNReal lp ComplexInnerProductSpace Classical
noncomputable section
namespace KiwiLean.R403.Band

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]
    {K : Set E}

omit [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] in
lemma positive_tube (hK : IsCompact K) : ∃ r : ℝ, 0 < r ∧
    ∀ x ∈ K, ∀ v : E, ‖v‖ < r → 0 < (𝐞 (-inner ℝ v x) : ℂ).re := by
  let U := {z : E × E | 0 < (𝐞 (-inner ℝ z.1 z.2) : ℂ).re}
  have ho : IsOpen U := by
    apply isOpen_lt continuous_const
    exact Complex.continuous_re.comp (continuous_subtype_val.comp
      (Real.continuous_fourierChar.comp (continuous_fst.inner (𝕜 := ℝ) continuous_snd).neg))
  have hs : ({0} : Set E) ×ˢ K ⊆ U := by
    rintro ⟨v,x⟩ ⟨hv, _⟩
    change v = 0 at hv
    simp [U, hv]
  obtain ⟨A, D, ha, _, hz, he, hu⟩ := generalized_tube_lemma isCompact_singleton hK ho hs
  obtain ⟨r, hr, h⟩ := Metric.mem_nhds_iff.mp (ha.mem_nhds (hz (mem_singleton _)))
  exact ⟨r, hr, fun x hx v hv ↦ hu (show (v,x) ∈ A ×ˢ D from
    ⟨h (by rwa [Metric.mem_ball, dist_zero_right]), he hx⟩)⟩

/-- An arbitrarily small bump with nonzero Fourier transform on K. -/
theorem tent (hK : IsCompact K) {d : ℝ} (hd : 0 < d) :
    ∃ b : E → ℂ, Continuous b ∧ HasCompactSupport b ∧ b 0 ≠ 0 ∧
      (∀ v, d ≤ ‖v‖ → b v = 0) ∧ (∀ x ∈ K, 𝓕 b x ≠ 0) := by
  obtain ⟨r, hr, ht⟩ := positive_tube hK
  let a := min d r
  have ha : 0 < a := lt_min hd hr
  let b (v : E) := ((max 0 (a - ‖v‖) : ℝ) : ℂ)
  have hc : Continuous b := by unfold b; fun_prop
  have hz (v : E) (hv : a ≤ ‖v‖) : b v = 0 := by
    simp [b, max_eq_left (sub_nonpos.mpr hv)]
  have hs : HasCompactSupport b := by
    apply HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : E) a)
    intro v hv
    rw [Metric.mem_closedBall, dist_zero_right]
    exact le_of_not_gt fun h ↦ hv (hz v h.le)
  have h₀ : b 0 ≠ 0 := by simp [b, max_eq_right ha.le, ha.ne']
  refine ⟨b, hc, hs, h₀, fun v hv ↦ hz v ((min_le_left _ _).trans hv), ?_⟩
  intro x hx
  let f (v : E) := (𝐞 (-inner ℝ v x) : ℂ) * b v
  have hf : Continuous f :=
    (continuous_subtype_val.comp (Real.continuous_fourierChar.comp
      (continuous_id.inner (𝕜 := ℝ) continuous_const).neg)).mul hc
  have hi : Integrable f := hf.integrable_of_hasCompactSupport
    (hs.mono (by intro v hv he; exact hv (by simp [f, he])))
  have hn : 0 ≤ (fun v ↦ (f v).re) := by
    intro v
    change (0 : ℝ) ≤ (f v).re
    by_cases h : a ≤ ‖v‖
    · simp [f, hz v h]
    have hv := ht x hx v ((lt_of_not_ge h).trans_le (min_le_right _ _))
    simp only [f, b, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
    exact mul_nonneg hv.le (le_max_left _ _)
  have hu : (f 0).re ≠ 0 := by simp [f, b, max_eq_right ha.le, ha.ne']
  have hp := integral_pos_of_integrable_nonneg_nonzero (Complex.continuous_re.comp hf) hi.re hn hu
  have he : 𝓕 b x = ∫ v, f v := by simp [Real.fourier_eq, f, Circle.smul_def]
  change 0 < ∫ v, RCLike.re (f v) at hp
  rw [integral_re hi, ← he] at hp
  intro hn'
  rw [hn', map_zero] at hp
  exact lt_irrefl _ hp

/-- Make the physical bump a unit L² vector, retaining all support and
nonvanishing properties. -/
theorem unit_tent (hK : IsCompact K) {d : ℝ} (hd : 0 < d) :
    ∃ b : E → ℂ, Continuous b ∧ HasCompactSupport b ∧
      (eLpNorm b 2 volume).toReal = 1 ∧ (∀ v, d ≤ ‖v‖ → b v = 0) ∧
      (∀ x ∈ K, 𝓕 b x ≠ 0) := by
  obtain ⟨b, hc, hs, h₀, hz, hne⟩ := tent hK hd
  have hb : MemLp b 2 volume := hc.memLp_of_hasCompactSupport hs
  let u := hb.toLp b
  have hu : u ≠ 0 := by
    intro h
    have hu' : ⇑u =ᵐ[volume] b := hb.coeFn_toLp
    rw [h] at hu'
    have he : b = fun _ ↦ 0 := Measure.eq_of_ae_eq (hu'.symm.trans (Lp.coeFn_zero ℂ 2 volume)) hc
      continuous_const
    exact h₀ (congrFun he _)
  let c : ℂ := ↑‖u‖⁻¹
  have hc' : c ≠ 0 := by simp [c, hu]
  refine ⟨c • b, continuous_const.smul hc, hs.smul_left, ?_,
    fun v hv ↦ by simp [hz v hv], ?_⟩
  · rw [← Lp.norm_toLp _ (hb.const_smul c), MemLp.toLp_const_smul, norm_smul]
    change ‖c‖ * ‖u‖ = 1
    simp [c, hu]
  · intro x hx
    have he : 𝓕 (c • b) x = c * 𝓕 b x := by
      rw [Real.fourier_eq, Real.fourier_eq, ← integral_const_mul]
      apply integral_congr_ae
      refine Eventually.of_forall fun v ↦ ?_
      simp only [Circle.smul_def, Pi.smul_apply, smul_eq_mul]
      ring
    rw [he]
    exact mul_ne_zero hc' (hne x hx)

#print axioms unit_tent

end KiwiLean.R403.Band
