import KiwiLean.R403Plancherel
import KiwiLean.R403Separation

/-!
# R403: physical band space, restriction adjoint and bounded multipliers

The physical band embedding is inverse Plancherel after extension by zero.
Its adjoint restricts the classical transform on integrable input.
-/

open Filter MeasureTheory Set TopologicalSpace Topology FourierTransform
open scoped ENNReal lp ComplexInnerProductSpace Classical
noncomputable section
namespace KiwiLean.R403.Band

local notation "adj" => ContinuousLinearMap.adjoint

variable {E : Type*} [MeasurableSpace E] {μ : Measure E} {s : Set E}

theorem extension (μ : Measure E) (hs : MeasurableSet s) :
    ∃ J : Lp ℂ 2 (μ.restrict s) →ₗᵢ[ℂ] Lp ℂ 2 μ,
      ∀ f, ⇑(J f) =ᵐ[μ] s.indicator ⇑f := by
  let ext (f : Lp ℂ 2 (μ.restrict s)) := ((memLp_indicator_iff_restrict
    hs.nullMeasurableSet).mpr (Lp.memLp f)).toLp _
  have he (f) : ⇑(ext f) =ᵐ[μ] s.indicator ⇑f := MemLp.coeFn_toLp _
  let J : Lp ℂ 2 (μ.restrict s) →ₗ[ℂ] Lp ℂ 2 μ := {
    toFun := ext
    map_add' := by
      intro f g
      apply Lp.ext
      filter_upwards [he (f + g), he f, he g, Lp.coeFn_add (ext f) (ext g),
        (ae_eq_restrict_iff_indicator_ae_eq hs).mp (Lp.coeFn_add f g)] with x ha hb hc hd hfg
      rw [ha, hd, Pi.add_apply, hb, hc, hfg]
      by_cases hx : x ∈ s <;> simp [hx]
    map_smul' := by
      intro c f
      apply Lp.ext
      filter_upwards [he (c • f), he f, Lp.coeFn_smul c (ext f),
        (ae_eq_restrict_iff_indicator_ae_eq hs).mp (Lp.coeFn_smul c f)] with x ha hb hc hcf
      rw [RingHom.id_apply, ha, hc, Pi.smul_apply, hb, hcf]
      by_cases hx : x ∈ s <;> simp [hx] }
  have hn (f) : ‖J f‖ = ‖f‖ := by
    change ‖ext f‖ = ‖f‖
    rw [Lp.norm_def, eLpNorm_congr_ae (he f), eLpNorm_indicator_eq_eLpNorm_restrict
      hs.nullMeasurableSet, Lp.norm_def]
  exact ⟨⟨J, hn⟩, he⟩

lemma extension_adjoint {J : Lp ℂ 2 (μ.restrict s) →ₗᵢ[ℂ] Lp ℂ 2 μ}
    (hs : MeasurableSet s) (hj : ∀ f, ⇑(J f) =ᵐ[μ] s.indicator ⇑f)
    (g : Lp ℂ 2 μ) : ⇑(adj J.toContinuousLinearMap g) =ᵐ[μ.restrict s] ⇑g := by
  let b := ((Lp.memLp g).restrict (s := s)).toLp _
  have hb : ⇑b =ᵐ[μ.restrict s] ⇑g := MemLp.coeFn_toLp _
  suffices he : adj J.toContinuousLinearMap g = b by rw [he]; exact hb
  apply ext_inner_left ℂ
  intro f
  rw [ContinuousLinearMap.adjoint_inner_right, L2.inner_def, L2.inner_def, ← integral_indicator hs]
  apply integral_congr_ae
  filter_upwards [hj f, (ae_restrict_iff' hs).mp hb] with x hx hbx
  change ⟪J f x, g x⟫ = _
  rw [hx]
  by_cases h : x ∈ s
  · rw [indicator_of_mem h, indicator_of_mem h, hbx h]
  · rw [indicator_of_notMem h, indicator_of_notMem h, inner_zero_left]

theorem multiplier {m : E → ℂ} (hm : Measurable m) {C : ℝ} (hb : ∀ᵐ x ∂μ, ‖m x‖ ≤ C) :
    ∃ L : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ, ∀ f, ∀ᵐ x ∂μ, L f x = m x * f x := by
  have he (f : Lp ℂ 2 μ) : MemLp (fun x ↦ m x * f x) 2 μ := by
    apply ((Lp.memLp f).norm.const_mul C).mono' (hm.aestronglyMeasurable.mul
      (Lp.aestronglyMeasurable f))
    filter_upwards [hb] with x hx
    rw [Pi.mul_apply, norm_mul]
    exact mul_le_mul_of_nonneg_right hx (norm_nonneg _)
  let a (f : Lp ℂ 2 μ) := (he f).toLp _
  have hu (f) : ∀ᵐ x ∂μ, a f x = m x * f x := MemLp.coeFn_toLp (he f)
  let L : Lp ℂ 2 μ →ₗ[ℂ] Lp ℂ 2 μ := {
    toFun := a
    map_add' := by
      intro f g
      apply Lp.ext
      filter_upwards [hu (f + g), hu f, hu g, Lp.coeFn_add (a f) (a g), Lp.coeFn_add f g]
        with x ha hb hc hd hf
      rw [ha, hd, hf, Pi.add_apply, Pi.add_apply, hb, hc, mul_add]
    map_smul' := by
      intro c f
      apply Lp.ext
      filter_upwards [hu (c • f), hu f, Lp.coeFn_smul c (a f), Lp.coeFn_smul c f]
        with x ha hb hc hd
      rw [RingHom.id_apply, ha, hc, hd, Pi.smul_apply, Pi.smul_apply, hb, smul_eq_mul, smul_eq_mul]
      ring }
  have hn (f) : ‖L f‖ ≤ C * ‖f‖ := by
    apply Lp.norm_le_mul_norm_of_ae_le_mul
    filter_upwards [hu f, hb] with x he' hx
    change ‖a f x‖ ≤ _
    rw [he', norm_mul]
    exact mul_le_mul_of_nonneg_right hx (norm_nonneg _)
  exact ⟨L.mkContinuous C hn, hu⟩

theorem invertible_multiplier {m : E → ℂ} (hm : Measurable m)
    (hn : ∀ᵐ x ∂μ, m x ≠ 0) {C D : ℝ} (hb : ∀ᵐ x ∂μ, ‖m x‖ ≤ C)
    (hd : ∀ᵐ x ∂μ, ‖(m x)⁻¹‖ ≤ D) :
    ∃ L : Lp ℂ 2 μ ≃L[ℂ] Lp ℂ 2 μ, ∀ f, ∀ᵐ x ∂μ, L f x = m x * f x := by
  obtain ⟨L, hL⟩ := multiplier hm hb
  obtain ⟨R, hR⟩ := multiplier (m := fun x ↦ (m x)⁻¹) hm.inv hd
  have h₁ : Function.LeftInverse R L := by
    intro f
    apply Lp.ext
    filter_upwards [hL f, hR (L f), hn] with x ha hb hc
    rw [hb, ha, inv_mul_cancel_left₀ hc]
  have h₂ : Function.RightInverse R L := by
    intro f
    apply Lp.ext
    filter_upwards [hR f, hL (R f), hn] with x ha hb hc
    rw [hb, ha, mul_inv_cancel_left₀ hc]
  exact ⟨ContinuousLinearEquiv.ofBijective L (LinearMap.ker_eq_bot.mpr h₁.injective)
    (LinearMap.range_eq_top.mpr h₂.surjective), hL⟩

variable [NormedAddCommGroup E] [InnerProductSpace ℝ E] [BorelSpace E] [FiniteDimensional ℝ E]

/-- An isometric realization of the Paley–Wiener space, with the adjoint
identified on all integrable physical vectors. -/
theorem physical (hs : MeasurableSet s) :
    ∃ I : Lp ℂ 2 (volume.restrict s) →ₗᵢ[ℂ] Lp (α := E) ℂ 2,
      (∀ f, ⇑(𝓕 (I f) : Lp (α := E) ℂ 2) =ᵐ[volume] s.indicator ⇑f) ∧
      ∀ (g : Lp (α := E) ℂ 2) (a : E → ℂ), Integrable a → ⇑g =ᵐ[volume] a →
        ⇑(adj I.toContinuousLinearMap g) =ᵐ[volume.restrict s] 𝓕 a := by
  obtain ⟨J, hj⟩ := extension volume hs
  let I := (Lp.fourierTransformₗᵢ E ℂ).symm.toLinearIsometry.comp J
  have he (f) : 𝓕 (I f) = J f := (Lp.fourierTransformₗᵢ E ℂ).apply_symm_apply _
  refine ⟨I, fun f ↦ by rw [he]; exact hj f, ?_⟩
  intro g a ha hg
  have hu : adj I.toContinuousLinearMap g = adj J.toContinuousLinearMap (𝓕 g) := by
    apply ext_inner_left ℂ
    intro f
    rw [ContinuousLinearMap.adjoint_inner_right, ContinuousLinearMap.adjoint_inner_right,
      LinearIsometry.coe_toContinuousLinearMap, LinearIsometry.coe_toContinuousLinearMap, ← Lp.inner_fourier_eq (I f) g, he]
  rw [hu]
  exact (extension_adjoint hs hj _).trans (Trace.plancherel_repr g ha hg).restrict

#print axioms physical
#print axioms invertible_multiplier

end KiwiLean.R403.Band
