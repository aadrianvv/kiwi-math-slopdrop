import KiwiLean.R403Dilations
import KiwiLean.R403JointSpectral

/-! # Finite-window scalar spectral measures

For a unit vector x in a strongly continuous unitary action, the
signal u(v) = c(v) T(2π v)x is in L¹ and L² for every compact pulse c.
Its Fourier energy density is a probability law. Plancherel identifies
its characteristic function exactly as ⟪x,T(y)x⟫ times the overlap
of the pulse at translation y/(2π).
-/

set_option autoImplicit false

open Set Filter MeasureTheory FourierTransform
open scoped ENNReal Classical Topology ComplexConjugate ComplexInnerProductSpace Real

noncomputable section
namespace KiwiLean.R403.Joint

open Transfer

variable {E H : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

omit [CompleteSpace H] in
private theorem shift_fourier (u : E → H) (y ξ : E) :
    𝓕 (fun z => u (z + (2 * π)⁻¹ • y)) ξ = chi y ξ • 𝓕 u ξ := by
  have he := congrFun (VectorFourier.fourierIntegral_comp_add_right
    Real.fourierChar volume (innerₗ E) u ((2 * π)⁻¹ • y)) ξ
  change _ = 𝐞 (inner ℝ ((2 * π)⁻¹ • y) ξ) • 𝓕 u ξ at he
  rw [real_inner_smul_left, Circle.smul_def, Real.fourierChar_apply,
    mul_inv_cancel_left₀ (by positivity : 2 * π ≠ 0), real_inner_comm] at he
  exact he

/-- Vector-valued autocorrelation, including the normalization of the
angular variable, without any spectral representation assumption. -/
theorem autocorrelation (u : E → H) (hi : Integrable u) (hl : MemLp u 2) :
    ∃ ν : Measure E, IsFiniteMeasure ν ∧
      ∀ y, charFun ν y = ∫ z, ⟪u z, u (z + (2 * π)⁻¹ • y)⟫ := by
  let f := hl.toLp u
  let F : Lp (α := E) H 2 := 𝓕 f
  let d := fun ξ => ‖F ξ‖ ^ 2
  have hd : Integrable d :=
    (memLp_two_iff_integrable_sq_norm (Lp.memLp F).aestronglyMeasurable).mp (Lp.memLp F)
  refine ⟨volume.withDensity (fun ξ => ENNReal.ofReal (d ξ)),
    isFiniteMeasure_withDensity_ofReal hd.2, fun y => ?_⟩
  let b := (2 * π)⁻¹ • y
  let g := Lp.compMeasurePreserving _ (measurePreserving_add_right volume b) f
  have hf : ⇑f =ᵐ[volume] u := hl.coeFn_toLp
  have hg : ⇑g =ᵐ[volume] (fun z => u (z+b)) :=
    (Lp.coeFn_compMeasurePreserving f (measurePreserving_add_right volume b)).trans
      ((measurePreserving_add_right volume b).quasiMeasurePreserving.ae hf)
  have hg' : Integrable (fun z => u (z+b)) :=
    (measurePreserving_add_right volume b).integrable_comp_of_integrable hi
  rw [charFun_apply, integral_withDensity_eq_integral_toReal_smul₀ hd.aemeasurable.ennreal_ofReal
    (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  calc
    _ = ⟪F, 𝓕 g⟫ := by
      rw [L2.inner_def]
      apply integral_congr_ae
      filter_upwards [Trace.plancherel_repr f hi hf, Trace.plancherel_repr g hg' hg]
        with ξ h₁ h₂
      change F ξ = 𝓕 u ξ at h₁
      change (𝓕 g : Lp H 2 (volume : Measure E)) ξ =
        𝓕 (fun z => u (z + (2 * π)⁻¹ • y)) ξ at h₂
      change (ENNReal.ofReal (‖F ξ‖ ^ 2)).toReal • chi y ξ = _
      rw [ENNReal.toReal_ofReal (sq_nonneg _), h₂, shift_fourier, ← h₁, inner_smul_right,
        inner_self_eq_norm_sq_to_K, Complex.real_smul, Complex.ofReal_pow, mul_comm]
      rfl
    _ = ⟪f, g⟫ := Lp.inner_fourier_eq f g
    _ = _ := by
      rw [L2.inner_def]
      apply integral_congr_ae
      filter_upwards [hf, hg] with z h₁ h₂
      rw [h₁, h₂]

variable {T : E → H →L[ℂ] H}

omit [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] [CompleteSpace H] in
private theorem orbit_inner (hT : ∀ y z, T (y+z) = T y * T z) (hi : ∀ y x, ‖T y x‖ = ‖x‖)
    (x : H) (y z : E) (c : E → ℝ) :
    let u := fun v => (c v : ℂ) • T (scale v) x
    ⟪u z, u (z + (2*π)⁻¹ • y)⟫ =
      (↑(c z * c (z + (2*π)⁻¹ • y)) : ℂ) * ⟪x, T y x⟫ := by
  let R : H →ₗᵢ[ℂ] H := ⟨(T (scale z)).toLinearMap, hi _⟩
  have he : T (scale (z + (2*π)⁻¹ • y)) x = R (T y x) := by
    unfold scale
    rw [smul_add, smul_inv_smul₀ (by positivity : 2*π ≠ 0), hT]
    rfl
  dsimp only
  rw [he, inner_smul_left, inner_smul_right, Complex.conj_ofReal, Complex.ofReal_mul,
    mul_assoc, ← R.inner_map_map x (T y x)]
  rfl

theorem pulse_probability (h0 : T 0 = 1) (hT : ∀ y z, T (y+z) = T y * T z)
    (hi : ∀ y x, ‖T y x‖ = ‖x‖) (hc : ∀ x, Continuous (fun y => T y x))
    {x : H} (hx : ‖x‖ = 1) {c : E → ℝ} (h : Pulse c) :
    ∃ ν : Measure E, IsProbabilityMeasure ν ∧
      ∀ y, charFun ν y = (↑(overlap c y) : ℂ) * ⟪x,T y x⟫ := by
  let u := fun v => (c v : ℂ) • T (scale v) x
  have hu : Continuous u := (Complex.continuous_ofReal.comp h.continuous).smul
    ((hc x).comp (show Continuous (scale : E → E) by unfold scale; fun_prop))
  have hs : HasCompactSupport u := (h.compact.comp_left (g := Complex.ofReal) rfl).smul_right
  obtain ⟨ν, hν, hv⟩ := autocorrelation u (hu.integrable_of_hasCompactSupport hs)
    (hu.memLp_of_hasCompactSupport hs)
  have he (y : E) : charFun ν y = (↑(overlap c y) : ℂ) * ⟪x,T y x⟫ := by
    rw [hv, overlap, ← integral_complex_ofReal, ← integral_mul_const]
    apply integral_congr_ae
    exact Eventually.of_forall fun z => orbit_inner hT hi x y z c
  have hm := he 0
  have ho : overlap c 0 = 1 := by simpa [overlap, sq] using h.unit
  rw [charFun_zero, ho, Complex.ofReal_one, one_mul, h0, one_apply_eq_self, inner_self_eq_norm_sq_to_K,
    hx, RCLike.ofReal_one, one_pow] at hm
  have hr : ν.real univ = 1 := Complex.ofReal_injective (by simpa using hm)
  exact ⟨ν, ⟨(ENNReal.toReal_eq_one_iff _).mp hr⟩, he⟩

end KiwiLean.R403.Joint

