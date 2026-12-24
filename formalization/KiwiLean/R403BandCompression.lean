import KiwiLean.R403OrbitKernel
import KiwiLean.R403FourierKernel

/-!
# R403: evaluating the averaged band projection

The band projection has physical kernel given by the reflected
characteristic function. For a normalized orbit packet, integrating
its squared projected norm first over the orbit and then over the
spectral measure gives precisely the window-smoothed band multiplier.
-/

open Filter MeasureTheory Set TopologicalSpace Topology FourierTransform
open scoped ENNReal ComplexInnerProductSpace Classical Real ComplexConjugate
noncomputable section
namespace KiwiLean.R403.Transfer

local notation "adj" => ContinuousLinearMap.adjoint

variable {E X : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]
    [MeasurableSpace X] {μ : Measure X} {s : Set E}
    {η : Measure E} [IsFiniteMeasure η] {c : E → ℝ}

/-- The usual Fejér-type smoothed band symbol for an arbitrary real window. -/
def smoothing (η : Measure E) (c : E → ℝ) (s : E) :=
  ∫ ξ, ‖𝓕 (fun v ↦ (c v : ℂ)) (ξ - s)‖ ^ 2 ∂η

/-- Kernel of inverse Plancherel followed by the band cutoff. -/
def bandKernel (η : Measure E) [IsFiniteMeasure η] : Kernel E X where
  k := fun _ y ↦ charFun η (-y)
  measurable := continuous_charFun.measurable.comp measurable_snd.neg
  C := η.real univ
  nonneg := measureReal_nonneg
  bound := fun _ _ ↦ norm_charFun_le _

namespace Action

variable (a : Action E μ)

lemma realizes_band [IsFiniteMeasure (volume.restrict s)] (hs : MeasurableSet s)
    {I : Lp ℂ 2 (volume.restrict s) →ₗᵢ[ℂ] Lp (α := E) ℂ 2}
    (hi : ∀ f, ⇑(𝓕 (I f) : Lp (α := E) ℂ 2) =ᵐ[volume] s.indicator ⇑f) :
    a.Realizes (bandKernel (volume.restrict s)) (fun _ ↦ Angle.imageProjection I) := by
  let J := (Lp.fourierTransformₗᵢ E ℂ).toLinearIsometry.comp I
  refine Eventually.of_forall fun _ g u hu hg ↦ ?_
  have he : adj I.toContinuousLinearMap g = adj J.toContinuousLinearMap (𝓕 g) := by
    apply ext_inner_left ℂ
    intro f
    rw [ContinuousLinearMap.adjoint_inner_right, ContinuousLinearMap.adjoint_inner_right]
    exact (Lp.inner_fourier_eq (I f) g).symm
  have he' : ⇑(adj I.toContinuousLinearMap g) =ᵐ[volume.restrict s] 𝓕 u := by
    rw [he]
    exact (Band.extension_adjoint (J := J) hs hi _).trans (Trace.plancherel_repr g hu hg).restrict
  change ‖I (adj I.toContinuousLinearMap g)‖ ^ 2 = _
  rw [I.norm_map, ← vector_integral]
  exact (integral_congr_ae (he'.mono fun _ hv ↦ by simp only [hv])).trans
    (fourier_energy _ hu)

lemma smoothing_eq (η : Measure E) [IsFiniteMeasure η] (hi : Integrable c) (t : E) :
    smoothing η c t =
      RCLike.re (∫ z, reduced c t (fun y ↦ charFun η (-y)) z) := by
  let u := fun v ↦ wave t (scale v) * (c v : ℂ)
  have hu : Integrable u := by
    have hc : Continuous (fun v ↦ wave t (scale v)) := by unfold scale wave; fun_prop
    refine hi.norm.mono' (hc.aestronglyMeasurable.mul
      (Complex.continuous_ofReal.comp_aestronglyMeasurable hi.aestronglyMeasurable)) ?_
    exact Eventually.of_forall fun v ↦ by simp [u, StationaryFormula.norm_wave]
  unfold smoothing
  simp_rw [← wave_modulation]
  change (∫ ξ, ‖𝓕 u ξ‖ ^ 2 ∂η) = _
  rw [fourier_energy η hu]
  congr 1
  refine integral_congr_ae (Eventually.of_forall fun z ↦ ?_)
  simp only [u, reduced, map_mul, Complex.conj_ofReal, ← conjugate_waves]
  ring

lemma shifted_integrable (η σ : Measure E) [IsFiniteMeasure η] [IsFiniteMeasure σ]
    (hi : Integrable c) (t : E) :
    Integrable (Function.uncurry (fun (θ : E) ↦
      reduced c (t + θ) (fun y ↦ charFun η (-y)))) (σ.prod volume) := by
  have hc : Continuous (fun z : E × E × E ↦ wave (t + z.1) (scale (z.2.2 - z.2.1))) := by
    unfold wave scale
    fun_prop
  have hp : Continuous (fun z : E × E × E ↦ charFun η (-scale (z.2.2 - z.2.1))) := by
    unfold scale
    fun_prop
  have hf := Complex.continuous_ofReal.comp_aestronglyMeasurable hi.aestronglyMeasurable
  have ha : AEStronglyMeasurable (fun z : E × E ↦ (c z.1 : ℂ) * ↑(c z.2)) volume :=
    hf.comp_fst.mul hf.comp_snd
  refine (((hi.norm.mul_prod hi.norm).mul_const (η.real univ)).comp_snd σ).mono'
    ((ha.comp_snd.mul hc.aestronglyMeasurable).mul hp.aestronglyMeasurable) ?_
  refine Eventually.of_forall fun ⟨θ,v,w⟩ ↦ ?_
  simp only [Function.uncurry_apply_pair, reduced, norm_mul, Complex.norm_real,
    StationaryFormula.norm_wave, mul_one]
  exact mul_le_mul_of_nonneg_left (norm_charFun_le _) (by positivity)

lemma smoothing_integral (η σ : Measure E) [IsFiniteMeasure η] [IsFiniteMeasure σ]
    (hi : Integrable c) (t : E) :
    (∫ θ, smoothing η c (t + θ) ∂σ) =
    RCLike.re (∫ z, reduced c t (fun y ↦ charFun η (-y) * charFun σ y) z) := by
  have hg := shifted_integrable η σ hi t
  have hh : Integrable (fun θ ↦ ∫ z, reduced c (t + θ) (fun y ↦ charFun η (-y)) z) σ :=
    hg.integral_prod_left
  simp_rw [smoothing_eq η hi]
  rw [integral_re hh, integral_integral_swap hg]
  congr 1
  refine integral_congr_ae (Eventually.of_forall fun z ↦ ?_)
  simp only [reduced, StationaryFormula.wave_add]
  rw [show charFun σ (scale (z.2 - z.1)) = ∫ θ, wave θ (scale (z.2 - z.1)) ∂σ from rfl,
    ← integral_const_mul, ← integral_const_mul]
  exact integral_congr_ae (Eventually.of_forall fun θ ↦ by dsimp only; ring)

variable [IsFiniteMeasure μ]
    {T : E → Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ}

omit [IsFiniteMeasure μ] in
lemma band_coefficient (η σ : Measure E) [IsFiniteMeasure η] (x : Lp ℂ 2 μ)
    (ht : ∀ y f, ∀ᵐ ω ∂μ, T y f ω = f (a.τ y ω))
    (hm : ∀ y, charFun σ y = ⟪x, T y x⟫) :
    a.coefficient (bandKernel η) x = fun y ↦ charFun η (-y) * charFun σ y := by
  funext y
  rw [hm, L2.inner_def, ← integral_const_mul, coefficient]
  apply integral_congr_ae
  filter_upwards [ht y x] with ω he
  rw [RCLike.inner_apply, he]
  change conj (x ω) * charFun η (-y) * _ = _
  ring

/-- Finite Fourier compression identity (5.11). -/
theorem band_compression [IsFiniteMeasure (volume.restrict s)] (hs : MeasurableSet s)
    {I : Lp ℂ 2 (volume.restrict s) →ₗᵢ[ℂ] Lp (α := E) ℂ 2}
    (hi : ∀ f, ⇑(𝓕 (I f) : Lp (α := E) ℂ 2) =ᵐ[volume] s.indicator ⇑f)
    (hc : Measurable c) (h₁ : Integrable c) (h₂ : Integrable (fun v ↦ c v ^ 2))
    (t : E) (x : Lp ℂ 2 μ) (σ : Measure E) [IsFiniteMeasure σ]
    (ht : ∀ y f, ∀ᵐ ω ∂μ, T y f ω = f (a.τ y ω))
    (hm : ∀ y, charFun σ y = ⟪x, T y x⟫) :
    (∫ ω, ‖Angle.imageProjection I (a.vector c t x ω)‖ ^ 2 ∂μ) =
      ∫ θ, smoothing (volume.restrict s) c (t + θ) ∂σ := by
  have he := (a.compression _ t x (a.realizes_band hs hi) hc h₁ h₂).2.2
  rw [a.band_coefficient _ σ x ht hm] at he
  exact he.trans (smoothing_integral _ σ h₁ t).symm

#print axioms realizes_band
#print axioms smoothing_integral
#print axioms band_compression

end Action
end KiwiLean.R403.Transfer
