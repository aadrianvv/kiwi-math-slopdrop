import KiwiLean.R403HullAction

/-!
# R403: transfer of the physical quadratic gap

On the compact kernel hull the quadratic energy is defined directly by
integration. It is not necessary to select a field of physical projectors:
the projection laws have already passed to the stationary kernel.
-/

open Filter MeasureTheory Set TopologicalSpace Topology FourierTransform
open scoped ENNReal ComplexInnerProductSpace Real ComplexConjugate Classical
noncomputable section
namespace KiwiLean.R403.Transfer.Action

variable {E X : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]
    [TopologicalSpace X] [MeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ]
    {ρ : Measure E} [ρ.IsAddHaarMeasure] {K : Set E} {γ : ℝ}
    {B M : E → Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ} {k : Kernel E X}
    {a : Action E μ} {c : E → ℝ}
    (h : a.Physical k (interior K) ρ γ)
    (hb : ∀ y f, ∀ᵐ ω ∂μ, B y f ω = k.k ω y * f ω)
    (hM : StationaryFormula ρ M B a.koopman)
    (hc : Pulse c) (t : E) (x : Lp ℂ 2 μ)

def rightEnergy (a : Action E μ) (k : Kernel E X) (c : E → ℝ) (t : E)
    (x : Lp ℂ 2 μ) (ω : X) :=
  RCLike.re (∫ z, a.paired k c t x z ω)

include h hb hM hc in
lemma Physical.right_energy :
    Integrable (a.rightEnergy k c t x) μ ∧
    (∫ ω, a.rightEnergy k c t x ω ∂μ) =
      RCLike.re ⟪x, ∫ y, overlap c y • (wave t y • B y (a.koopman y x)) ∂ρ⟫ := by
  have hi := a.paired_integrable k t x hc.continuous.measurable hc.integrable
  have hred : (fun z ↦ ∫ ω, a.paired k c t x z ω ∂μ) =
      reduced c t (a.coefficient k x) := funext (a.average_paired k t x c)
  have hir : Integrable (reduced c t (a.coefficient k x)) := by
    rw [← hred]
    exact hi.integral_prod_left
  have hz := hM.integrable_action t x
  have hf : Integrable (fun y ↦ overlap c y • (wave t y • B y (a.koopman y x))) ρ := by
    refine hz.norm.mono' (hc.overlap_continuous.aestronglyMeasurable.smul
      hz.aestronglyMeasurable) ?_
    refine Eventually.of_forall fun y ↦ ?_
    rw [norm_smul]
    exact mul_le_of_le_one_left (norm_nonneg _) (hc.overlap_bound y)
  refine ⟨hi.integral_prod_right.re, ?_⟩
  unfold rightEnergy
  rw [integral_re (show Integrable (fun ω ↦ ∫ z, a.paired k c t x z ω) μ from
    hi.integral_prod_right), ← integral_integral_swap hi, hred,
    reduce_overlap t h.preserving _ hir, ← integral_inner hf]
  congr 1
  refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
  dsimp only
  rw [a.multiplier_coefficient k x a.coe_koopman hb, RCLike.real_smul_eq_coe_smul (K := ℂ),
    inner_smul_right, inner_smul_right]
  rfl

omit [ρ.IsAddHaarMeasure] in
include h hc in
lemma Physical.pointwise_gap
    {I : Lp ℂ 2 (volume.restrict (interior K)) →ₗᵢ[ℂ] Lp ℂ 2 (volume : Measure E)}
    (hi : ∀ f, ⇑(𝓕 (I f) : Lp ℂ 2 (volume : Measure E)) =ᵐ[volume] (interior K).indicator ⇑f) :
    ∀ᵐ ω ∂μ, |‖Angle.imageProjection I (a.vector c t x ω)‖ ^ 2 - a.rightEnergy k c t x ω| ≤
      γ * ‖a.vector c t x ω‖ ^ 2 := by
  filter_upwards [a.vector_ae t x hc.continuous.measurable hc.integrable hc.square] with ω ho
  have hl := (memLp_congr_ae ho.2).mp (Lp.memLp (a.vector c t x ω))
  have he : ‖a.vector c t x ω‖ ^ 2 = ∫ v, ‖a.signal c t x ω v‖ ^ 2 := by
    rw [← vector_integral]
    exact integral_congr_ae (ho.2.mono fun _ hv ↦ by simp only [hv])
  rw [band_diagonal isOpen_interior.measurableSet hi ho.1 ho.2, he]
  exact h.gap ω _ ho.1 hl

include h hb hM hc in
theorem Physical.pulse_gap (hK : IsCompact K) (σ : Measure E) [IsFiniteMeasure σ]
    (hm : ∀ y, charFun σ y = ⟪x, a.koopman y x⟫) :
    |(∫ θ, smoothing (volume.restrict (interior K)) c (t + θ) ∂σ) -
      RCLike.re ⟪x, ∫ y, overlap c y • (wave t y • B y (a.koopman y x)) ∂ρ⟫| ≤ γ * ‖x‖ ^ 2 := by
  have : IsFiniteMeasure (volume.restrict (interior K)) :=
    isFiniteMeasure_restrict.mpr ((measure_mono interior_subset).trans_lt hK.measure_lt_top).ne
  have hs := (isOpen_interior (s := K)).measurableSet
  obtain ⟨I, hi, _⟩ := Band.physical hs
  obtain ⟨hr, her⟩ := h.right_energy hb hM hc t x
  obtain ⟨hv, hev⟩ := a.normalized t x hc.continuous.measurable hc.integrable hc.square hc.unit
  have hl := (a.compression _ t x (a.realizes_band hs hi) hc.continuous.measurable
    hc.integrable hc.square).1
  have hel := a.band_compression hs hi hc.continuous.measurable hc.integrable hc.square
    t x σ a.coe_koopman hm
  rw [← hel, ← her, ← hev, ← integral_sub hl hr, ← integral_const_mul, ← Real.norm_eq_abs]
  refine (norm_integral_le_integral_norm _).trans ?_
  apply integral_mono_ae (hl.sub hr).norm (hv.const_mul γ)
  filter_upwards [h.pointwise_gap hc t x hi] with ω ho
  rw [Real.norm_eq_abs]
  exact ho

#print axioms Physical.right_energy
#print axioms Physical.pulse_gap

end KiwiLean.R403.Transfer.Action
