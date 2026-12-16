import KiwiLean.R403OrbitWindow
import KiwiLean.R403Koopman

/-!
# R403: finite compressions supplied by an actual measure-preserving action

The dilated pulse, the angular orbit restriction and the kernels now
supply all three compression identities and their integrability. This
removes both the window and the entire compression from the hypotheses.
-/

open Filter MeasureTheory Set TopologicalSpace Topology FourierTransform
open scoped ENNReal ComplexInnerProductSpace Real
noncomputable section
namespace KiwiLean.R403.Transfer.Action

variable {E X : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]
    [MeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ]
    {ρ : Measure E} [ρ.IsAddHaarMeasure] {K : Set E}
    {B : E → Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ} {k : Kernel E X}
    {I : Lp ℂ 2 (volume.restrict (interior K)) →ₗᵢ[ℂ] Lp ℂ 2 (volume : Measure E)}
    {Q : X → Lp ℂ 2 (volume : Measure E) →L[ℂ] Lp ℂ 2 (volume : Measure E)}
    (a : Action E μ)

theorem orbit_compression (hc : IsCompact K)
    (hi : ∀ f, ⇑(𝓕 (I f) : Lp ℂ 2 (volume : Measure E)) =ᵐ[volume] (interior K).indicator ⇑f)
    (hq : a.Realizes k Q)
    (hρ : MeasurePreserving (angular E) volume ρ)
    (hb : ∀ y f, ∀ᵐ ω ∂μ, B y f ω = k.k ω y * f ω)
    (hT : ∀ f, Continuous (fun y ↦ a.koopman y f))
    (hB : Continuous B) (hbs : HasCompactSupport B) :
    ∃ W : Window K, Nonempty (Compression ρ μ W (Angle.imageProjection I) Q B a.koopman) := by
  have : IsFiniteMeasure (volume.restrict (interior K)) :=
    isFiniteMeasure_restrict.mpr ((measure_mono interior_subset).trans_lt hc.measure_lt_top).ne
  obtain ⟨c, h⟩ := exists_pulse E
  have hw (n : ℕ) := h.dilated (radius_pos n)
  have he := a.realizes_band isOpen_interior.measurableSet hi
  refine ⟨h.window K, ⟨{
    f := fun n ↦ a.vector (dilate c (radius n))
    square := fun n t x ↦ (a.normalized t x (hw n).continuous.measurable (hw n).integrable
      (hw n).square (hw n).unit).1
    normalized := fun n t x ↦ (a.normalized t x (hw n).continuous.measurable (hw n).integrable
      (hw n).square (hw n).unit).2
    left := fun n t x ↦ (a.compression _ t x he (hw n).continuous.measurable
      (hw n).integrable (hw n).square).1
    right := fun n t x ↦ (a.compression _ t x hq (hw n).continuous.measurable
      (hw n).integrable (hw n).square).1
    fourier := fun n t x σ _ hm ↦ a.band_compression isOpen_interior.measurableSet hi
      (hw n).continuous.measurable (hw n).integrable (hw n).square t x σ a.coe_koopman hm
    kernel := fun n t x ↦ a.kernel_compression k t x hq (hw n).continuous.measurable
      (hw n).integrable (hw n).square (hw n).overlap_continuous.measurable (hw n).overlap_bound
      hρ a.coe_koopman hb a.norm_koopman hT hB hbs
  }⟩⟩

#print axioms orbit_compression

end KiwiLean.R403.Transfer.Action
