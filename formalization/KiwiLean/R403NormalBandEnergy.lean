import KiwiLean.R403NormalSpectralMass
import KiwiLean.R403PlaneMass

/-! R403 Part II, the sliced-band energy normalization on the actual
stationary representation. The Haar and spectral masses factor without
an absolute continuity hypothesis on the spectral measure. -/

open Filter MeasureTheory Set TopologicalSpace
open scoped ENNReal
noncomputable section

namespace KiwiLean.R403

section General

variable {E G L : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    [NormedAddCommGroup L] [NormedSpace ℝ L] [FiniteDimensional ℝ L]
    [MeasurableSpace L] [BorelSpace L]

def translatedBand (n : E →L[ℝ] G) (l : E →L[ℝ] L) (g : G) (D : Set L) (s : L) : Set E :=
  {θ | n θ = g ∧ s + l θ ∈ D}

theorem measurableSet_translatedBand (n : E →L[ℝ] G) (l : E →L[ℝ] L) (g : G)
    {D : Set L} (hD : MeasurableSet D) (s : L) :
    MeasurableSet (translatedBand n l g D s) :=
  ((isClosed_eq n.continuous continuous_const).measurableSet).inter
    ((measurable_const.add l.continuous.measurable) hD)

theorem translated_band_mass (ν : Measure L) [ν.IsAddHaarMeasure]
    (σ : Measure E) [IsFiniteMeasure σ]
    (n : E →L[ℝ] G) (l : E →L[ℝ] L) (g : G) {D : Set L} (hD : MeasurableSet D) :
    (∫⁻ s, σ (translatedBand n l g D s) ∂ν) =
      ν D * σ {θ | n θ = g} := by
  let A : Set (L × E) := {w | w.2 ∈ translatedBand n l g D w.1}
  have hm : MeasurableSet A := by
    refine ((isClosed_eq (n.continuous.comp continuous_snd)
      continuous_const).measurableSet).inter ?_
    exact (measurable_fst.add (l.continuous.measurable.comp measurable_snd)) hD
  have slice (θ : E) : ν {s | θ ∈ translatedBand n l g D s} =
      {θ | n θ = g}.indicator (fun _ => ν D) θ := by
    by_cases h : n θ = g
    · simp [translatedBand,h,show ({s : L | s + l θ ∈ D} : Set L) =
          (fun s => s + l θ) ⁻¹' D from rfl,measure_preimage_add_right]
    · simp [translatedBand,h]
  calc
    _ = (ν.prod σ) A := (Measure.prod_apply hm).symm
    _ = ∫⁻ θ, ν {s | θ ∈ translatedBand n l g D s} ∂σ := Measure.prod_apply_symm hm
    _ = _ := by
      simp_rw [slice]
      exact lintegral_indicator_const ((isClosed_eq n.continuous continuous_const).measurableSet) _

theorem spectral_translated_band_energy {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H]
    {P : Set E → H →L[ℂ] H} (spectral : Spectral P) (ν : Measure L) [ν.IsAddHaarMeasure]
    (n : E →L[ℝ] G) (l : E →L[ℝ] L) (g : G) {D : Set L} (hD : MeasurableSet D) (x : H) :
    (∫⁻ s, ENNReal.ofReal (‖P (translatedBand n l g D s) x‖ ^ 2) ∂ν) =
      ν D * ENNReal.ofReal (‖P {θ | n θ = g} x‖ ^ 2) := by
  obtain ⟨σ, finite, law⟩ := spectral.scalar x
  have eq (S : Set E) (hS : MeasurableSet S) : ENNReal.ofReal (‖P S x‖ ^ 2) = σ S := by
    rw [← law S hS, ENNReal.ofReal_toReal (measure_ne_top _ _)]
  rw [eq _ ((isClosed_eq n.continuous continuous_const).measurableSet),
    ← translated_band_mass ν σ n l g hD]
  exact lintegral_congr_ae (Eventually.of_forall fun s => eq _ (measurableSet_translatedBand n l g hD s))

end General

section KoopmanBand

variable {E G L X : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E] [BorelSpace E] [CompleteSpace E]
    [NormedAddCommGroup G] [InnerProductSpace ℝ G] [FiniteDimensional ℝ G] [MeasurableSpace G] [BorelSpace G]
    [NormedAddCommGroup L] [NormedSpace ℝ L] [FiniteDimensional ℝ L] [MeasurableSpace L] [BorelSpace L]
    [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]

local notation "H" => Lp ℂ 2 μ

theorem Transfer.Action.FullNormalPhase.band_energy
    {a : Transfer.Action E μ} {t : G →L[ℝ] E} {g : G}
    (iso : ∀ x y, inner ℝ (t x) (t y) = inner ℝ x y)
    (U : Transfer.Action.FullNormalPhase a (t : G → E) (t g))
    {P : Set E → H →L[ℂ] H} (spectral : Spectral P)
    (self : ∀ A, MeasurableSet A → IsSelfAdjoint (P A)) (moments : HasMoments P a.koopman)
    (ν : Measure L) [ν.IsAddHaarMeasure] (l : E →L[ℝ] L) {D : Set L} (hD : MeasurableSet D) :
    ∃ x : H, (⇑x) =ᵐ[μ] U.phase ∧
      (∫⁻ s, ENNReal.ofReal (‖P (translatedBand t.adjoint l g D s) x‖ ^ 2) ∂ν) =
        ν D * U.mass := by
  have lp : MemLp U.phase 2 μ :=
    (memLp_const (1 : ℝ)).mono' U.measurable.aestronglyMeasurable (Eventually.of_forall U.bound)
  let x := lp.toLp U.phase
  have hx : ⇑x =ᵐ[μ] U.phase := lp.coeFn_toLp
  have eig : x ∈ a.normalSpace (t : G → E) (t g) := by
    apply (a.normalSpace_iff (t : G → E) _ x).mpr
    intro i
    filter_upwards [hx,(a.preserving (t i)).quasiMeasurePreserving.ae_eq_comp hx,U.eigen i]
      with ω h₁ h₂ h₃
    change x (a.τ (t i) ω) = U.phase (a.τ (t i) ω) at h₂
    rw [h₂,h₁,h₃]
  have eqRange := a.normalSpace_eq_range t spectral self moments iso g
  have mem : x ∈ (P {θ | t.adjoint θ = g}).range := eqRange ▸ eig
  have hm : MeasurableSet {θ | t.adjoint θ = g} :=
    (isClosed_eq t.adjoint.continuous continuous_const).measurableSet
  have fix : P {θ | t.adjoint θ = g} x = x := by
    obtain ⟨y,hy⟩ := mem
    change P {θ | t.adjoint θ = g} y = x at hy
    rw [← hy]
    exact congrArg (fun A : H →L[ℂ] H => A y) (spectral.idempotent hm)
  have nx : ‖x‖ ^ 2 = U.mass.toReal := by
    rw [← Transfer.vector_integral, ← U.energy_eq_mass]
    exact integral_congr_ae (hx.mono fun ω hω => by dsimp only; rw [hω])
  refine ⟨x,hx,?_⟩
  rw [spectral_translated_band_energy spectral ν t.adjoint l g hD,fix,nx,FullNormalPhase.mass,
    ENNReal.ofReal_toReal (measure_ne_top μ _)]

end KoopmanBand

#print axioms spectral_translated_band_energy
#print axioms Transfer.Action.FullNormalPhase.band_energy

end KiwiLean.R403
