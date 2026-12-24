import KiwiLean.R403SpectralCommutant

/-!
# R403 §4: the scalar spectral measures of twisted translations

The fibre measure at s is shifted by the tangent frequency t(s), then
integrated in s. The resulting finite measure simultaneously computes
the cutoff energy and the characteristic function on section space.
-/

open Filter MeasureTheory ProbabilityTheory TopologicalSpace Set
open scoped ENNReal ComplexInnerProductSpace
noncomputable section
namespace KiwiLean.R403.Trace

variable {E L H : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup L] [InnerProductSpace ℝ L]
    [MeasurableSpace L] [BorelSpace L] [FiniteDimensional ℝ L]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {P : Set E → H →L[ℂ] H} {T : E → H →L[ℂ] H}

def frequencyShift (t : L →L[ℝ] E) (B : Set E) (s : L) : Set E :=
  (fun θ ↦ t s + θ) ⁻¹' B

def twistedTranslation (t : L →L[ℝ] E) (T : E → H →L[ℂ] H) (y : E) (s : L) :
    H →L[ℂ] H :=
  Complex.exp (↑(inner ℝ (t s) y) * Complex.I) • T y

omit [InnerProductSpace ℂ H] [CompleteSpace H] in
lemma section_energy (f : Sections L H) :
    ∫⁻ s, ENNReal.ofReal (‖f s‖ ^ 2) = ENNReal.ofReal (‖f‖ ^ 2) := by
  simpa only [Lp.toLp_coeFn] using energy_eq (Lp.memLp f)

variable [SeparableSpace H]

lemma measurable_shifted_apply (hP : Spectral P)
    (hself : ∀ A, MeasurableSet A → IsSelfAdjoint (P A)) (t : L →L[ℝ] E)
    {B : Set E} (hb : MeasurableSet B) (f : Sections L H) :
    StronglyMeasurable (fun s ↦ P (frequencyShift t B s) (f s)) := by
  let := borel H
  let : BorelSpace H := ⟨rfl⟩
  have hm : MeasurableSet {z : L × E | z.2 ∈ frequencyShift t B z.1} :=
    hb.preimage (show Continuous (fun z : L × E ↦ t z.1 + z.2) by fun_prop).measurable
  have he := measurable_uncurry_of_continuous_of_measurable
    (u := fun x s ↦ P (frequencyShift t B s) x)
    (fun s ↦ (P _).continuous) (fun x ↦ (hP.measurable_column hself hm x).measurable)
  exact (he.comp ((Lp.stronglyMeasurable f).measurable.prodMk measurable_id)).stronglyMeasurable

/-- Compute the spectral measure for one vector in the section space. -/
theorem twisted_moments (hP : Spectral P)
    (hself : ∀ A, MeasurableSet A → IsSelfAdjoint (P A)) (ht : HasMoments P T)
    (t : L →L[ℝ] E) {B : Set E} (hb : MeasurableSet B)
    {A : EndSec L H} (ha : Acts A (fun s ↦ P (frequencyShift t B s)))
    {Y : E → EndSec L H} (hy : ∀ y, Acts (Y y) (twistedTranslation t T y))
    (f : Sections L H) :
    ∃ μ : Measure E, IsFiniteMeasure μ ∧ (μ B).toReal = ‖A f‖ ^ 2 ∧
      ∀ y, charFun μ y = ⟪f, Y y f⟫ := by
  choose σ hfin hmass hchar using ht
  let κ (s : L) := (σ (f s)).map (fun θ ↦ t s + θ)
  have he (D : Set E) (hd : MeasurableSet D) (s : L) :
      κ s D = ENNReal.ofReal (‖P (frequencyShift t D s) (f s)‖ ^ 2) := by
    have hm : MeasurableSet (frequencyShift t D s) := hd.preimage (by fun_prop)
    rw [← hmass _ _ hm, ENNReal.ofReal_toReal (measure_ne_top _ _)]
    exact Measure.map_apply (by fun_prop) hd
  have hk : Measurable κ := by
    apply Measure.measurable_of_measurable_coe
    intro D hd
    simp_rw [he D hd]
    exact ((measurable_shifted_apply hP hself t hd f).norm.measurable.pow_const 2).ennreal_ofReal
  let K : Kernel L E := ⟨κ, hk⟩
  let ν : Kernel Unit L := Kernel.const Unit volume
  let μ : Measure E := (K ∘ₖ ν) ()
  have hμ (D : Set E) (hd : MeasurableSet D) :
      μ D = ∫⁻ s, ENNReal.ofReal (‖P (frequencyShift t D s) (f s)‖ ^ 2) := by
    change (K ∘ₖ ν) () D = _
    rw [Kernel.comp_apply' _ _ _ hd]
    exact lintegral_congr_ae (Eventually.of_forall (he D hd))
  have hf : IsFiniteMeasure μ := by
    constructor
    rw [hμ _ MeasurableSet.univ]
    apply lt_of_le_of_lt _ (ENNReal.ofReal_lt_top (r := ‖f‖ ^ 2))
    rw [← section_energy]
    apply lintegral_mono
    intro s
    have hproj : IsStarProjection (P univ) :=
      ⟨hP.idempotent MeasurableSet.univ, hself _ MeasurableSet.univ⟩
    have hle : ‖P univ (f s)‖ ≤ ‖f s‖ := by
      exact ((P univ).le_opNorm _).trans (mul_le_of_le_one_left (norm_nonneg _)
        (operator_norm_le_one hproj))
    change ENNReal.ofReal (‖P univ (f s)‖ ^ 2) ≤ _
    exact ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (norm_nonneg _) hle 2)
  refine ⟨μ, hf, ?_, ?_⟩
  · have hm : μ B = ENNReal.ofReal (‖A f‖ ^ 2) := by
      rw [hμ _ hb, ← section_energy]
      apply lintegral_congr_ae
      filter_upwards [ha f] with s hs
      rw [hs]
    rw [hm, ENNReal.toReal_ofReal (sq_nonneg _)]
  · intro y
    have hl : charFun μ y = ∫ s, charFun (κ s) y :=
      Kernel.integral_comp (η := K) (κ := ν) (a := ()) (integrable_character μ y)
    rw [hl, L2.inner_def]
    apply integral_congr_ae
    filter_upwards [hy y f] with s hs
    rw [hs]
    simp only [κ, charFun_map_const_add, hchar, twistedTranslation,
      smul_apply, inner_smul_right, mul_comm]

/-- Every operator intertwining the twisted translations, together with
its adjoint, commutes with every Borel shifted cutoff. -/
theorem commute_shifted (hP : Spectral P)
    (hself : ∀ A, MeasurableSet A → IsSelfAdjoint (P A)) (ht : HasMoments P T)
    (t : L →L[ℝ] E) {B : Set E} (hb : MeasurableSet B)
    {A : EndSec L H} (ha : Acts A (fun s ↦ P (frequencyShift t B s)))
    {Y : E → EndSec L H} (hy : ∀ y, Acts (Y y) (twistedTranslation t T y))
    {X : EndSec L H} (hc : ∀ y, Commute X (Y y)) (hc' : ∀ y, Commute (star X) (Y y)) :
    Commute X A := by
  refine commute_cutoff (ha.projection ?_) (twisted_moments hP hself ht t hb ha hy) hc hc'
  intro s
  have hm : MeasurableSet (frequencyShift t B s) := hb.preimage (by fun_prop)
  exact ⟨hP.idempotent hm, hself _ hm⟩

#print axioms twisted_moments
#print axioms commute_shifted
end KiwiLean.R403.Trace
