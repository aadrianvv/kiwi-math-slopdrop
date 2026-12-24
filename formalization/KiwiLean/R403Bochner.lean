import KiwiLean.R403OrbitBochner
import Mathlib.MeasureTheory.Measure.LevyConvergence
import Mathlib.MeasureTheory.Measure.Prokhorov
import Mathlib.MeasureTheory.Measure.LevyProkhorovMetric

/-! # Spectral representation of a strongly continuous unitary action

The dilated pulse laws have pointwise convergent characteristic
functions. Tightness, Prokhorov compactness and Lévy convergence
give scalar Bochner measures. The cyclic construction then produces
joint spectral projections. No spectral theorem for group actions
is used as an input.
-/

set_option autoImplicit false

open Set Filter MeasureTheory
open scoped ENNReal Classical Topology ComplexConjugate ComplexInnerProductSpace Real

noncomputable section
namespace KiwiLean.R403

variable {E H : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {T : E → H →L[ℂ] H}

namespace Joint
open Transfer

private theorem probability_limit {μ : ℕ → Measure E} [∀ n, IsProbabilityMeasure (μ n)]
    {f : E → ℂ} (hc : ContinuousAt f 0)
    (ht : ∀ t, Tendsto (fun n => charFun (μ n) t) atTop (𝓝 (f t))) :
    ∃ ν : Measure E, IsProbabilityMeasure ν ∧ ∀ t, charFun ν t = f t := by
  let m : ℕ → ProbabilityMeasure E := fun n => ⟨μ n, inferInstance⟩
  have he : {x : Measure E | ∃ ν ∈ range m, ↑ν = x} = range μ := by
    ext x
    constructor
    · rintro ⟨_, ⟨n, rfl⟩, rfl⟩
      exact mem_range_self n
    · rintro ⟨n, rfl⟩
      exact ⟨m n, mem_range_self _, rfl⟩
  have h : IsCompact (closure (range m)) :=
    isCompact_closure_of_isTightMeasureSet (by rw [he]; exact isTightMeasureSet_of_tendsto_charFun hc ht)
  obtain ⟨ν, _, φ, hφ, hν⟩ :=
    h.tendsto_subseq (x := m) (fun n => subset_closure (mem_range_self n))
  exact ⟨ν, ν.prop, fun t =>
    tendsto_nhds_unique (ProbabilityMeasure.tendsto_iff_tendsto_charFun.mp hν t)
      ((ht t).comp hφ.tendsto_atTop)⟩

theorem unit_law (h0 : T 0 = 1) (hT : ∀ y z, T (y+z) = T y * T z)
    (hi : ∀ y x, ‖T y x‖ = ‖x‖) (hc : ∀ x, Continuous (fun y => T y x))
    {x : H} (hx : ‖x‖ = 1) :
    ∃ ν : Measure E, IsProbabilityMeasure ν ∧ ∀ y, charFun ν y = ⟪x,T y x⟫ := by
  obtain ⟨c, h⟩ := exists_pulse E
  choose μ hμ he using fun n => pulse_probability h0 hT hi hc hx (h.dilated (radius_pos n))
  let : ∀ n, IsProbabilityMeasure (μ n) := hμ
  refine probability_limit (μ := μ) (continuous_const.inner (hc x)).continuousAt (fun y => ?_)
  simp_rw [he]
  have hl := Complex.continuous_ofReal.continuousAt.tendsto.comp (h.overlap_tendsto y)
  simpa only [Function.comp_def, Complex.ofReal_one, one_mul] using hl.mul_const ⟪x,T y x⟫

end Joint

/-- Scalar Bochner representation of the diagonal orbit matrix coefficients. -/
theorem scalar_bochner (h0 : T 0 = 1) (hT : ∀ y z, T (y+z) = T y * T z)
    (hi : ∀ y x, ‖T y x‖ = ‖x‖) (hc : ∀ x, Continuous (fun y => T y x)) (x : H) :
    ∃ σ : Measure E, IsFiniteMeasure σ ∧ ∀ y, charFun σ y = ⟪x, T y x⟫ := by
  by_cases hx : x = 0
  · exact ⟨0, inferInstance, fun y => by simp [hx]⟩
  let w := ((↑‖x‖ : ℂ)⁻¹) • x
  have hw : ‖w‖ = 1 := by
    unfold w
    rw [norm_smul, norm_inv, Complex.norm_real,
      Real.norm_of_nonneg (norm_nonneg _), inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx)]
  have he : (↑‖x‖ : ℂ) • w = x :=
    smul_inv_smul₀ (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hx)) _
  obtain ⟨ν, hν, hv⟩ := Joint.unit_law h0 hT hi hc hw
  let d := ENNReal.ofReal (‖x‖ ^ 2)
  have hd : d ≠ ∞ := ENNReal.ofReal_ne_top
  refine ⟨d • ν, ?_, fun y => ?_⟩
  · constructor
    rw [Measure.smul_apply, measure_univ, smul_eq_mul, mul_one]
    exact lt_top_iff_ne_top.mpr hd
  · calc
      _ = d.toReal • charFun ν y := by rw [charFun_apply, integral_smul_measure, charFun_apply]
      _ = ⟪(↑‖x‖ : ℂ) • w, T y ((↑‖x‖ : ℂ) • w)⟫ := by
        rw [hv, Complex.real_smul]
        conv_rhs => rw [map_smul, inner_smul_left, inner_smul_right, Complex.conj_ofReal]
        dsimp only [d]
        rw [ENNReal.toReal_ofReal (sq_nonneg _), Complex.ofReal_pow, sq, mul_assoc]
      _ = _ := by rw [he]

/-- Joint spectral projections with the scalar moment laws needed for
the stationary comparison. The input action need not be norm-continuous. -/
theorem joint_spectral (h0 : T 0 = 1) (hT : ∀ y z, T (y+z) = T y * T z)
    (hi : ∀ y x, ‖T y x‖ = ‖x‖) (hc : ∀ x, Continuous (fun y => T y x)) :
    ∃ P : Set E → H →L[ℂ] H,
      (∀ B, MeasurableSet B → IsStarProjection (P B)) ∧ HasMoments P T :=
  joint_spectral_of_scalar h0 hT hi (scalar_bochner h0 hT hi hc)

end KiwiLean.R403

