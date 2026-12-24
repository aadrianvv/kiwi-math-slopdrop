import KiwiLean.R403SpectralCommutant
import Mathlib.MeasureTheory.Function.AEEqOfLIntegral
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Analysis.InnerProductSpace.Subspace

/-! # Fourier characters span L² of an arbitrary finite spectral measure

Orthogonality makes the Fourier integrals of the real part vanish.
Apply characteristic-function uniqueness to its positive and negative
parts, and repeat with i times the vector. No absolute continuity with
respect to Lebesgue measure is assumed.
-/

set_option autoImplicit false

open Set Filter MeasureTheory ProbabilityTheory Module
open scoped ENNReal lp Classical Topology ComplexConjugate ComplexInnerProductSpace
noncomputable section
namespace KiwiLean.R403.Joint

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] {μ : Measure E}

/-- A character as a function of the spectral variable. -/
def chi (y θ : E) : ℂ := Complex.exp (↑(inner ℝ θ y) * Complex.I)

omit [MeasurableSpace E] [BorelSpace E] in
theorem chi_norm (y θ : E) : ‖chi y θ‖ = 1 := by simp [chi]

omit [MeasurableSpace E] [BorelSpace E] in
theorem chi_neg (y θ : E) : chi (-y) θ = conj (chi y θ) := by
  simp [chi, ← Complex.exp_conj, inner_neg_right]

omit [MeasurableSpace E] [BorelSpace E] in
theorem chi_sub (y z θ : E) : chi (y-z) θ = chi y θ * conj (chi z θ) := by
  rw [← chi_neg, sub_eq_add_neg]
  simp [chi, inner_add_right, add_mul, Complex.exp_add]

theorem integrable_chi_mul {f : E → ℂ} (hf : Integrable f μ) (y : E) :
    Integrable (fun θ => chi y θ * f θ) μ :=
  hf.bdd_mul (show Continuous (chi y) by unfold chi; fun_prop).aestronglyMeasurable
    (Eventually.of_forall fun θ => (chi_norm y θ).le)

private theorem max_difference (a : ℝ) : max a 0 - max (-a) 0 = a := by
  rcases le_total a 0 with h | h
  · rw [max_eq_right h, max_eq_left (neg_nonneg.mpr h), zero_sub, neg_neg]
  · rw [max_eq_left h, max_eq_right (neg_nonpos.mpr h), sub_zero]

omit [BorelSpace E] in
private theorem pos_char {f : E → ℝ} (hf : Integrable f μ) (y : E) :
    charFun (μ.withDensity fun x => ENNReal.ofReal (f x)) y =
      ∫ x, chi y x * (↑(max (f x) 0) : ℂ) ∂μ := by
  rw [charFun_apply, integral_withDensity_eq_integral_toReal_smul₀ hf.aemeasurable.ennreal_ofReal
    (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  apply integral_congr_ae
  exact Eventually.of_forall fun x => by
    dsimp only
    rw [ENNReal.toReal_ofReal', Complex.real_smul, mul_comm]
    rfl

variable [FiniteDimensional ℝ E] [IsFiniteMeasure μ]

theorem real_unique {f : E → ℝ} (hf : Integrable f μ)
    (h : ∀ y, (∫ x, chi y x * (f x : ℂ) ∂μ) = 0) : ∀ᵐ x ∂μ, f x = 0 := by
  let : IsFiniteMeasure (μ.withDensity fun x => ENNReal.ofReal (f x)) :=
    isFiniteMeasure_withDensity_ofReal hf.2
  let : IsFiniteMeasure (μ.withDensity fun x => ENNReal.ofReal (-f x)) :=
    isFiniteMeasure_withDensity_ofReal hf.neg.2
  have he : μ.withDensity (fun x => ENNReal.ofReal (f x)) =
      μ.withDensity (fun x => ENNReal.ofReal (-f x)) := by
    apply Measure.ext_of_charFun
    funext y
    have hp : Integrable (fun x => (↑(max (f x) 0) : ℂ)) μ := hf.pos_part.ofReal
    have hn : Integrable (fun x => (↑(max (-f x) 0) : ℂ)) μ := hf.neg_part.ofReal
    rw [pos_char hf, pos_char (show Integrable (fun x => -f x) μ from hf.neg),
      ← sub_eq_zero, ← integral_sub (integrable_chi_mul hp y)
        (integrable_chi_mul hn y)]
    simpa only [← mul_sub, ← Complex.ofReal_sub, max_difference] using h y
  have hh := (withDensity_eq_iff_of_sigmaFinite hf.aemeasurable.ennreal_ofReal
    hf.neg.aemeasurable.ennreal_ofReal).mp he
  filter_upwards [hh] with x hx
  have he' := congrArg ENNReal.toReal hx
  simp only [ENNReal.toReal_ofReal', Pi.neg_apply] at he'
  rw [← max_difference (f x), he', sub_self]

omit [FiniteDimensional ℝ E] in
theorem mem_chi (μ : Measure E) [IsFiniteMeasure μ] (y : E) :
    MemLp (chi y) 2 μ :=
  MemLp.of_bound (show Continuous (chi y) by unfold chi; fun_prop).aestronglyMeasurable 1
    (Eventually.of_forall fun θ => (chi_norm y θ).le)

def chiLp (μ : Measure E) [IsFiniteMeasure μ] (y : E) : Lp ℂ 2 μ :=
  (mem_chi μ y).toLp _

omit [FiniteDimensional ℝ E] in
theorem coe_chiLp (y : E) : ⇑(chiLp μ y) =ᵐ[μ] chi y := MemLp.coeFn_toLp _

private theorem re_vanish (f : Lp ℂ 2 μ) (h : ∀ y, ⟪f, chiLp μ y⟫ = 0) :
    ∀ᵐ x ∂μ, (f x).re = 0 := by
  have hi : Integrable (fun x => f x) μ := (Lp.memLp f).integrable (by norm_num)
  have hc : Integrable (fun x => conj (f x)) μ := by
    refine hi.norm.mono' hi.1.star (Eventually.of_forall fun x => ?_)
    simp
  apply real_unique (f := fun x => (f x).re) hi.re
  intro y
  have ha (z : E) : (∫ x, chi z x * conj (f x) ∂μ) = 0 := by
    rw [← h z, L2.inner_def]
    apply integral_congr_ae
    filter_upwards [coe_chiLp z] with x hx
    rw [RCLike.inner_apply, hx]
  have hb : (∫ x, chi y x * f x ∂μ) = 0 := by
    have hh := congrArg (conj : ℂ → ℂ) (ha (-y))
    rw [← integral_conj, map_zero] at hh
    simpa only [chi_neg, map_mul, starRingEnd_self_apply] using hh
  calc
    _ = ∫ x, (chi y x * f x + chi y x * conj (f x)) / 2 ∂μ := by
      apply integral_congr_ae
      exact Eventually.of_forall fun x => by dsimp only; rw [Complex.re_eq_add_conj, ← mul_div_assoc, mul_add]
    _ = 0 := by
      rw [integral_div, integral_add (integrable_chi_mul hi y) (integrable_chi_mul hc y),
        ha, hb, add_zero, zero_div]

theorem chi_dense (μ : Measure E) [IsFiniteMeasure μ] :
    (Submodule.span ℂ (range (chiLp μ))).topologicalClosure = ⊤ := by
  let V := (Submodule.span ℂ (range (chiLp μ))).topologicalClosure
  apply Submodule.orthogonal_eq_bot_iff.mp
  apply eq_bot_iff.mpr
  intro f hf
  have hh (y : E) : ⟪f, chiLp μ y⟫ = 0 :=
    (V.mem_orthogonal' f).mp hf _
      (Submodule.le_topologicalClosure _ (Submodule.subset_span (mem_range_self y)))
  have hi (y : E) : ⟪Complex.I • f, chiLp μ y⟫ = 0 := by
    rw [inner_smul_left, hh, mul_zero]
  change f = 0
  apply Lp.ext
  filter_upwards [re_vanish f hh, re_vanish _ hi, Lp.coeFn_smul Complex.I f,
    Lp.coeFn_zero ℂ 2 μ] with x hx hy he hz
  rw [he, Pi.smul_apply, smul_eq_mul, Complex.I_mul_re, neg_eq_zero] at hy
  rw [hz, Pi.zero_apply]
  exact Complex.ext hx hy

end KiwiLean.R403.Joint

