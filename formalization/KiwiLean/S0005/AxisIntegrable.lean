import KiwiLean.S0005.AxisObs
import KiwiLean.S0005.RawMoments
import Mathlib.Probability.Distributions.Gaussian.Fernique

/-! S0005. The scalar modes have uniform moments of every order
on the unit time interval. -/
noncomputable section
namespace KiwiLean.S0005.Axis.Polar
open Set ProbabilityTheory MeasureTheory
set_option autoImplicit false

variable {d : ℕ} {e : Space d} {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {W : ℝ → Ω → Space d}

theorem scaled_law (d : ℕ) (s : ℝ) :
    HasLaw (fun v => Real.sqrt s • v) (scaledGaussian d s) (stdGaussian (Space d)) :=
  ⟨by fun_prop,rfl⟩

theorem Brownian.at_law (h : Brownian μ W) {t : ℝ} (ht : 0 < t) (h1 : t ≤ 1) :
    HasLaw (W t) (scaledGaussian d t) μ := by
  have he := h.increment le_rfl ht h1
  rw [sub_zero] at he
  refine he.congr ?_
  filter_upwards [h.start] with ω hω
  simp [hω]

theorem Brownian.nonzero (h : Brownian μ W) (p : Heat e) {s : ℝ} (hs : 0 < s) (h1 : s ≤ 1) :
    ∀ᵐ ω ∂μ, W s ω ≠ 0 := by
  have hm : Measurable (fun z : Space d => z ≠ 0) := measurableSet_setOfPred.mp
    (measurableSet_singleton (0:Space d)).compl
  rw [(h.at_law hs h1).ae_iff hm,←(scaled_law d s).ae_iff hm]
  exact p.nonzero.mono (fun _ nz => smul_ne_zero (Real.sqrt_pos.mpr hs).ne' nz)

theorem Brownian.interior (h : Brownian μ W) (p : Heat e) {s : ℝ} (hs : 0 < s) (h1 : s ≤ 1) :
    ∀ᵐ ω ∂μ, |direction e W s ω| < 1 := by
  have hm : Measurable (fun z : Space d => |proj e z| < 1) :=
    measurableSet_setOfPred.mp (measurableSet_lt (continuous_abs.measurable.comp (proj_meas e)) measurable_const)
  unfold direction
  rw [(h.at_law hs h1).ae_iff hm,←(scaled_law d s).ae_iff hm]
  simp_rw [proj_sqrt _ hs]
  exact p.interior

theorem value_norm (p : Heat e) (l : Test) (a : Mode) (z : Space d) :
    ‖value e l a z‖ ≤ ‖z‖ ^ (2*a.p) := by
  have hz : |proj e z| ≤ 1 := (proj_bound e z).trans_eq p.unit
  rw [value,val,norm_mul,norm_mul,wave_norm,mul_one,norm_pow,Complex.norm_real,
    Complex.norm_real,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg (norm_nonneg _)]
  exact mul_le_of_le_one_left (by positivity) (l.bound hz)

theorem gaussian_moment (d m : ℕ) :
    Integrable (fun z => ‖z‖ ^ m) (stdGaussian (Space d)) :=
  (IsGaussian.memLp_id _ m (by simp)).integrable_norm_pow'

variable [IsProbabilityMeasure μ]

theorem Brownian.valueBounds (h : Brownian μ W) (p : Heat e) (l : Test) (a : Mode) :
    PowerBounds μ (fun s ω => value e l a (W s ω)) := by
  intro m
  let f (z : Space d) := ‖value e l a z‖ ^ m
  let g (z : Space d) := ‖z‖ ^ (2*a.p*m)
  have hg : Integrable g (stdGaussian (Space d)) := gaussian_moment ..
  have hf : Measurable f := (value_meas e l a).norm.pow_const m
  refine ⟨max (f 0) (∫ z, g z ∂stdGaussian (Space d)), fun s hs => ?_⟩
  change Integrable (f ∘ W s) μ ∧ (∫ ω, (f ∘ W s) ω ∂μ) ≤ _
  rcases hs.1.eq_or_lt with rfl | hs'
  · have he : f ∘ W 0 =ᵐ[μ] fun _ => f 0 := by
      filter_upwards [h.start] with ω hω
      simp [hω]
    rw [integral_congr_ae he]
    exact ⟨(integrable_const _).congr he.symm, by simp⟩
  let S (z : Space d) := Real.sqrt s • z
  have hm : Measurable S := by unfold S; fun_prop
  have hb (z : Space d) : ‖(f ∘ S) z‖ ≤ g z := by
    have hc : ‖S z‖ ≤ ‖z‖ := by
      rw [show S z = Real.sqrt s • z from rfl,norm_smul,Real.norm_of_nonneg (Real.sqrt_nonneg _)]
      exact mul_le_of_le_one_left (norm_nonneg _) ((Real.sqrt_le_sqrt hs.2).trans_eq Real.sqrt_one)
    rw [Function.comp_apply,Real.norm_of_nonneg (show 0 ≤ f (S z) by unfold f; positivity)]
    unfold f g
    rw [pow_mul]
    exact pow_le_pow_left₀ (norm_nonneg _) ((value_norm p _ _ _).trans
      (pow_le_pow_left₀ (norm_nonneg _) hc _)) _
  have hi : Integrable (f ∘ S) (stdGaussian (Space d)) :=
    hg.mono' (hf.comp hm).aestronglyMeasurable (Filter.Eventually.of_forall hb)
  have hi' : Integrable f (scaledGaussian d s) :=
    (integrable_map_measure hf.aestronglyMeasurable hm.aemeasurable).mpr hi
  refine ⟨(h.at_law hs' hs.2).integrable_comp hi', ?_⟩
  rw [(h.at_law hs' hs.2).integral_comp hi'.aestronglyMeasurable,
    ← (scaled_law d s).integral_comp hi'.aestronglyMeasurable]
  exact (integral_mono hi hg (fun z => (le_abs_self _).trans (hb z))).trans (le_max_right ..)

#print axioms Brownian.valueBounds
end KiwiLean.S0005.Axis.Polar
