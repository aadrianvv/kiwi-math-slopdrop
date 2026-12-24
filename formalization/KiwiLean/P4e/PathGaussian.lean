import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic
import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap
import Mathlib.MeasureTheory.Measure.LevyConvergence
import Mathlib.Analysis.SpecialFunctions.Bernstein

/-! Finite-dimensional Gaussianity of a centered continuous process on
the unit interval implies Gaussianity as a Banach-space valued variable.
Bernstein approximation suffices, without any pathwise moment assumption. -/
namespace KiwiLean.P4e
open Filter MeasureTheory ProbabilityTheory
open scoped unitInterval Topology NNReal
noncomputable section

abbrev Trajectory := C(I, ℝ)

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

private theorem char_zero (v : ℝ≥0) (t : ℝ) :
    charFun (gaussianReal 0 v) t = Complex.exp (Complex.ofReal (-(v:ℝ)*t^2/2)) := by
  rw [charFun_gaussianReal]
  congr 1
  push_cast
  ring

/-- Almost sure limits of centered real Gaussian random variables remain
centered Gaussian. A single nonvanishing frequency identifies the variance. -/
theorem gaussian_limit [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ} {Y : Ω → ℝ}
    (hX : ∀ n, HasGaussianLaw (X n) P) (h0 : ∀ n, (∫ x, X n x ∂P) = 0)
    (hY : AEMeasurable Y P) (hl : ∀ᵐ ω ∂P, Tendsto (fun n ↦ X n ω) atTop (𝓝 (Y ω))) :
    ∃ v : ℝ≥0, P.map Y = gaussianReal 0 v := by
  have := (Measure.isProbabilityMeasure_map_iff hY).mpr inferInstance
  let v (n : ℕ) := (Var[X n; P]).toNNReal
  have h : ∀ t : ℝ, Tendsto
      (fun n ↦ Complex.exp (Complex.ofReal (-(v n:ℝ)*t^2/2))) atTop (𝓝 (charFun (P.map Y) t)) := by
    intro t
    refine ((tendstoInDistribution_of_ae_tendsto
      (fun n ↦ (hX n).aemeasurable) hY hl).tendsto_charFun t).congr' ?_
    exact Eventually.of_forall fun n ↦ by
      dsimp only
      rw [(hX n).map_eq_gaussianReal, h0, char_zero]
  have hev : ∀ᶠ t : ℝ in 𝓝[>] 0, charFun (P.map Y) t ≠ 0 :=
    (continuous_charFun (μ := P.map Y)).continuousAt.eventually_ne (by simp [charFun_zero]) |>.filter_mono nhdsWithin_le_nhds
  obtain ⟨t, hφ, ht⟩ := (hev.and self_mem_nhdsWithin).exists
  have ht0 : (0:ℝ) < t := ht
  let w := -2 * Real.log ‖charFun (P.map Y) t‖ / t^2
  have hlim : Tendsto (fun n ↦ (v n : ℝ)) atTop (𝓝 w) := by
    refine (((((h t).norm.log (norm_ne_zero_iff.mpr hφ))).const_mul (-2)).div_const
      (t^2)).congr' ?_
    exact Eventually.of_forall fun n ↦ by
      dsimp only
      rw [Complex.norm_exp_ofReal, Real.log_exp]
      field_simp
  have hw : 0 ≤ w := ge_of_tendsto hlim (Eventually.of_forall fun n ↦ (v n).coe_nonneg)
  refine ⟨w.toNNReal, ?_⟩
  apply Measure.ext_of_charFun
  funext u
  rw [char_zero, Real.coe_toNNReal _ hw]
  exact tendsto_nhds_unique (h u) (((hlim.neg.mul_const (u^2)).div_const 2).ofReal.cexp)

private theorem bernstein_linear (f : Trajectory) (L : StrongDual ℝ Trajectory) (n : ℕ) :
    L (bernsteinApproximation n f) =
      ∑ i : Fin (n+1), L (bernstein n i) * f (bernstein.z i) := by
  unfold bernsteinApproximation
  rw [map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hi : bernstein n i • ContinuousMap.const I (f (bernstein.z i)) =
      f (bernstein.z i) • bernstein n i := by
    ext x
    simp [mul_comm]
  rw [hi, map_smul, smul_eq_mul, mul_comm]

theorem path_gaussian {X : Ω → Trajectory} (hm : AEMeasurable X P)
    (hg : IsGaussianProcess (fun t ω ↦ X ω t) P)
    (h0 : ∀ t, (∫ ω, X ω t ∂P) = 0) : IsGaussian (P.map X) := by
  have := hg.isProbabilityMeasure
  refine isGaussian_of_map_eq_gaussianReal fun L ↦ ?_
  rw [AEMeasurable.map_map_of_aemeasurable (by fun_prop) hm]
  let S (n : ℕ) (ω : Ω) := ∑ i : Fin (n+1), L (bernstein n i) * X ω (bernstein.z i)
  have hs : ∀ n, HasGaussianLaw (S n) P := fun n ↦
    ((hg.comp_right (@bernstein.z n)).smul
      (fun i : Fin (n+1) ↦ L (bernstein n i))).hasGaussianLaw_fun_sum («I» := Finset.univ)
  have hz : ∀ n, (∫ ω, S n ω ∂P) = 0 := by
    intro n
    unfold S
    rw [integral_finsetSum]
    · simp [integral_const_mul, h0]
    · exact fun i _ ↦ (hg.hasGaussianLaw_eval _).integrable.const_mul _
  refine ⟨0, gaussian_limit hs hz (L.measurable.comp_aemeasurable hm) ?_⟩
  refine Eventually.of_forall fun ω ↦ ?_
  simpa only [Function.comp_def, bernstein_linear, S] using
    (L.continuous.tendsto (X ω)).comp (bernsteinApproximation_uniform (X ω))

#print axioms gaussian_limit
#print axioms path_gaussian
end
end KiwiLean.P4e
