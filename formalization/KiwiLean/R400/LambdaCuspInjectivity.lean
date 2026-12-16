import KiwiLean.R400.ThetaLambdaCovering
import Mathlib.Analysis.Analytic.OfScalars

/-!
# R400: the actual theta ratio is injective in the nome near its cusp

The numerator has exactly the factor 16q. The two remaining theta
cores are bounded-coefficient analytic power series equal to one at
zero. The actual lambda function therefore has an inverse in the
nome near zero. Equality of nomes means exactly a translation by
an even integer in the upper half-plane.
-/

set_option autoImplicit false

namespace KiwiLean.R400.LambdaCuspInjectivity

open Set Filter UpperHalfPlane
open JacobiProduct StripAmplitude ThetaLambdaLaw ThetaCusp
open LambdaFiniteSymmetries SampleD IntervalReplay
open scoped Topology MatrixGroups ENNReal NNReal
noncomputable section

private def core (t : ℕ) : ℂ → ℂ := powerSeries (thetaCoefficient t)

private theorem core_zero (t : ℕ) : core t 0 = 1 := by
  have estimate := norm_core_sub_one_le t (q := 0) (by norm_num)
  apply sub_eq_zero.mp
  exact norm_eq_zero.mp (le_antisymm (estimate.trans_eq (by norm_num)) (norm_nonneg _))

private theorem core_analyticAt_zero (t : ℕ) : AnalyticAt ℂ (core t) 0 := by
  let coefficients := fun n : ℕ => (thetaCoefficient t n : ℂ)
  let p := FormalMultilinearSeries.ofScalars ℂ coefficients
  have radius : (1 : ℝ≥0∞) ≤ p.radius := by
    apply p.le_radius_of_bound (r := 1) 2
    intro n
    change ‖coefficients n • ContinuousMultilinearMap.mkPiAlgebraFin ℂ n ℂ‖ * (1 : ℝ) ^ n ≤ 2
    rw [one_pow, mul_one, norm_smul, ContinuousMultilinearMap.norm_mkPiAlgebraFin, mul_one]
    rw [show coefficients n = (thetaCoefficient t n : ℂ) by rfl, Complex.norm_natCast]
    exact_mod_cast thetaCoefficient_le_two t n
  have sumEquation : p.sum = core t := by
    funext q
    change FormalMultilinearSeries.ofScalarsSum coefficients q = powerSeries (thetaCoefficient t) q
    rw [FormalMultilinearSeries.ofScalars_sum_eq]
    rfl
  rw [← sumEquation]
  exact (p.hasFPowerSeriesOnBall (zero_lt_one.trans_le radius)).hasFPowerSeriesAt.analyticAt

/-- The literal holomorphic extension in q of the actual theta ratio. -/
def lambdaOfNome (q : ℂ) : ℂ := 16 * q * (core 2 q / core 1 q) ^ 4

theorem lambdaOfNome_zero : lambdaOfNome 0 = 0 := by simp [lambdaOfNome]

private theorem coreRatio_analyticAt_zero : AnalyticAt ℂ (fun q => (core 2 q / core 1 q) ^ 4) 0 :=
  ((core_analyticAt_zero 2).div (core_analyticAt_zero 1) (by rw [core_zero]; exact one_ne_zero)).pow 4

theorem lambdaOfNome_analyticAt_zero : AnalyticAt ℂ lambdaOfNome 0 :=
  (analyticAt_const.mul analyticAt_id).mul coreRatio_analyticAt_zero

theorem lambdaOfNome_hasDerivAt_zero : HasDerivAt lambdaOfNome 16 0 := by
  have linear := (hasDerivAt_id (0 : ℂ)).const_mul (16 : ℂ)
  have product := linear.mul coreRatio_analyticAt_zero.differentiableAt.hasDerivAt
  change HasDerivAt ((fun y : ℂ => 16 * y) * fun q => (core 2 q / core 1 q) ^ 4) 16 0
  simpa [core_zero] using product

/-- Injectivity is only needed on a genuine open disk at q=0, not
on a whole standard modular fundamental domain. -/
theorem exists_nome_disk_inj : ∃ ε : ℝ, 0 < ε ∧ Set.InjOn lambdaOfNome (Metric.ball 0 ε) := by
  have nonzero : deriv lambdaOfNome 0 ≠ 0 := by
    rw [lambdaOfNome_hasDerivAt_zero.deriv]
    norm_num
  let strict := lambdaOfNome_analyticAt_zero.hasStrictDerivAt.hasStrictFDerivAt_equiv nonzero
  let e := strict.toOpenPartialHomeomorph lambdaOfNome
  obtain ⟨ε, εPos, includes⟩ := Metric.isOpen_iff.mp e.open_source 0 strict.mem_toOpenPartialHomeomorph_source
  exact ⟨ε, εPos, fun _ xIn _ yIn same => e.injOn (includes xIn) (includes yIn) same⟩

private theorem quarterPrefactor_fourth (τ : ℂ) :
    quarterPrefactor τ ^ 4 = 16 * exactNome τ := by
  rw [quarterPrefactor, mul_pow, ← Complex.exp_nat_mul]
  unfold exactNome
  norm_num only [Nat.cast_ofNat]
  have phase : (4 : ℂ) * ((Complex.I * (Real.pi : ℂ) / 4) * τ) =
      Complex.I * (Real.pi : ℂ) * τ := by ring
  rw [phase]

/-- Exact compatibility with the already checked actual ratio on ℍ. -/
theorem upperLambda_eq_lambdaOfNome (τ : ℍ) :
    upperLambda τ = lambdaOfNome (exactNome (τ : ℂ)) := by
  unfold upperLambda thetaLambda thetaSeries
  have prefOne : thetaPrefactor 1 (τ : ℂ) = 1 := rfl
  have prefTwo : thetaPrefactor 2 (τ : ℂ) = quarterPrefactor (τ : ℂ) := rfl
  rw [prefOne, one_mul, prefTwo, mul_pow, quarterPrefactor_fourth]
  unfold lambdaOfNome core
  rw [div_pow, mul_div_assoc]

/-- Equal nomes give an actual even integral translation (not just
equality after applying the theta function). -/
theorem same_nome_even_translation (τ σ : ℍ)
    (equals : exactNome (τ : ℂ) = exactNome (σ : ℂ)) :
    ∃ n : ℤ, τ = ModularGroup.T ^ (2 * n) • σ := by
  unfold exactNome at equals
  obtain ⟨n, equation⟩ := Complex.exp_eq_exp_iff_exists_int.mp equals
  refine ⟨n, ?_⟩
  rw [UpperHalfPlane.modular_T_zpow_smul]
  apply UpperHalfPlane.ext
  rw [UpperHalfPlane.coe_vadd]
  apply mul_left_cancel₀ (mul_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
  push_cast
  linear_combination equation

/-- Uniformly high points are in the checked open nome disk, with
no condition on their real parts. -/
theorem eventually_small_nome_at_height {ε : ℝ} (εPos : 0 < ε) :
    ∃ Y : ℝ, ∀ τ : ℍ, Y ≤ τ.im → ‖exactNome (τ : ℂ)‖ < ε := by
  have tend : Tendsto (fun y : ℝ => Real.exp (-Real.pi * y)) atTop (𝓝 0) := by
    have neg := tendsto_neg_atTop_atBot.comp (tendsto_id.const_mul_atTop Real.pi_pos)
    simpa only [Function.comp_def, neg_mul, id_eq] using Real.tendsto_exp_atBot.comp neg
  obtain ⟨Y, height⟩ := eventually_atTop.1 ((tendsto_order.mp tend).2 ε εPos)
  refine ⟨Y, fun τ small => ?_⟩
  rw [norm_nome]
  exact height τ.im small

end

end KiwiLean.R400.LambdaCuspInjectivity
