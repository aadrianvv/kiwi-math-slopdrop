module

public import KiwiLean.R192.OppositeMomentKernel
public import Mathlib.Probability.Independence.Integration
public import Mathlib.Probability.IdentDistrib

@[expose] public section

/-!
# R192 §3: Eq. (6) from the exact mixed-discriminant input (3)

For the actual normalized anchor B, the deterministic sample
identity has a nonnegative product parameter integral. Joint
measurability permits Tonelli, and the full-slot case of (3) is
the sole probabilistic inequality applied inside. The finite
product of scalar Mellin integrals supplies the exact constant.
Independence factors the nonnegative determinant sample and
equality of laws identifies the negative moment.

The conclusion is in ENNReal; neither determinant moment must be
finite. The input in (3) can be the actual ordinary expectation,
because each fixed positive list gives a bounded mixed discriminant.
This does not prove (3) or construct a coupled stable pair.
-/

namespace KiwiLean.R192.OppositeMomentTonelli

open MeasureTheory ProbabilityTheory Set
open R192.ResolventMonotonicity R192.ScalarMellinBeta
open R192.OppositeDeterminantIntegral R192.OppositeMomentKernel
open scoped BigOperators ENNReal MatrixOrder Matrix.Norms.L2Operator

noncomputable section

variable {n : ℕ}

local instance parameterMeasure_sigmaFinite (n : ℕ) : SigmaFinite (parameterMeasure n) := by
  unfold parameterMeasure
  infer_instance

/-- The product measure integral of the scalar lower-bound
integrand. Finiteness here follows from the actual scalar Mellin
integrability, not from any moment bound on random matrices. -/
theorem parameter_lower_integral {α β : ℝ} (βpos : 0 < β) (βlt : β < α) :
    (∫⁻ r, rayWeight β r * ENNReal.ofReal (splitMass α r) ∂parameterMeasure n) =
      ENNReal.ofReal ((∫ u in Ioi (0 : ℝ), mellinKernel α β u)^n) := by
  have finite : Integrable (fun r : Fin n → ℝ => ∏ i, mellinKernel α β (r i))
      (parameterMeasure n) :=
    Integrable.fintype_prod (fun _ => integrableOn_mellinKernel βpos βlt)
  have nonnegative : 0 ≤ᵐ[parameterMeasure n] (fun r : Fin n → ℝ => ∏ i, mellinKernel α β (r i)) :=
    (parameter_ae_positive n).mono fun r hr =>
      Finset.prod_nonneg (fun i _ => by
        have positive := hr i
        unfold mellinKernel
        positivity)
  calc
    _ = ∫⁻ r : Fin n → ℝ, ENNReal.ofReal (∏ i, mellinKernel α β (r i)) ∂parameterMeasure n := by
      apply lintegral_congr_ae
      filter_upwards [parameter_ae_positive n] with r hr
      have weights : 0 ≤ ∏ i, r i ^ (β - 1) :=
        Finset.prod_nonneg (fun i _ => Real.rpow_nonneg (hr i).le _)
      rw [rayWeight, ← ENNReal.ofReal_mul weights, splitMass, ← Finset.prod_mul_distrib]
      simp only [mellinKernel, div_eq_mul_inv]
    _ = ENNReal.ofReal (∫ r : Fin n → ℝ, ∏ i, mellinKernel α β (r i) ∂parameterMeasure n) :=
      (ofReal_integral_eq_lintegral_ofReal finite nonnegative).symm
    _ = _ := by
      change ENNReal.ofReal (∫ r : Fin n → ℝ, ∏ i, mellinKernel α β (r i)
        ∂Measure.pi (fun _ : Fin n => rayMeasure)) = _
      rw [integral_fintype_prod_eq_pow (mellinKernel α β), Fintype.card_fin]
      rfl

section Random

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
variable {S T : Ω → Mat n}

/-- The exact full-slot input from (3) in the manuscript's
ordinary expectation notation. The moment theorem needs no
inequalities for incomplete slot lists. -/
def MixedBound3 (α : ℝ) (S T : Ω → Mat n) (μ : Measure Ω) : Prop :=
  ∀ r : Fin n → ℝ, (∀ i, 0 < r i) →
    splitMass α r ≤ ∫ ω, anchorMixed (S ω) (T ω) r ∂μ

/-- The same input in extended-nonnegative notation, useful
when the source of (3) is already formulated nonnegatively. -/
def MixedBound3Nonnegative (α : ℝ) (S T : Ω → Mat n) (μ : Measure Ω) : Prop :=
  ∀ r : Fin n → ℝ, (∀ i, 0 < r i) →
    ENNReal.ofReal (splitMass α r) ≤ ∫⁻ ω, ENNReal.ofReal (anchorMixed (S ω) (T ω) r) ∂μ

theorem MixedBound3.toNonnegative [IsFiniteMeasure μ]
    {α : ℝ} (input : MixedBound3 α S T μ) (mS : Measurable S) (mT : Measurable T)
    (pS : ∀ᵐ ω ∂μ, (S ω).PosDef) (pT : ∀ᵐ ω ∂μ, (T ω).PosDef) :
    MixedBound3Nonnegative α S T μ := by
  intro r positive
  have nonnegative : 0 ≤ᵐ[μ] (fun ω => anchorMixed (S ω) (T ω) r) :=
    (pS.and pT).mono (fun ω h => (anchorMixed_mem_unit (S ω) (T ω) h.1 h.2 r positive).1)
  exact (ENNReal.ofReal_mono (input r positive)).trans_eq
    (ofReal_integral_eq_lintegral_ofReal (integrable_anchorMixed mS mT pS pT r positive) nonnegative)

/-- The one actual nonnegative Tonelli swap, before invoking (3). -/
theorem anchor_sample_tonelli [SFinite μ]
    (mS : Measurable S) (mT : Measurable T)
    (pS : ∀ᵐ ω ∂μ, (S ω).PosDef) (pT : ∀ᵐ ω ∂μ, (T ω).PosDef)
    {β : ℝ} (βpos : 0 < β) (βlt : β < 1) :
    (∫⁻ ω, ENNReal.ofReal ((S ω).det ^ β * (T ω).det ^ (-β)) ∂μ) =
      ENNReal.ofReal ((Real.sin (Real.pi * β) / Real.pi)^n) *
        ∫⁻ r, rayWeight β r * (∫⁻ ω, ENNReal.ofReal (anchorMixed (S ω) (T ω) r) ∂μ)
          ∂parameterMeasure n := by
  let c := ENNReal.ofReal ((Real.sin (Real.pi * β) / Real.pi)^n)
  let F : Ω → (Fin n → ℝ) → ℝ≥0∞ :=
    fun ω r => rayWeight β r * ENNReal.ofReal (anchorMixed (S ω) (T ω) r)
  have joint : Measurable (Function.uncurry F) :=
    ((measurable_rayWeight β).comp measurable_snd).mul
      (ENNReal.measurable_ofReal.comp (measurable_anchorMixed_joint mS mT))
  calc
    _ = ∫⁻ ω, c * (∫⁻ r, F ω r ∂parameterMeasure n) ∂μ :=
      lintegral_congr_ae ((pS.and pT).mono (fun ω h => anchor_sample_lintegral (S ω) (T ω) h.1 h.2 βpos βlt))
    _ = c * ∫⁻ ω, ∫⁻ r, F ω r ∂parameterMeasure n ∂μ :=
      lintegral_const_mul c joint.lintegral_prod_right'
    _ = c * ∫⁻ r, ∫⁻ ω, F ω r ∂μ ∂parameterMeasure n := by
      rw [lintegral_lintegral_swap joint.aemeasurable]
    _ = _ := by
      apply congrArg (c * ·)
      apply lintegral_congr
      intro r
      exact lintegral_const_mul _ (ENNReal.measurable_ofReal.comp (measurable_anchorMixed mS mT r))

/-- Equation (6) as a lower bound on the actual opposite sample;
independence is not needed until identifying the two marginal
moments, and no moment integrability has been assumed. -/
theorem opposite_sample_lower_bound [SFinite μ] (mS : Measurable S) (mT : Measurable T)
    (pS : ∀ᵐ ω ∂μ, (S ω).PosDef) (pT : ∀ᵐ ω ∂μ, (T ω).PosDef)
    {α β : ℝ} (βpos : 0 < β) (βlt : β < α) (αle : α ≤ 1)
    (input : MixedBound3Nonnegative α S T μ) :
    ENNReal.ofReal ((Real.sin (Real.pi * β) / (α * Real.sin (Real.pi * (β / α))))^n) ≤
      ∫⁻ ω, ENNReal.ofReal ((S ω).det ^ β * (T ω).det ^ (-β)) ∂μ := by
  have βltOne : β < 1 := βlt.trans_le αle
  let c := Real.sin (Real.pi * β) / Real.pi
  calc
    _ = ENNReal.ofReal (c^n) *
          (∫⁻ r, rayWeight β r * ENNReal.ofReal (splitMass α r) ∂parameterMeasure n) := by
      rw [parameter_lower_integral βpos βlt, ← ENNReal.ofReal_mul (pow_nonneg (sine_factor_pos βpos βltOne).le n),
        ← mul_pow, normalized_mellin_factor βpos βlt]
    _ ≤ ENNReal.ofReal (c^n) *
          (∫⁻ r, rayWeight β r * (∫⁻ ω, ENNReal.ofReal (anchorMixed (S ω) (T ω) r) ∂μ)
            ∂parameterMeasure n) := by
      apply mul_le_mul_right
      apply lintegral_mono_ae
      exact (parameter_ae_positive n).mono (fun r hr => mul_le_mul_right (input r hr) _)
    _ = _ := (anchor_sample_tonelli mS mT pS pT βpos βltOne).symm

/-- Independence and equal law identify exactly the two marginal
moments, using ENNReal multiplication rather than Bochner
integrability of either moment. -/
theorem opposite_sample_expectation_eq_product
    (mS : Measurable S) (mT : Measurable T) (pS : ∀ᵐ ω ∂μ, (S ω).PosDef)
    (independent : IndepFun S T μ) (sameLaw : IdentDistrib S T μ μ) (β : ℝ) :
    (∫⁻ ω, ENNReal.ofReal ((S ω).det ^ β * (T ω).det ^ (-β)) ∂μ) =
      (∫⁻ ω, ENNReal.ofReal ((S ω).det ^ β) ∂μ) *
        (∫⁻ ω, ENNReal.ofReal ((S ω).det ^ (-β)) ∂μ) := by
  have independentMoment := independent.comp (measurable_detPower (n:=n) β) (measurable_detPower (n:=n) (-β))
  have sameNegative := (sameLaw.comp (measurable_detPower (n:=n) (-β))).lintegral_eq
  calc
    _ = ∫⁻ ω, ENNReal.ofReal ((S ω).det ^ β) * ENNReal.ofReal ((T ω).det ^ (-β)) ∂μ :=
      lintegral_congr_ae (pS.mono (fun ω ho => ENNReal.ofReal_mul (Real.rpow_nonneg ho.det_pos.le _)))
    _ = (∫⁻ ω, ENNReal.ofReal ((S ω).det ^ β) ∂μ) *
          (∫⁻ ω, ENNReal.ofReal ((T ω).det ^ (-β)) ∂μ) :=
      lintegral_mul_eq_lintegral_mul_lintegral_of_indepFun''
        ((measurable_detPower β).comp mS).aemeasurable
        ((measurable_detPower (-β)).comp mT).aemeasurable independentMoment
    _ = _ := by
      congr 1
      exact sameNegative.symm

/-- Exact conditional Eq. (6) for independent equal-law
positive-definite S,T. The actual ordinary inequality (3) is the
explicit input and infinite determinant moments are allowed. -/
theorem opposite_moment_bound [IsProbabilityMeasure μ]
    (mS : Measurable S) (mT : Measurable T)
    (pS : ∀ᵐ ω ∂μ, (S ω).PosDef) (pT : ∀ᵐ ω ∂μ, (T ω).PosDef)
    (independent : IndepFun S T μ) (sameLaw : IdentDistrib S T μ μ)
    {α β : ℝ} (βpos : 0 < β) (βlt : β < α) (αle : α ≤ 1)
    (input : MixedBound3 α S T μ) :
    ENNReal.ofReal ((Real.sin (Real.pi * β) / (α * Real.sin (Real.pi * (β / α))))^n) ≤
      (∫⁻ ω, ENNReal.ofReal ((S ω).det ^ β) ∂μ) *
        (∫⁻ ω, ENNReal.ofReal ((S ω).det ^ (-β)) ∂μ) := by
  exact (opposite_sample_lower_bound mS mT pS pT βpos βlt αle
    (input.toNonnegative mS mT pS pT)).trans_eq
      (opposite_sample_expectation_eq_product mS mT pS independent sameLaw β)

end Random

end

end KiwiLean.R192.OppositeMomentTonelli
