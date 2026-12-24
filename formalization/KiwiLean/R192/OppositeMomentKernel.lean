module

public import KiwiLean.R192.AnchorDeterminantRatio
public import KiwiLean.R192.OppositeDeterminantIntegral
public import KiwiLean.R192.MixedBernoulliStep
public import Mathlib.Analysis.Matrix.MeasurableSpace
public import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Measurable
public import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic

@[expose] public section

/-!
# R192 §3: measurable kernels and the exact pointwise sample

Use the actual anchor at parameter one; for positive-definite S,T
the same inverse square root sends S to B and T to 1-B. The
weighted product integral represents the actual opposite determinant
sample in extended nonnegative arithmetic. Separately the mixed
discriminant at any fixed positive parameter list lies in [0,1]
almost surely; this makes the ordinary expectation in (3) a
genuine finite integral when taking a probability law.
-/

namespace KiwiLean.R192.OppositeMomentKernel

open Matrix MeasureTheory Set
open R192.ResolventMonotonicity R192.PositiveAnchorChange R192.AnchorDeterminantRatio
open R192.MixedDiscriminantNormalized R192.MixedBernoulliStep R192.MixedDiscriminantIntegral
open R192.OppositeDeterminantIntegral
open scoped BigOperators ENNReal MatrixOrder Matrix.Norms.L2Operator

noncomputable section

variable {n : ℕ}

/-- The actual B at the common first anchor. -/
def anchorMixed (S T : Mat n) (r : Fin n → ℝ) : ℝ :=
  mixed (fun i => reweight (r i) (anchorMatrix S T 1))

/-- Product of the `r_i^(β-1)` weights in the nonnegative integral. -/
def rayWeight (β : ℝ) (r : Fin n → ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (∏ i, r i ^ (β - 1))

/-- The factor on the right side of (3) when all slots are used. -/
def splitMass (α : ℝ) (r : Fin n → ℝ) : ℝ :=
  ∏ i, (1 + (r i) ^ α)⁻¹

theorem parameter_ae_positive (n : ℕ) :
    ∀ᵐ r : Fin n → ℝ ∂parameterMeasure n, ∀ i, 0 < r i := by
  apply ae_all_iff.mpr
  intro i
  exact (Measure.tendsto_eval_ae_ae (μ := fun _ : Fin n => rayMeasure) (i := i)).eventually
    (ae_restrict_mem measurableSet_Ioi)

theorem measurable_rayWeight (β : ℝ) : Measurable (rayWeight (n:=n) β) :=
  ENNReal.measurable_ofReal.comp
    (Finset.measurable_fun_prod _ fun _ _ => (measurable_pi_apply _).pow_const _)

theorem measurable_detPower (β : ℝ) :
    Measurable (fun M : Mat n => ENNReal.ofReal (M.det ^ β)) :=
  ENNReal.measurable_ofReal.comp (continuous_id.matrix_det.measurable.pow_const _)

private theorem measurable_nonsingInverse : Measurable (fun X : Mat n => X⁻¹) := by
  simp_rw [Matrix.inv_def, Ring.inverse_eq_inv]
  exact continuous_id.matrix_det.measurable.inv.smul continuous_id.matrix_adjugate.measurable

theorem measurable_anchorMatrix_one :
    Measurable (fun st : Mat n × Mat n => anchorMatrix st.1 st.2 1) := by
  have hs : Measurable (fun st : Mat n × Mat n => CFC.sqrt (st.1 + st.2)) :=
    CFC.measurable_sqrt.comp (measurable_fst.add measurable_snd)
  let invSum := fun st : Mat n × Mat n => (CFC.sqrt (st.1 + st.2))⁻¹
  have hi : Measurable invSum := measurable_nonsingInverse.comp hs
  simp only [anchorMatrix, one_smul]
  change Measurable (invSum * Prod.fst * invSum)
  exact (hi.mul measurable_fst).mul hi

theorem measurable_reweight :
    Measurable (fun p : ℝ × Mat n => reweight p.1 p.2) := by
  have d : Measurable (fun p : ℝ × Mat n => denominator p.1 p.2) := by
    unfold denominator
    exact (measurable_fst.smul measurable_const).add
      ((measurable_const.sub measurable_fst).smul measurable_snd)
  unfold reweight
  refine Measurable.ite (measurableSet_eq_fun measurable_fst measurable_const) measurable_snd ?_
  exact (measurable_const.sub measurable_fst).inv.smul
    (measurable_const.sub (measurable_fst.smul (measurable_nonsingInverse.comp d)))

section Random

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
variable {S T : Ω → Mat n}

theorem measurable_anchorMixed_joint (hS : Measurable S) (hT : Measurable T) :
    Measurable (fun p : Ω × (Fin n → ℝ) => anchorMixed (S p.1) (T p.1) p.2) := by
  have anchor : Measurable (fun ω => anchorMatrix (S ω) (T ω) 1) := by
    change Measurable ((fun st : Mat n × Mat n => anchorMatrix st.1 st.2 1) ∘ (fun ω : Ω => (S ω, T ω)))
    have pair : Measurable (fun ω : Ω => (S ω, T ω)) := hS.prodMk hT
    exact (measurable_anchorMatrix_one (n:=n)).comp pair
  let slots : Ω × (Fin n → ℝ) → Fin n → Mat n :=
    fun p i => reweight (p.2 i) (anchorMatrix (S p.1) (T p.1) 1)
  have measSlots : Measurable slots := by
    apply Measurable.of_eval
    intro i
    have parameter : Measurable (fun p : Ω × (Fin n → ℝ) => p.2 i) :=
      (measurable_pi_apply i).comp measurable_snd
    have matrix : Measurable (fun p : Ω × (Fin n → ℝ) => anchorMatrix (S p.1) (T p.1) 1) :=
      anchor.comp measurable_fst
    exact measurable_reweight.comp (parameter.prodMk matrix)
  have measMixed : Measurable (mixed : (Fin n → Mat n) → ℝ) := (mixedContinuous n).cont.measurable
  change Measurable (mixed ∘ slots)
  exact measMixed.comp measSlots

theorem measurable_anchorMixed (hS : Measurable S) (hT : Measurable T) (r : Fin n → ℝ) :
    Measurable (fun ω => anchorMixed (S ω) (T ω) r) := by
  let pair := fun ω : Ω => (ω,r)
  have hp : Measurable pair := measurable_id.prodMk measurable_const
  change Measurable ((fun p : Ω × (Fin n → ℝ) => anchorMixed (S p.1) (T p.1) p.2) ∘ pair)
  exact (measurable_anchorMixed_joint hS hT).comp hp

end Random

/-- At a genuine positive sample, both B and its complement are
positive definite, not merely semidefinite. -/
theorem anchor_posDef_pair (S T : Mat n) (hS : S.PosDef) (hT : T.PosDef) :
    (anchorMatrix S T 1).PosDef ∧ (1 - anchorMatrix S T 1).PosDef := by
  let W := (CFC.sqrt (S+T))⁻¹
  have hW : W.PosDef := (sqrt_posDef (hS.add_posSemidef hT.posSemidef)).inv
  have starW : star W = W := hW.isHermitian
  have first : anchorMatrix S T 1 = W * S * star W := by
    rw [starW]
    simp [anchorMatrix, W]
  have second : 1 - anchorMatrix S T 1 = W * T * star W := by
    rw [starW]
    exact anchor_complement S T hS hT
  constructor
  · rw [first]
    exact hW.isUnit.posDef_star_right_conjugate_iff.mpr hS
  · rw [second]
    exact hW.isUnit.posDef_star_right_conjugate_iff.mpr hT

theorem anchorMixed_mem_unit (S T : Mat n) (hS : S.PosDef) (hT : T.PosDef)
    (r : Fin n → ℝ) (positive : ∀ i, 0 < r i) :
    anchorMixed S T r ∈ Icc (0 : ℝ) 1 := by
  obtain ⟨B0,B1⟩ := anchor_mem_interval S T hS hT zero_lt_one
  have slots (i : Fin n) := reweight_mem_interval (positive i) B0 B1
  refine ⟨mixed_nonneg _ (fun i => (slots i).1.posSemidef), ?_⟩
  rw [← Matrix.det_one (R := ℝ) (n := Fin n), ← mixed_const (1 : Mat n)]
  exact mixed_monotone_slots _ _ (fun i => (slots i).1.posSemidef)
    (fun _ => Matrix.PosDef.one.posSemidef) (fun i => Matrix.le_iff.mp (slots i).2)

/-- Formula (3) at fixed positive parameters really is a finite
ordinary expectation; no Bochner integrability assumption is
needed on the opposite determinant moments. -/
theorem integrable_anchorMixed {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    {S T : Ω → Mat n} (hS : Measurable S) (hT : Measurable T)
    (Spos : ∀ᵐ ω ∂μ, (S ω).PosDef) (Tpos : ∀ᵐ ω ∂μ, (T ω).PosDef)
    (r : Fin n → ℝ) (positive : ∀ i, 0 < r i) :
    Integrable (fun ω => anchorMixed (S ω) (T ω) r) μ :=
  Integrable.of_mem_Icc 0 1 (measurable_anchorMixed hS hT r).aemeasurable
    ((Spos.and Tpos).mono fun ω hω => anchorMixed_mem_unit (S ω) (T ω) hω.1 hω.2 r positive)

/-- The exact opposite determinant sample in the nonnegative
integral form needed for the later Tonelli swap. -/
theorem anchor_sample_lintegral (S T : Mat n) (hS : S.PosDef) (hT : T.PosDef)
    {β : ℝ} (βpos : 0 < β) (βlt : β < 1) :
    ENNReal.ofReal (S.det ^ β * T.det ^ (-β)) =
      ENNReal.ofReal ((Real.sin (Real.pi * β) / Real.pi)^n) *
        (∫⁻ r, rayWeight β r * ENNReal.ofReal (anchorMixed S T r) ∂parameterMeasure n) := by
  let B := anchorMatrix S T 1
  obtain ⟨Bpos,Cpos⟩ := anchor_posDef_pair S T hS hT
  have sample : S.det ^ β * T.det ^ (-β) =
      (Real.sin (Real.pi * β) / Real.pi)^n *
        (∫ r, weightedMixedResolvent B β r ∂parameterMeasure n) := by
    rw [Real.rpow_neg hT.det_pos.le, ← div_eq_mul_inv, ← Real.div_rpow hS.det_pos.le hT.det_pos.le,
      ← determinant_anchor_ratio S T hS hT]
    exact det_ratio_power_eq_mixed_integral Bpos Cpos βpos βlt
  rw [sample, ENNReal.ofReal_mul (sine_factor_pow_pos n βpos βlt).le,
    ← lintegral_weightedMixedResolvent Bpos Cpos βpos βlt]
  apply congrArg (ENNReal.ofReal ((Real.sin (Real.pi * β) / Real.pi)^n) * ·)
  apply lintegral_congr_ae
  filter_upwards [parameter_ae_positive n] with r hr
  have weights : 0 ≤ ∏ i, r i ^ (β - 1) := Finset.prod_nonneg (fun i _ => Real.rpow_nonneg (hr i).le _)
  rw [weightedMixedResolvent, ENNReal.ofReal_mul weights]
  rfl

end

end KiwiLean.R192.OppositeMomentKernel
