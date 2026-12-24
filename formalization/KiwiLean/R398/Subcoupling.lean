import Mathlib.MeasureTheory.Measure.Sub
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Probability.ConditionalProbability

/-! A matched subprobability can be completed to a coupling by sampling
its two residual marginals independently. This is the exact
common-submeasure operation used for pairs of trial circuit labels. -/

namespace KiwiLean.R398

open MeasureTheory Set
open scoped ENNReal
noncomputable section

section

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
variable (μ : Measure X) (ν : Measure Y) (J : Measure (X × Y))

def unmatchedMass : ℝ≥0∞ := 1-J univ
def leftRemainder : Measure X := μ - J.map Prod.fst
def rightRemainder : Measure Y := ν - J.map Prod.snd
def unmatched : Measure (X × Y) :=
  (unmatchedMass J)⁻¹ • (leftRemainder μ J).prod (rightRemainder ν J)

def completedCoupling : Measure (X × Y) := J + unmatched μ ν J

private instance [IsFiniteMeasure μ] : IsFiniteMeasure (leftRemainder μ J) :=
  isFiniteMeasure_of_le μ Measure.sub_le

private instance [IsFiniteMeasure ν] : IsFiniteMeasure (rightRemainder ν J) :=
  isFiniteMeasure_of_le ν Measure.sub_le

variable [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] [IsFiniteMeasure J]

private theorem leftMass (h : J.map Prod.fst ≤ μ) :
    leftRemainder μ J univ = unmatchedMass J := by
  rw [leftRemainder,unmatchedMass,Measure.sub_apply MeasurableSet.univ h,
    Measure.map_apply measurable_fst MeasurableSet.univ,preimage_univ,measure_univ]

private theorem rightMass (h : J.map Prod.snd ≤ ν) :
    rightRemainder ν J univ = unmatchedMass J := by
  rw [rightRemainder,unmatchedMass,Measure.sub_apply MeasurableSet.univ h,
    Measure.map_apply measurable_snd MeasurableSet.univ,preimage_univ,measure_univ]

omit [IsFiniteMeasure J] in
private theorem unmatchedMass_ne_top : unmatchedMass J ≠ ∞ :=
  ne_of_lt (tsub_le_self.trans_lt ENNReal.one_lt_top)

theorem unmatched_univ (hl : J.map Prod.fst ≤ μ) (hr : J.map Prod.snd ≤ ν) :
    unmatched μ ν J univ = unmatchedMass J := by
  rw [unmatched,Measure.smul_apply,smul_eq_mul,← univ_prod_univ,Measure.prod_prod,
    leftMass μ J hl,rightMass ν J hr,← mul_assoc]
  by_cases h : unmatchedMass J = 0
  · simp only [h,mul_zero]
  · rw [ENNReal.inv_mul_cancel h (unmatchedMass_ne_top J),one_mul]

private theorem smul_remainder_eq {Z : Type*} [MeasurableSpace Z] {D : Measure Z} {m : ℝ≥0∞}
    (hD : D univ = m) (hm : m ≠ ∞) : (m⁻¹*m) • D = D := by
  by_cases h : m = 0
  · have hzero : D = 0 := by
      apply Measure.measure_univ_eq_zero.mp
      exact hD.trans h
    simp [hzero]
  · rw [ENNReal.inv_mul_cancel h hm,one_smul]

theorem completedCoupling_fst (hl : J.map Prod.fst ≤ μ) (hr : J.map Prod.snd ≤ ν) :
    MeasurePreserving Prod.fst (completedCoupling μ ν J) μ := by
  refine ⟨measurable_fst,?_⟩
  rw [completedCoupling,Measure.map_add _ _ measurable_fst,unmatched,
    Measure.map_smul _ measurable_fst.aemeasurable,Measure.map_fst_prod,rightMass ν J hr,smul_smul,
    smul_remainder_eq (leftMass μ J hl) (unmatchedMass_ne_top J),leftRemainder,
    add_comm,Measure.sub_add_cancel_of_le hl]

theorem completedCoupling_snd (hl : J.map Prod.fst ≤ μ) (hr : J.map Prod.snd ≤ ν) :
    MeasurePreserving Prod.snd (completedCoupling μ ν J) ν := by
  refine ⟨measurable_snd,?_⟩
  rw [completedCoupling,Measure.map_add _ _ measurable_snd,unmatched,
    Measure.map_smul _ measurable_snd.aemeasurable,Measure.map_snd_prod,leftMass μ J hl,smul_smul,
    smul_remainder_eq (rightMass ν J hr) (unmatchedMass_ne_top J),rightRemainder,
    add_comm,Measure.sub_add_cancel_of_le hr]

theorem completedCoupling_isProbability (hl : J.map Prod.fst ≤ μ) (hr : J.map Prod.snd ≤ ν) :
    IsProbabilityMeasure (completedCoupling μ ν J) := by
  constructor
  have hh := congrArg (fun m : Measure X => m univ) (completedCoupling_fst μ ν J hl hr).map_eq
  simpa only [Measure.map_apply measurable_fst MeasurableSet.univ,preimage_univ,measure_univ] using hh

theorem completedCoupling_bad_le (hl : J.map Prod.fst ≤ μ) (hr : J.map Prod.snd ≤ ν)
    {bad : Set (X × Y)} (hbad : J bad = 0) :
    completedCoupling μ ν J bad ≤ unmatchedMass J := by
  rw [completedCoupling,Measure.add_apply,hbad,zero_add,← unmatched_univ μ ν J hl hr]
  exact measure_mono (subset_univ _)

theorem completedCoupling_real_bad_le (hl : J.map Prod.fst ≤ μ) (hr : J.map Prod.snd ≤ ν)
    {bad : Set (X × Y)} (hbad : J bad = 0) :
    (completedCoupling μ ν J).real bad ≤ 1-J.real univ := by
  have hmass : J univ ≤ 1 := by
    have hh := hl univ
    rwa [Measure.map_apply measurable_fst MeasurableSet.univ,preimage_univ,measure_univ (μ := μ)] at hh
  have hb := ENNReal.toReal_mono (unmatchedMass_ne_top J) (completedCoupling_bad_le μ ν J hl hr hbad)
  simpa only [measureReal_def,unmatchedMass,ENNReal.toReal_sub_of_le hmass ENNReal.one_ne_top,
    ENNReal.toReal_one] using hb

end
end
end KiwiLean.R398
