import KiwiLean.R404.ReservoirCoupling

/-! Countable exterior-record version of FISHER §4. It does not require
the whole revealed exterior to have countably many configurations:
records may be grouped by the hidden mask, the attached set and an
integer exterior mass. Validity and measurability of that grouping are
still part of the reservoir hypotheses. -/

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Function Finset
open scoped ENNReal Real ProbabilityTheory

namespace KiwiLean.R404

variable {Ω ι : Type*} [MeasurableSpace Ω] [Countable ι]
    {μ : Measure Ω} [IsFiniteMeasure μ] {S : Set Ω} {V : Ω → ℕ∞}
    (R : ReservoirPartition μ S V ι)

namespace ReservoirPartition

def recordWeight (i : ι) : ℝ := μ.real (R.record i)

def recordPhase (θ : ℝ) (i : ι) : ℂ :=
  R.recordWeight i • (latticePhase θ (R.exteriorMass i) *
    ∏ k, ∫ ω, latticePhase θ (R.hiddenMass i k ω) ∂μ[|R.record i])

theorem hasSum_recordWeight :
    HasSum R.recordWeight (μ.real (finiteShell S V)) := by
  change HasSum (fun i => μ.real (R.record i)) _
  simpa only [setIntegral_const, smul_eq_mul, mul_one, R.covers] using!
    (hasSum_integral_iUnion (μ := μ) (f := fun _ => (1 : ℝ))
      R.measurable_record R.disjoint_record (integrable_const 1))

theorem hasSum_recordPhase (hS : MeasurableSet S) (hV : Measurable V) (θ : ℝ) :
    HasSum (R.recordPhase θ) (shellCharacteristic (measuredShellMass μ S V) θ) := by
  have hi : IntegrableOn (fun ω => latticePhase θ (V ω).toNat) (⋃ i, R.record i) μ :=
    (integrable_latticePhase ((measurable_of_countable ENat.toNat).comp hV) θ).integrableOn
  have hs := hasSum_integral_iUnion R.measurable_record R.disjoint_record hi
  rw [R.covers, ← measuredShellCharacteristic_eq hS hV θ] at hs
  convert hs using 2 with i
  exact (reservoir_record_factorization (R.measurable_record i) θ (R.exteriorMass i)
    (R.hiddenMass i) (R.measurable_hidden i) (R.mass_add i) (R.independent_hidden i)).symm

omit [Countable ι] [IsFiniteMeasure μ] in
theorem norm_recordPhase_le (θ : ℝ) {κ : ℝ}
    (gap : ∀ i, μ (R.record i) ≠ 0 → ∀ k, ‖∫ ω, latticePhase θ (R.hiddenMass i k ω)
      ∂μ[|R.record i]‖ ≤ Real.exp (-κ)) (i : ι) :
    ‖R.recordPhase θ i‖ ≤ R.recordWeight i * Real.exp (-(κ * (R.count i : ℝ))) := by
  unfold recordPhase
  simp only [norm_smul, norm_mul, norm_latticePhase, one_mul, Real.norm_of_nonneg
    (show 0 ≤ R.recordWeight i from measureReal_nonneg)]
  by_cases hm : μ (R.record i) = 0
  · simp [recordWeight, measureReal_def, hm]
  apply mul_le_mul_of_nonneg_left _ (show 0 ≤ R.recordWeight i from measureReal_nonneg)
  rw [norm_prod]
  calc
    _ ≤ ∏ _k : Fin (R.count i), Real.exp (-κ) :=
      Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun k _ => gap i hm k
    _ = _ := by simp [← Real.exp_nat_mul, mul_comm, neg_mul]

/-- At one frequency, countably many records cost only their total bad
mass plus the product damping on all good records. -/
theorem countable_shellCharacteristic_le_bad_add (hS : MeasurableSet S) (hV : Measurable V)
    (θ : ℝ) {κ : ℝ} (hκ : 0 ≤ κ)
    (gap : ∀ i, μ (R.record i) ≠ 0 → ∀ k, ‖∫ ω, latticePhase θ (R.hiddenMass i k ω)
      ∂μ[|R.record i]‖ ≤ Real.exp (-κ)) (B : ℝ) :
    ‖shellCharacteristic (measuredShellMass μ S V) θ‖ ≤
      μ.real (R.badEvent B) + μ.real (finiteShell S V) * Real.exp (-(κ * B)) := by
  classical
  let p : Set ι := {i | (R.count i : ℝ) < B}
  let w := R.recordWeight
  let b := p.indicator w
  have hwb : ∀ i, 0 ≤ w i := fun _ => measureReal_nonneg
  have hw : HasSum w (μ.real (finiteShell S V)) := R.hasSum_recordWeight
  have hmass' : (∑' i : p, w i.1) = μ.real (R.badEvent B) := by
    have hm : ∀ i : p, MeasurableSet (R.record i.1) := fun i => R.measurable_record i.1
    have hd : Pairwise (Disjoint on (fun i : p => R.record i.1)) :=
      fun i j h => R.disjoint_record (fun he => h (Subtype.ext he))
    have hh := hasSum_integral_iUnion (μ := μ) (f := fun _ => (1 : ℝ)) hm hd (integrable_const 1)
    change (∑' i : p, μ.real (R.record i.1)) = μ.real (⋃ i : p, R.record i.1)
    simpa only [setIntegral_const, smul_eq_mul, mul_one] using! hh.tsum_eq
  have hmass : ∑' i, b i = μ.real (R.badEvent B) := by
    unfold b
    rw [← _root_.tsum_subtype]
    exact hmass'
  have hb : Summable b := hw.summable.of_nonneg_of_le
    (fun i => indicator_nonneg (fun _ _ => hwb _) _) (fun i => indicator_le_self' (fun _ _ => hwb _) _)
  have he (i : ι) : ‖R.recordPhase θ i‖ ≤ b i + w i * Real.exp (-(κ * B)) := by
    refine (R.norm_recordPhase_le θ gap i).trans ?_
    by_cases h : i ∈ p
    · rw [show b i = w i from indicator_of_mem h _]
      exact (mul_le_of_le_one_right (hwb i)
        (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity)))).trans
        (le_add_of_nonneg_right (by positivity [hwb i]))
    · rw [show b i = 0 from indicator_of_notMem h _, zero_add]
      have h' : B ≤ R.count i := le_of_not_gt h
      exact mul_le_mul_of_nonneg_left
        (Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_left h' hκ))) (hwb i)
  have hsum : Summable (fun i => b i + w i * Real.exp (-(κ * B))) :=
    hb.add (hw.summable.mul_right _)
  have hn := hsum.of_nonneg_of_le (fun i => norm_nonneg (R.recordPhase θ i)) he
  rw [← (R.hasSum_recordPhase hS hV θ).tsum_eq]
  refine (norm_tsum_le_tsum_norm hn).trans ((hn.tsum_le_tsum he hsum).trans_eq ?_)
  rw [Summable.tsum_add hb (hw.summable.mul_right _), tsum_mul_right, hmass, hw.tsum_eq]

end ReservoirPartition

#print axioms ReservoirPartition.hasSum_recordPhase
#print axioms ReservoirPartition.countable_shellCharacteristic_le_bad_add

end KiwiLean.R404
