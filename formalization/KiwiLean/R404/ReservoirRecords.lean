import KiwiLean.R404.MeasuredShell
import Mathlib.Probability.ConditionalProbability
import Mathlib.Probability.Independence.Integration

/-! FISHER §4: conditional factorization across a finite partition of
exterior records. For each positive-probability record the concealed
masses must be independent under its actual conditional law. The
geometric/exploration step establishing those hypotheses, the uniform
single-reservoir gap, and the many-attachments estimate remain inputs. -/

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Function Finset
open scoped ENNReal Real ProbabilityTheory

namespace KiwiLean.R404

variable {Ω : Type*} [MeasurableSpace Ω]

theorem latticePhase_add (θ : ℝ) (a b : ℕ) :
    latticePhase θ (a + b) = latticePhase θ a * latticePhase θ b := by
  unfold latticePhase
  rw [← Complex.exp_add]
  push_cast
  congr 1
  ring

theorem latticePhase_sum {ι : Type*} [DecidableEq ι] (θ : ℝ) (s : Finset ι) (f : ι → ℕ) :
    latticePhase θ (∑ i ∈ s, f i) = ∏ i ∈ s, latticePhase θ (f i) := by
  induction s using Finset.induction_on with
  | empty => simp [latticePhase]
  | insert i s hi ih => rw [sum_insert hi, prod_insert hi, latticePhase_add, ih]

theorem integrable_latticePhase {μ : Measure Ω} [IsFiniteMeasure μ] {X : Ω → ℕ}
    (hX : Measurable X) (θ : ℝ) :
    Integrable (fun ω => latticePhase θ (X ω)) μ := by
  have hm := (measurable_of_countable (latticePhase θ)).comp hX
  exact (integrable_const (1 : ℝ)).mono' hm.aestronglyMeasurable
    (Eventually.of_forall fun _ => (norm_latticePhase ..).le)

theorem integral_restrict_eq_weighted_cond (μ : Measure Ω) [IsFiniteMeasure μ] (S : Set Ω)
    (F : Ω → ℂ) :
    (∫ ω in S, F ω ∂μ) = μ.real S • ∫ ω, F ω ∂μ[|S] := by
  by_cases h : μ S = 0
  · rw [Measure.restrict_eq_zero.mpr h, integral_zero_measure]
    simp [measureReal_def, h]
  rw [ProbabilityTheory.cond, integral_smul_measure, ← smul_assoc, smul_eq_mul, measureReal_def,
    ENNReal.toReal_inv, mul_inv_cancel₀ (ENNReal.toReal_ne_zero.mpr ⟨h, measure_ne_top _ _⟩),
    one_smul]

/-- Under the actual conditional measure on a positive-mass record, the
independence and sum hypotheses give the exact product, including the
known exterior phase. Zero-probability records can be retained. -/
theorem reservoir_record_factorization {μ : Measure Ω} [IsFiniteMeasure μ] {R : Set Ω}
    (hR : MeasurableSet R) {V : Ω → ℕ∞} (θ : ℝ) {m : ℕ} (b : ℕ)
    (X : Fin m → Ω → ℕ) (hX : ∀ i, Measurable (X i))
    (hV : ∀ ω ∈ R, (V ω).toNat = b + ∑ i, X i ω)
    (indep : μ R ≠ 0 → iIndepFun X μ[|R]) :
    (∫ ω in R, latticePhase θ (V ω).toNat ∂μ) =
      μ.real R • (latticePhase θ b * ∏ i, ∫ ω, latticePhase θ (X i ω) ∂μ[|R]) := by
  by_cases hm : μ R = 0
  · rw [Measure.restrict_eq_zero.mpr hm, integral_zero_measure]
    simp [measureReal_def, hm]
  have h := (indep hm).integral_fun_prod_comp
    (fun i => (hX i).aemeasurable)
    (f := fun _ => latticePhase θ) (fun _ => (measurable_of_countable _).aestronglyMeasurable)
  calc
    _ = ∫ ω in R, latticePhase θ b * ∏ i, latticePhase θ (X i ω) ∂μ := by
      apply setIntegral_congr_fun hR
      intro ω hw
      simp only [hV ω hw, latticePhase_add, latticePhase_sum]
    _ = _ := by
      rw [integral_restrict_eq_weighted_cond, integral_const_mul, h]

/-- A finite family of exterior records on the finite-volume shell.
No success, attachment number, or hidden-mass event is added to a
record after conditioning: the representation and independence are
stated on the entire record. -/
structure ReservoirPartition (μ : Measure Ω) (S : Set Ω) (V : Ω → ℕ∞) (ι : Type*) where
  record : ι → Set Ω
  measurable_record : ∀ i, MeasurableSet (record i)
  disjoint_record : Pairwise (Disjoint on record)
  covers : (⋃ i, record i) = finiteShell S V
  count : ι → ℕ
  exteriorMass : ι → ℕ
  hiddenMass : (i : ι) → Fin (count i) → Ω → ℕ
  measurable_hidden : ∀ i k, Measurable (hiddenMass i k)
  mass_add : ∀ i, ∀ ω ∈ record i, (V ω).toNat = exteriorMass i + ∑ k, hiddenMass i k ω
  independent_hidden :
    ∀ i, μ (record i) ≠ 0 → iIndepFun (hiddenMass i) μ[|record i]

namespace ReservoirPartition

variable {ι : Type*} [Fintype ι] {μ : Measure Ω} [IsFiniteMeasure μ] {S : Set Ω} {V : Ω → ℕ∞}
    (R : ReservoirPartition μ S V ι)

def badMass (B : ℝ) : ℝ := by
  classical
  exact ∑ i ∈ univ.filter (fun i => (R.count i : ℝ) < B), μ.real (R.record i)

theorem sum_record_mass : (∑ i, μ.real (R.record i)) = μ.real (finiteShell S V) := by
  rw [← measureReal_iUnion_fintype R.disjoint_record R.measurable_record, R.covers]

/-- Exact averaging over records. The inverse normalizing factor in the
conditional law is canceled by the measure of the record. -/
theorem shellCharacteristic_eq_records (hS : MeasurableSet S) (hV : Measurable V) (θ : ℝ) :
    shellCharacteristic (measuredShellMass μ S V) θ =
      ∑ i, μ.real (R.record i) • (latticePhase θ (R.exteriorMass i) *
        ∏ k, ∫ ω, latticePhase θ (R.hiddenMass i k ω) ∂μ[|R.record i]) := by
  have hi (i : ι) : IntegrableOn (fun ω => latticePhase θ (V ω).toNat) (R.record i) μ :=
    (integrable_latticePhase ((measurable_of_countable ENat.toNat).comp hV) θ).integrableOn
  rw [measuredShellCharacteristic_eq hS hV, ← R.covers,
    integral_iUnion_fintype R.measurable_record R.disjoint_record hi]
  apply sum_congr rfl
  intro i hi'
  exact reservoir_record_factorization (R.measurable_record i) θ (R.exteriorMass i)
    (R.hiddenMass i) (R.measurable_hidden i) (R.mass_add i) (R.independent_hidden i)

/-- FISHER §4's conditional product bound at one frequency. This uses
actual conditional independence and actual one-dimensional conditional
probabilities, not an assumed bound on the joint transform. -/
theorem shellCharacteristic_le_pow_count (hS : MeasurableSet S) (hV : Measurable V)
    (θ : ℝ) {q : ℝ}
    (gap : ∀ i, μ (R.record i) ≠ 0 → ∀ k, ‖∫ ω, latticePhase θ (R.hiddenMass i k ω)
      ∂μ[|R.record i]‖ ≤ q) :
    ‖shellCharacteristic (measuredShellMass μ S V) θ‖ ≤
      ∑ i, μ.real (R.record i) * q ^ R.count i := by
  rw [R.shellCharacteristic_eq_records hS hV θ]
  refine (norm_sum_le _ _).trans ?_
  apply sum_le_sum
  intro i hi
  simp only [norm_smul, norm_mul, norm_latticePhase, one_mul, Real.norm_of_nonneg measureReal_nonneg]
  by_cases hm : μ (R.record i) = 0
  · simp [measureReal_def, hm]
  apply mul_le_mul_of_nonneg_left _ measureReal_nonneg
  rw [norm_prod]
  calc
    _ ≤ ∏ _k : Fin (R.count i), q  := Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun k _ => gap i hm k
    _ = _ := by simp

/-- Bad records pay their entire mass, good records pay the product of
their characteristic gaps. This is the analytic last line of FISHER §4. -/
theorem shellCharacteristic_le_bad_add (hS : MeasurableSet S) (hV : Measurable V)
    (θ : ℝ) {κ : ℝ} (hκ : 0 ≤ κ)
    (gap : ∀ i, μ (R.record i) ≠ 0 → ∀ k, ‖∫ ω, latticePhase θ (R.hiddenMass i k ω)
      ∂μ[|R.record i]‖ ≤ Real.exp (-κ)) (B : ℝ) :
    ‖shellCharacteristic (measuredShellMass μ S V) θ‖ ≤
      R.badMass B + μ.real (finiteShell S V) * Real.exp (-(κ * B)) := by
  classical
  refine (R.shellCharacteristic_le_pow_count hS hV θ gap).trans ?_
  calc
    _ ≤ ∑ i, μ.real (R.record i) * ((if (R.count i : ℝ) < B then 1 else 0) +
        Real.exp (-(κ * B))) := by
      apply sum_le_sum
      intro i hi
      apply mul_le_mul_of_nonneg_left _ measureReal_nonneg
      rw [← Real.exp_nat_mul]
      split_ifs with h
      · exact (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonneg_of_nonpos (by positivity) (neg_nonpos.mpr hκ))).trans (le_add_of_nonneg_right (Real.exp_pos _).le)
      · rw [zero_add, Real.exp_le_exp]
        have h' : B ≤ R.count i := le_of_not_gt h
        nlinarith [mul_le_mul_of_nonneg_left h' hκ]
    _ = _ := by
      simp only [mul_add, sum_add_distrib, ← sum_mul, R.sum_record_mass, badMass, sum_filter]
      congr 1
      apply sum_congr rfl
      intro i hi
      split_ifs <;> simp

end ReservoirPartition

#print axioms reservoir_record_factorization
#print axioms ReservoirPartition.shellCharacteristic_eq_records
#print axioms ReservoirPartition.shellCharacteristic_le_bad_add

end KiwiLean.R404
