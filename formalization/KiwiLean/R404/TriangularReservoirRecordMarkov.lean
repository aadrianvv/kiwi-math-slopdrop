import KiwiLean.R404.ReservoirRecords

/-! R404 §8, (18): summing exact conditional fourth moments over the
actual exterior records and selecting records of at least half the
skeleton probability. No hidden-interior success event is imposed. -/

noncomputable section

open Set Function MeasureTheory ProbabilityTheory Finset Filter
open scoped ENNReal Classical ProbabilityTheory BigOperators

namespace KiwiLean.R404

variable {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]

private theorem integral_restrict_eq_real_mul_cond (μ : Measure Ω) [IsFiniteMeasure μ]
    (A : Set Ω) (f : Ω → ℝ) :
    (∫ ω in A, f ω ∂μ) = μ.real A * ∫ ω, f ω ∂μ[|A] := by
  by_cases h : μ A = 0
  · rw [Measure.restrict_eq_zero.mpr h,integral_zero_measure,measureReal_def,h,ENNReal.toReal_zero,zero_mul]
  · rw [ProbabilityTheory.cond,integral_smul_measure,smul_eq_mul,measureReal_def,ENNReal.toReal_inv,
      ← mul_assoc,mul_inv_cancel₀ (ENNReal.toReal_ne_zero.mpr ⟨h,measure_ne_top μ _⟩),one_mul]

private theorem integrable_cond_of_on {μ : Measure Ω} [IsFiniteMeasure μ] {A : Set Ω} {f : Ω → ℝ}
    (hI : IntegrableOn f A μ) : Integrable f μ[|A] := by
  by_cases h : μ A = 0
  · rw [(ProbabilityTheory.cond_eq_zero).mpr (Or.inr h)]
    exact integrable_zero_measure
  · exact hI.smul_measure (ENNReal.inv_ne_top.mpr h)

namespace ReservoirPartition

variable {μ : Measure Ω} [IsFiniteMeasure μ] {S : Set Ω} {V : Ω → ℕ∞}
    (R : ReservoirPartition μ S V ι)

/-- The left side of (18): literal exterior mass and sum of the
ordinary conditional hidden fourth moments. -/
def recordMomentScore (L : ℝ) (i : ι) : ℝ :=
  (R.exteriorMass i:ℝ)/L + ∑ j, ∫ ω, ((R.hiddenMass i j ω:ℝ)/L)^4 ∂μ[|R.record i]

omit [Fintype ι] [IsFiniteMeasure μ] in
theorem recordMomentScore_nonneg {L : ℝ} (hL : 0 ≤ L) (i : ι) :
    0 ≤ R.recordMomentScore L i :=
  add_nonneg (div_nonneg (Nat.cast_nonneg _) hL)
    (Finset.sum_nonneg fun _ _ => integral_nonneg fun _ => by positivity)

/-- Eq. (17)'s expectation equals the exterior-weighted (18) budget,
including zero-probability records as zero summands. -/
theorem weighted_recordMomentScore_eq {E : Set Ω}
    (hCover : (⋃ i, R.record i) = E) {k : ℕ} (e : ∀ i, Fin k ≃ Fin (R.count i))
    (W : Ω → ℕ) (X : Fin k → Ω → ℕ) {L : ℝ}
    (hWI : IntegrableOn (fun ω => (W ω:ℝ)) E μ)
    (hXI : ∀ j, IntegrableOn (fun ω => (X j ω:ℝ)^4) E μ)
    (hW : ∀ (i : ι) ω, ω ∈ R.record i → W ω = R.exteriorMass i)
    (hX : ∀ (i : ι) (j : Fin k) ω, ω ∈ R.record i → X j ω = R.hiddenMass i (e i j) ω) :
    (∑ i, μ.real (R.record i)*R.recordMomentScore L i) =
      μ.real E * ((∫ ω, (W ω:ℝ)/L ∂μ[|E]) +
        ∑ j, ∫ ω, ((X j ω:ℝ)/L)^4 ∂μ[|E]) := by
  let w (ω : Ω) : ℝ := (W ω:ℝ)/L
  let x (j : Fin k) (ω : Ω) : ℝ := ((X j ω:ℝ)/L)^4
  let f (ω : Ω) : ℝ := w ω + ∑ j, x j ω
  have hwI : IntegrableOn w E μ := hWI.div_const L
  have hxI (j : Fin k) : IntegrableOn (x j) E μ := by
    simpa only [x,div_pow,IntegrableOn] using (hXI j).div_const (L^4)
  have he (i : ι) : R.record i ⊆ E := hCover ▸ Set.subset_iUnion (fun i => R.record i) i
  have hInt (i : ι) : IntegrableOn f (R.record i) μ := by
    apply IntegrableOn.mono_set _ (he i)
    exact hwI.add (integrable_finsetSum _ fun j _ => hxI j)
  have hSum (A : Set Ω) (hA : A ⊆ E) :
      (∫ ω, f ω ∂μ[|A]) = (∫ ω, w ω ∂μ[|A]) + ∑ j, ∫ ω, x j ω ∂μ[|A] := by
    have WH := integrable_cond_of_on (hwI.mono_set hA)
    have XH (j : Fin k) := integrable_cond_of_on ((hxI j).mono_set hA)
    exact (integral_add WH (integrable_finsetSum _ fun i _ => XH i)).trans
      (congrArg ((∫ ω, w ω ∂μ[|A]) + ·) (integral_finsetSum _ fun i _ => XH i))
  have hs (i : ι) : μ.real (R.record i)*R.recordMomentScore L i = ∫ ω in R.record i, f ω ∂μ := by
    rw [integral_restrict_eq_real_mul_cond]
    by_cases h : μ (R.record i) = 0
    · simp [measureReal_def,h]
    let _ : IsProbabilityMeasure μ[|R.record i] := ProbabilityTheory.cond_isProbabilityMeasure h
    rw [hSum _ (he i)]
    congr 1
    unfold recordMomentScore
    have hw : (∫ ω, w ω ∂μ[|R.record i]) = (R.exteriorMass i:ℝ)/L := by
      calc
        _ = ∫ _ω, (R.exteriorMass i:ℝ)/L ∂μ[|R.record i] :=
          integral_congr_ae (ProbabilityTheory.ae_cond_of_forall_mem (R.measurable_record i) fun ω hω => by
            simp only [w,hW i ω hω])
        _ = _ := by simp
    rw [hw]
    congr 1
    symm
    exact Fintype.sum_equiv (e i) _ _ fun j =>
      integral_congr_ae (ProbabilityTheory.ae_cond_of_forall_mem (R.measurable_record i) fun ω hω => by
        simp only [x,hX i j ω hω])
  calc
    _ = ∑ i, ∫ ω in R.record i, f ω ∂μ := Finset.sum_congr rfl fun i _ => hs i
    _ = ∫ ω in E, f ω ∂μ := by
      rw [← hCover,integral_iUnion_fintype R.measurable_record R.disjoint_record hInt]
    _ = _ := by rw [integral_restrict_eq_real_mul_cond,hSum E Subset.rfl]

/-- At least half the skeleton mass is in positive-mass exterior
records with the full moment score at most twice the conditional budget. -/
theorem goodMomentRecords_of_conditional_budget {E : Set Ω}
    (hCover : (⋃ i, R.record i) = E) {k : ℕ} (e : ∀ i, Fin k ≃ Fin (R.count i))
    (W : Ω → ℕ) (X : Fin k → Ω → ℕ) {L B : ℝ} (hL : 0 < L) (hB : 0 < B)
    (hWI : IntegrableOn (fun ω => (W ω:ℝ)) E μ)
    (hXI : ∀ j, IntegrableOn (fun ω => (X j ω:ℝ)^4) E μ)
    (hW : ∀ (i : ι) ω, ω ∈ R.record i → W ω = R.exteriorMass i)
    (hX : ∀ (i : ι) (j : Fin k) ω, ω ∈ R.record i → X j ω = R.hiddenMass i (e i j) ω)
    (hBudget : (∫ ω, (W ω:ℝ)/L ∂μ[|E]) + (∑ j, ∫ ω, ((X j ω:ℝ)/L)^4 ∂μ[|E]) ≤ B) :
    ∃ I : Finset ι, μ.real E/2 ≤ ∑ i ∈ I, μ.real (R.record i) ∧
      ∀ i ∈ I, μ (R.record i) ≠ 0 ∧ R.recordMomentScore L i ≤ 2*B := by
  let M (i : ι) := μ.real (R.record i)
  let score := R.recordMomentScore L
  let good (i : ι) := μ (R.record i) ≠ 0 ∧ score i ≤ 2*B
  let I := Finset.univ.filter good
  refine ⟨I,?_,fun i hi => (Finset.mem_filter.mp hi).2⟩
  have hAvg : (∑ i, M i*score i) ≤ μ.real E*B := by
    rw [show (∑ i, M i*score i) =
      μ.real E*((∫ ω, (W ω:ℝ)/L ∂μ[|E]) + ∑ j, ∫ ω, ((X j ω:ℝ)/L)^4 ∂μ[|E])
      from R.weighted_recordMomentScore_eq hCover e W X hWI hXI hW hX]
    exact mul_le_mul_of_nonneg_left hBudget measureReal_nonneg
  have hS : (∑ i, M i) = μ.real E := by
    change (∑ i, μ.real (R.record i)) = μ.real E
    rw [← measureReal_iUnion_fintype R.disjoint_record R.measurable_record,hCover]
  have hOne (i : ι) : (2*B)*M i ≤ (2*B)*(if good i then M i else 0)+M i*score i := by
    by_cases h : good i
    · rw [ite_eq_left h]
      exact le_add_of_nonneg_right (mul_nonneg measureReal_nonneg (R.recordMomentScore_nonneg hL.le i))
    rw [ite_eq_right h,mul_zero,zero_add,mul_comm (2*B)]
    by_cases h0 : μ (R.record i) = 0
    · simp [M,measureReal_def,h0]
    exact mul_le_mul_of_nonneg_left (le_of_not_ge (fun H => h ⟨h0,H⟩)) measureReal_nonneg
  have H := Finset.sum_le_sum (s := (Finset.univ : Finset ι)) (fun i _ => hOne i)
  rw [Finset.sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum,hS,← Finset.sum_filter] at H
  have H' := H.trans (add_le_add (le_refl ((2*B)*∑ i ∈ I, M i)) hAvg)
  have P : 0 < 2*B := by positivity
  apply (mul_le_mul_iff_left₀ P).mp
  calc
    (μ.real E/2)*(2*B) = B*μ.real E := by ring
    _ ≤ _ := by
      rw [mul_comm (μ.real E) B] at H'
      linarith only [H']

end ReservoirPartition

#print axioms ReservoirPartition.weighted_recordMomentScore_eq
#print axioms ReservoirPartition.goodMomentRecords_of_conditional_budget

end KiwiLean.R404

