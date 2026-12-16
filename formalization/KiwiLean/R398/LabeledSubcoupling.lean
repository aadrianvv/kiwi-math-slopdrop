import KiwiLean.R398.Subcoupling

/-! A common submeasure on a finite family of labels produces a
matched subcoupling of the full configurations. The hypotheses are
conditional couplings on each positive-mass label; the unlabelled
residual mass is not required to agree. -/

namespace KiwiLean.R398

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal
noncomputable section

private theorem scale_cond_le_restrict {X : Type*} [MeasurableSpace X] (μ : Measure X)
    [IsFiniteMeasure μ] {A : Set X} {w : ℝ≥0∞} (h : w ≤ μ A) :
    w • (μ[|A]) ≤ μ.restrict A := by
  by_cases hz : μ A = 0
  · have hw : w = 0 := le_antisymm (hz ▸ h) bot_le
    rw [hw,zero_smul]; exact bot_le
  · unfold ProbabilityTheory.cond
    rw [smul_smul]
    have h₁ : w*(μ A)⁻¹ ≤ 1 :=
      (show w * (μ A)⁻¹ ≤ μ A * (μ A)⁻¹ by gcongr).trans_eq (ENNReal.mul_inv_cancel hz (measure_ne_top μ A))
    refine Measure.le_iff.mpr (fun S _ => ?_)
    rw [Measure.smul_apply,smul_eq_mul]
    calc
      _ ≤ 1 * μ.restrict A S := by gcongr
      _ = _ := one_mul _

section

variable {X Y ι : Type*} [MeasurableSpace X] [MeasurableSpace Y] [Fintype ι]
variable (μ : Measure X) (ν : Measure Y) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]

/-- The subcoupling absorbs exactly the common label mass. Each of its
two marginals is dominated by the original probability measure. -/
theorem matchedLabel_subcoupling
    (A : ι → Set X) (B : ι → Set Y) (mA : ∀ i, MeasurableSet (A i))
    (mB : ∀ i, MeasurableSet (B i)) (dA : Pairwise (Function.onFun Disjoint A))
    (dB : Pairwise (Function.onFun Disjoint B)) (w : ι → ℝ≥0∞)
    (wA : ∀ i, w i ≤ μ (A i)) (wB : ∀ i, w i ≤ ν (B i))
    (bad : Set (X×Y)) (mBad : MeasurableSet bad)
    (match_exists : ∀ i, w i ≠ 0 → ∃ Q : Measure (X×Y), IsProbabilityMeasure Q ∧
       MeasurePreserving Prod.fst Q (μ[|A i]) ∧ MeasurePreserving Prod.snd Q (ν[|B i]) ∧ Q bad = 0) :
    ∃ J : Measure (X×Y), IsFiniteMeasure J ∧ J.map Prod.fst ≤ μ ∧ J.map Prod.snd ≤ ν ∧
      J bad = 0 ∧ J univ = (∑ i, w i) ∧
      J.map Prod.fst = Measure.sum (fun i => w i • (μ[|A i])) ∧
      J.map Prod.snd = Measure.sum (fun i => w i • (ν[|B i])) := by
  have supplier (i : ι) : ∃ Q : Measure (X×Y), IsProbabilityMeasure Q ∧
      (w i ≠ 0 → MeasurePreserving Prod.fst Q (μ[|A i]) ∧
        MeasurePreserving Prod.snd Q (ν[|B i]) ∧ Q bad = 0) := by
    by_cases hw : w i = 0
    · exact ⟨μ.prod ν,inferInstance,fun h => (h hw).elim⟩
    · obtain ⟨Q,hQ,h₁,h₂,h₃⟩ := match_exists i hw
      exact ⟨Q,hQ,fun _ => ⟨h₁,h₂,h₃⟩⟩
  choose Q hQ hMatch using supplier
  let : ∀ i, IsProbabilityMeasure (Q i) := hQ
  let J := Measure.sum (fun i => w i • Q i)
  have hmass : J univ = ∑ i, w i := by
    change (Measure.sum (fun i => w i • Q i)) univ = _
    rw [Measure.sum_apply _ MeasurableSet.univ,tsum_fintype]
    simp only [Measure.smul_apply,smul_eq_mul,measure_univ,mul_one]
  have hfin : IsFiniteMeasure J := by
    constructor
    rw [hmass,ENNReal.sum_lt_top]
    exact fun i _ => (wA i).trans_lt (measure_lt_top _ _)
  have heA : J.map Prod.fst = Measure.sum (fun i => w i • (μ[|A i])) := by
    unfold J
    rw [Measure.map_sum measurable_fst.aemeasurable]
    congr 1
    funext i
    by_cases hw : w i = 0
    · simp [hw]
    · rw [Measure.map_smul _ measurable_fst.aemeasurable, (hMatch i hw).1.map_eq]
  have heB : J.map Prod.snd = Measure.sum (fun i => w i • (ν[|B i])) := by
    unfold J
    rw [Measure.map_sum measurable_snd.aemeasurable]
    congr 1
    funext i
    by_cases hw : w i = 0
    · simp [hw]
    · rw [Measure.map_smul _ measurable_snd.aemeasurable,(hMatch i hw).2.1.map_eq]
  refine ⟨J,hfin,?_,?_,?_,hmass,heA,heB⟩
  · rw [heA]
    refine le_trans ?_ (Measure.restrict_le_self (s := ⋃ i, A i))
    rw [Measure.restrict_iUnion dA mA]
    refine Measure.le_iff.mpr (fun S mS => ?_)
    rw [Measure.sum_apply _ mS,Measure.sum_apply _ mS,tsum_fintype,tsum_fintype]
    exact Finset.sum_le_sum (fun i _ => scale_cond_le_restrict μ (wA i) S)
  · rw [heB]
    refine le_trans ?_ (Measure.restrict_le_self (s := ⋃ i, B i))
    rw [Measure.restrict_iUnion dB mB]
    refine Measure.le_iff.mpr (fun S mS => ?_)
    rw [Measure.sum_apply _ mS,Measure.sum_apply _ mS,tsum_fintype,tsum_fintype]
    exact Finset.sum_le_sum (fun i _ => scale_cond_le_restrict ν (wB i) S)
  · unfold J
    rw [Measure.sum_apply _ mBad]
    exact ENNReal.tsum_eq_zero.mpr (fun i => by
      by_cases h : w i = 0
      · simp [h]
      · rw [Measure.smul_apply,smul_eq_mul,(hMatch i h).2.2,mul_zero])

end
end
end KiwiLean.R398
