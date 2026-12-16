import KiwiLean.R398.CellDisintegration

/-! Run the two coarse exterior-label searches independently.
Conditional on a successful pair of coarse labels, take any given
matched subcoupling. Positive mass and the exact fine-cell
disintegration are preserved by summing over the searched labels. -/

namespace KiwiLean.R398

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal Classical
noncomputable section

variable {X Y ι κ ι' κ' : Type*} [MeasurableSpace X] [MeasurableSpace Y]
variable [Fintype ι] [Fintype κ]
variable (μ : Measure X) (ν : Measure Y) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
variable {A : ι' → Set X} {B : κ' → Set Y}

/-- The two searches consume the product of their successful masses,
and both residual laws can still be disintegrated on the finer cells. -/
theorem sum_pair_subcouples (E : ι → Set X) (F : κ → Set Y)
    (mE : ∀ i, MeasurableSet (E i)) (mF : ∀ j, MeasurableSet (F j))
    (dE : Pairwise (Function.onFun Disjoint E)) (dF : Pairwise (Function.onFun Disjoint F))
    (mA : ∀ i, MeasurableSet (A i)) (mB : ∀ j, MeasurableSet (B j))
    {bad : Set (X×Y)} (mBad : MeasurableSet bad) (M : ℝ≥0∞)
    (test : ∀ i j, μ (E i) ≠ 0 → ν (F j) ≠ 0 →
      ∃ H : Subcouples (μ[|E i]) (ν[|F j]) bad, M ≤ H.law univ ∧
        Atomwise μ A (H.law.map Prod.fst) ∧ Atomwise ν B (H.law.map Prod.snd)) :
    ∃ J : Subcouples μ ν bad, μ (⋃ i, E i) * ν (⋃ j, F j) * M ≤ J.law univ ∧
      Atomwise μ A (J.law.map Prod.fst) ∧ Atomwise ν B (J.law.map Prod.snd) := by
  let a := fun i => μ (E i)
  let d := fun j => ν (F j)
  have sa : ∑ i, a i = μ (⋃ i, E i) := by
    rw [measure_iUnion dE mE,tsum_fintype]
  have sd : ∑ j, d j = ν (⋃ j, F j) := by
    rw [measure_iUnion dF mF,tsum_fintype]
  have sa₁ : ∑ i, a i ≤ 1 := sa.trans_le (by rw [← measure_univ (μ := μ)]; exact measure_mono (subset_univ _))
  have sd₁ : ∑ j, d j ≤ 1 := sd.trans_le (by rw [← measure_univ (μ := ν)]; exact measure_mono (subset_univ _))
  have chooseH (ij : ι×κ) : ∃ H : Subcouples (μ[|E ij.1]) (ν[|F ij.2]) bad,
      (a ij.1 ≠ 0 → d ij.2 ≠ 0 → M ≤ H.law univ) ∧
      Atomwise μ A (H.law.map Prod.fst) ∧ Atomwise ν B (H.law.map Prod.snd) := by
    by_cases h : a ij.1 ≠ 0 ∧ d ij.2 ≠ 0
    · obtain ⟨H,hm,hl,hr⟩ := test _ _ h.1 h.2
      exact ⟨H,fun _ _ => hm,hl,hr⟩
    · refine ⟨Subcouples.zero _ _ _,fun h₁ h₂ => (h ⟨h₁,h₂⟩).elim,?_,?_⟩
      · simpa only [Subcouples.zero,Measure.map_zero] using Atomwise.zero μ A
      · simpa only [Subcouples.zero,Measure.map_zero] using Atomwise.zero ν B
  choose H hMass hLeft hRight using chooseH
  let c : ι×κ → ℝ≥0∞ := fun ij => a ij.1 * d ij.2
  let R : Measure (X×Y) := Measure.sum (fun ij => c ij • (H ij).law)
  have hleft : R.map Prod.fst ≤ μ := by
    unfold R
    rw [Measure.map_sum measurable_fst.aemeasurable]
    apply Measure.le_iff.mpr
    intro S mS
    rw [Measure.sum_apply _ mS,tsum_fintype,Fintype.sum_prod_type]
    calc
      _ ≤ ∑ i, ∑ j, a i * d j * (μ[|E i]) S := by
        apply Finset.sum_le_sum
        intro i _
        apply Finset.sum_le_sum
        intro j _
        rw [Measure.map_smul _ measurable_fst.aemeasurable,Measure.smul_apply,smul_eq_mul]
        change a i * d j * ((H (i,j)).law.map Prod.fst) S ≤ _
        gcongr
        exact (H (i,j)).left
      _ ≤ ∑ i, (μ.restrict (E i)) S := by
        apply Finset.sum_le_sum
        intro i _
        simp only [← Finset.sum_mul,← Finset.mul_sum]
        rw [← mass_cond_eq_restrict,Measure.smul_apply,smul_eq_mul]
        have h : a i * (∑ j, d j) ≤ a i := calc
          _ ≤ a i * 1 := by gcongr
          _ = _ := mul_one _
        gcongr
      _ ≤ _ := by
        have hh := Measure.sum_apply (fun i => μ.restrict (E i)) mS
        rw [tsum_fintype] at hh
        rw [← hh,← Measure.restrict_iUnion dE mE]
        exact Measure.restrict_le_self S
  have hright : R.map Prod.snd ≤ ν := by
    unfold R
    rw [Measure.map_sum measurable_snd.aemeasurable]
    apply Measure.le_iff.mpr
    intro S mS
    rw [Measure.sum_apply _ mS,tsum_fintype,Fintype.sum_prod_type_right]
    calc
      _ ≤ ∑ j, ∑ i, a i * d j * (ν[|F j]) S := by
        apply Finset.sum_le_sum
        intro j _
        apply Finset.sum_le_sum
        intro i _
        rw [Measure.map_smul _ measurable_snd.aemeasurable,Measure.smul_apply,smul_eq_mul]
        change a i * d j * ((H (i,j)).law.map Prod.snd) S ≤ _
        gcongr
        exact (H (i,j)).right
      _ ≤ ∑ j, (ν.restrict (F j)) S := by
        apply Finset.sum_le_sum
        intro j _
        simp only [← Finset.sum_mul]
        rw [← mass_cond_eq_restrict,Measure.smul_apply,smul_eq_mul]
        have h : (∑ i, a i) * d j ≤ d j := calc
          _ ≤ 1 * d j := by gcongr
          _ = _ := one_mul _
        gcongr
      _ ≤ _ := by
        have hh := Measure.sum_apply (fun i => ν.restrict (F i)) mS
        rw [tsum_fintype] at hh
        rw [← hh,← Measure.restrict_iUnion dF mF]
        exact Measure.restrict_le_self S
  have hp : R univ ≤ 1 := by
    have hh := hleft univ
    rwa [Measure.map_apply measurable_fst MeasurableSet.univ,preimage_univ,measure_univ (μ := μ)] at hh
  have hfin : IsFiniteMeasure R := ⟨hp.trans_lt ENNReal.one_lt_top⟩
  have hb : R bad = 0 := by
    unfold R
    rw [Measure.sum_apply _ mBad]
    exact ENNReal.tsum_eq_zero.mpr (fun ij => by simp [(H ij).null])
  refine ⟨⟨R,hfin,hleft,hright,hb⟩,?_,?_,?_⟩
  · unfold R
    rw [Measure.sum_apply _ MeasurableSet.univ,tsum_fintype,Fintype.sum_prod_type,← sa,← sd]
    simp only [Finset.sum_mul,Finset.mul_sum]
    conv_lhs => rw [Finset.sum_comm]
    apply Finset.sum_le_sum
    intro i _
    apply Finset.sum_le_sum
    intro j _
    rw [Measure.smul_apply,smul_eq_mul]
    change a i * d j * M ≤ a i * d j * (H (i,j)).law univ
    by_cases ha : a i = 0
    · simp [ha]
    by_cases hd : d j = 0
    · simp [hd]
    gcongr
    exact hMass (i,j) ha hd
  · unfold R
    rw [Measure.map_sum measurable_fst.aemeasurable]
    apply Atomwise.sum mA
    intro ij
    rw [Measure.map_smul _ measurable_fst.aemeasurable]
    exact (hLeft ij).smul _
  · unfold R
    rw [Measure.map_sum measurable_snd.aemeasurable]
    apply Atomwise.sum mB
    intro ij
    rw [Measure.map_smul _ measurable_snd.aemeasurable]
    exact (hRight ij).smul _

end
end KiwiLean.R398
