import KiwiLean.S0003.GroupFlags

/-! Quantitative product approximation from finite joint laws. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.S0003
open Set Filter Real MeasureTheory
open scoped Topology
namespace Arrangement

variable {ι α Ω : Type*} [Fintype ι] [MeasurableSpace Ω]
    (P : Measure Ω) [IsFiniteMeasure P] {A : ι → Set Ω} {B : ι → α → Set Ω}
    (ma : ∀ i, MeasurableSet (A i)) (mb : ∀ i x, MeasurableSet (B i x))

include ma mb

lemma miss_meas (Z : Finset α) : MeasurableSet (missGroup A B Z) := by
  simp only [missGroup,ofPred_forall,ofPred_and]
  exact MeasurableSet.iInter fun i => (ma i).inter
    (Finset.measurableSet_biInter _ fun x _ => (mb i x).compl)

lemma hit_meas (Y : ι → Finset α) : MeasurableSet (hitGroup A B Y) := by
  simp only [hitGroup,ofPred_forall,ofPred_and]
  exact MeasurableSet.iInter fun i => (ma i).inter (Finset.measurableSet_biInter _ fun x _ => mb i x)

lemma group_law (Z : Finset α) :
    P.real (missGroup A B Z) = ∑ Y ∈ tests Z, coeff Y * P.real (hitGroup A B Y) := by
  rw [←integral_flag (miss_meas ma mb Z)]
  simp_rw [group_identity]
  rw [integral_finsetSum]
  · apply Finset.sum_congr rfl
    intro Y _
    rw [integral_const_mul,integral_flag (hit_meas ma mb Y)]
  exact fun Y _ => (integrable_flag (hit_meas ma mb Y) P).const_mul _

theorem group_error (Z : Finset α) (g : ι → Finset α → ℝ) {b ε : ℝ}
    (bound : ∀ Y : ι → Finset α, (∀ i, Y i ⊆ Z) →
      |P.real (hitGroup A B Y) / b - ∏ i, g i (Y i)| ≤ ε) :
    |P.real (missGroup A B Z) / b -
      ∏ i, ∑ Y ∈ Z.powerset, (-1:ℝ)^Y.card * g i Y| ≤
        (2:ℝ)^(Z.card * Fintype.card ι) * ε := by
  classical
  have E : (2:ℝ)^(Z.card * Fintype.card ι) * ε =
      ∑ _Y ∈ tests (ι := ι) Z, ε := by
    simp [tests,Fintype.card_piFinset,pow_mul]
  rw [E,group_law P ma mb,Finset.sum_div,Finset.prod_univ_sum]
  unfold tests
  rw [←Finset.sum_sub_distrib]
  apply le_trans (Finset.abs_sum_le_sum_abs _ _)
  apply Finset.sum_le_sum
  intro Y hY
  have H := bound Y (fun i => Finset.mem_powerset.mp (Fintype.mem_piFinset.mp hY i))
  rw [Finset.prod_mul_distrib]
  change |coeff Y * _ / b - coeff Y * _| ≤ ε
  rw [mul_div_assoc,←mul_sub,abs_mul,coeff_abs,one_mul]
  exact H

end Arrangement
end KiwiLean.S0003
