import KiwiLean.S0003.Bonferroni
import KiwiLean.S0003.FlagMeasure

/-! Second moment bound for an empty mesh. The sum over ordered
pairs includes the diagonal, with no stationarity assumption. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.S0003
open Set Real MeasureTheory Arrangement
namespace Tail

variable {α Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {A : α → Set Ω}

lemma empty_variance (P : Measure Ω) [IsProbabilityMeasure P]
    (h : ∀ i, MeasurableSet (A i)) (s : Finset α) :
    P.real (noneHit A s) * (∑ i ∈ s, P.real (A i))^2 ≤
      (∑ i ∈ s, ∑ j ∈ s, P.real (A i ∩ A j)) - (∑ i ∈ s, P.real (A i))^2 := by
  let m := ∑ i ∈ s, P.real (A i)
  let N (w : Ω) := ∑ i ∈ s, flag (w ∈ A i)
  let Q (i : α) (w : Ω) := ∑ j ∈ s, flag (w ∈ A i ∩ A j)
  have I : Integrable N P := integrable_finsetSum _ (fun i _ => integrable_flag (h i) P)
  have J (i : α) : Integrable (Q i) P :=
    integrable_finsetSum _ (fun j _ => integrable_flag ((h i).inter (h j)) P)
  have hn : (∫ w, N w ∂P) = m := by
    unfold N
    rw [integral_finsetSum _ (fun i _ => integrable_flag (h i) P)]
    exact Finset.sum_congr rfl fun i _ => integral_flag (h i) P
  have hq : (∫ w, ∑ i ∈ s, Q i w ∂P) = ∑ i ∈ s, ∑ j ∈ s, P.real (A i ∩ A j) := by
    rw [integral_finsetSum _ (fun i _ => J i)]
    refine Finset.sum_congr rfl fun i _ => ?_
    unfold Q
    rw [integral_finsetSum _ (fun j _ => integrable_flag ((h i).inter (h j)) P)]
    exact Finset.sum_congr rfl fun j _ => integral_flag ((h i).inter (h j)) P
  have II : Integrable (fun w => ∑ i ∈ s, Q i w) P := integrable_finsetSum _ (fun i _ => J i)
  have Ib : Integrable (fun w => (2*m) * N w) P := I.const_mul _
  have Id : Integrable (fun w => (∑ i ∈ s, Q i w) - (2*m) * N w) P := II.sub Ib
  have K : (∫ w, flag (w ∈ noneHit A s) * m^2 ∂P) ≤
      ∫ w, (∑ i ∈ s, Q i w) - (2*m) * N w + m^2 ∂P := by
    apply integral_mono ((integrable_flag (none_meas h s) P).mul_const _)
      (Id.add (integrable_const _))
    intro w
    have H : (∑ i ∈ s, Q i w) = (N w)^2 := by
      unfold Q N
      rw [sq, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      by_cases e : w ∈ A i
      · rw [flag_true e,one_mul]
        simp only [mem_inter_iff,e,true_and]
      rw [flag_false e,zero_mul,flag_false (fun hw => e hw.1)]
    simp only [Pi.add_apply, H]
    by_cases E : w ∈ noneHit A s
    · have h0 : N w = 0 := Finset.sum_eq_zero fun i hi => flag_false (E i hi)
      rw [flag_true E,h0]
      exact le_of_eq (by ring)
    rw [flag_false E,zero_mul]
    nlinarith [sq_nonneg (N w - m)]
  rw [integral_mul_const,integral_flag (none_meas h s),
    integral_add Id (integrable_const _), integral_sub II Ib,
    integral_const_mul, integral_const,probReal_univ,smul_eq_mul,one_mul,hn,hq] at K
  change _ ≤ (∑ i ∈ s, ∑ j ∈ s, P.real (A i ∩ A j)) - m^2
  exact K.trans (le_of_eq (by ring))

end Tail
end KiwiLean.S0003
