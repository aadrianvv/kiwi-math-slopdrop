import P3aIntPolyCode
import P3aOnsetCandidateNumerators

namespace KiwiLean.P3a
open PowerSeries Polynomial
open scoped BigOperators

def onsetPrefixCode (d N : ℕ) (f : OnsetPrefix d N) : IntPolyCode :=
  IntPolyCode.pack (N+1) (fun n => if h : n < N+1 then onsetPrefixCoefficient d N f ⟨n,h⟩ else 0)

theorem onsetPrefixCode_poly (d N : ℕ) (f : OnsetPrefix d N) :
    (onsetPrefixCode d N f).poly = onsetPrefixNumerator d N f := by
  classical
  ext n
  unfold onsetPrefixNumerator onsetPrefixCode
  rw [IntPolyCode.coeff_poly,IntPolyCode.coeff_pack]
  simp only [Polynomial.finsetSum_coeff,Polynomial.coeff_monomial]
  by_cases hn : n<N+1
  · rw [ite_eq_left hn,dite_eq_left hn,Finset.sum_eq_single_of_mem ⟨n,hn⟩ (Finset.mem_univ _)]
    · simp
    · intro j _ hj
      exact ite_eq_right (fun he => hj (Fin.ext he))
  · rw [ite_eq_right hn]
    symm
    apply Finset.sum_eq_zero
    intro i _
    have hi : i.val ≠ n := fun he => hn (he ▸ i.isLt)
    simp [hi]

theorem onsetPrefixCode_coeff_zero (d N : ℕ) (f : OnsetPrefix d N) :
    (onsetPrefixCode d N f).coeff 0 = (f ⟨0,Nat.zero_lt_succ N⟩).val := by
  simp [onsetPrefixCode,IntPolyCode.coeff_pack,onsetPrefixCoefficient]

theorem onsetPrefixCode_degree_le (d N : ℕ) (f : OnsetPrefix d N) :
    (onsetPrefixCode d N f).poly.natDegree ≤ N := by
  apply Polynomial.natDegree_le_iff_coeff_eq_zero.mpr
  intro i hi
  rw [IntPolyCode.coeff_poly,IntPolyCode.coeff_zero_outside]
  simpa [onsetPrefixCode] using hi

theorem onsetPrefixCode_eval_one (d N : ℕ) (f : OnsetPrefix d N) :
    (onsetPrefixCode d N f).poly.eval 1 = (f ⟨N,Nat.lt_succ_self N⟩).val := by
  let g (n : ℕ) : ℤ := if h : n<N+1 then (f ⟨n,h⟩).val else (f ⟨N,Nat.lt_succ_self N⟩).val
  let S : ℤ⟦X⟧ := PowerSeries.mk g
  have H (n : ℕ) (hn : N≤n) : PowerSeries.coeff n S = (f ⟨N,Nat.lt_succ_self N⟩).val := by
    simp only [S,PowerSeries.coeff_mk,g]
    by_cases h : n<N+1
    · have he : n=N := by omega
      subst n
      simp
    · simp [h]
  have he : onsetPrefixNumerator d N f = truncNumerator S N := by
    unfold onsetPrefixNumerator truncNumerator
    rw [←Fin.sum_univ_eq_sum_range]
    apply Finset.sum_congr rfl
    intro i _
    congr 1
    rcases i with ⟨i,hi⟩
    cases i with
    | zero => simp [onsetPrefixCoefficient,numerator_coeff_zero,S,g]
    | succ i =>
      have h : i<N+1 := by omega
      simp only [onsetPrefixCoefficient,Nat.succ_ne_zero,ite_false,Nat.succ_sub_one,
        numerator_coeff_succ,S,PowerSeries.coeff_mk,g,dite_eq_left hi,dite_eq_left h]
  rw [onsetPrefixCode_poly,he,numerator_eval_one,H N le_rfl]

/-- Every actual bounded-onset numerator appears in the compact coefficient
array enumeration, with the normalization filters already satisfied. -/
theorem actual_onset_mem_candidate_code {ι : Type*} [Fintype ι]
    (w : ι → ℕ) (hw : ∀ i,0<w i) (A : Set ℕ) (hA : 0∈A) (N c : ℕ)
    (hc : ∀ n ≥ N, repCount w A n = c) :
    ∃ f : OnsetPrefix (Fintype.card ι) N,
      (f ⟨0,Nat.zero_lt_succ N⟩).val = 1 ∧
      (f ⟨N,Nat.lt_succ_self N⟩).val = c ∧
      (1-PowerSeries.X)*(∏ i,PowerSeries.expand (w i) (hw i).ne' (characteristicSeries A)) =
        ((onsetPrefixCode (Fintype.card ι) N f).poly:ℤ⟦X⟧) := by
  obtain ⟨f,hf,hprod⟩ := actual_onset_numerator_mem_prefix w hw A N c hc
  rw [←onsetPrefixCode_poly] at hprod
  refine ⟨f,?_,hf,hprod⟩
  have H := congrArg (PowerSeries.constantCoeff (R := ℤ)) hprod
  have hA0 : PowerSeries.constantCoeff (characteristicSeries A)=1 := by
    simp [←PowerSeries.coeff_zero_eq_constantCoeff_apply,characteristicSeries,hA]
  simp [hA0,IntPolyCode.coeff_poly,onsetPrefixCode_coeff_zero] at H
  exact_mod_cast H.symm

theorem actual_onset_mem_candidate_code_of_card {ι : Type*} [Fintype ι]
    (d : ℕ) (hcard : Fintype.card ι = d) (w : ι → ℕ) (hw : ∀ i,0<w i) (A : Set ℕ) (hA : 0∈A) (N c : ℕ)
    (hc : ∀ n ≥ N, repCount w A n = c) :
    ∃ f : OnsetPrefix d N,
      (f ⟨0,Nat.zero_lt_succ N⟩).val = 1 ∧
      (f ⟨N,Nat.lt_succ_self N⟩).val = c ∧
      (1-PowerSeries.X)*(∏ i,PowerSeries.expand (w i) (hw i).ne' (characteristicSeries A)) =
        ((onsetPrefixCode d N f).poly:ℤ⟦X⟧) := by
  subst d
  exact actual_onset_mem_candidate_code w hw A hA N c hc

#print axioms actual_onset_mem_candidate_code
end KiwiLean.P3a
