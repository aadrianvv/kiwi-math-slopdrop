import QuotientRadialLower
import Mathlib.Algebra.BigOperators.NatAntidiagonal
namespace KiwiLean.P3a
open PowerSeries Filter
open scoped BigOperators

theorem formal_quotient_coeff_succ (U : Polynomial ℤ) (B F : PowerSeries ℤ)
    (hU : U.coeff 0 = 1) (h : F = (U : PowerSeries ℤ)*B) (n : ℕ) :
    PowerSeries.coeff (n+1) B =
      PowerSeries.coeff (n+1) F -
        ∑ i ∈ Finset.range (n+1), U.coeff (i+1) * PowerSeries.coeff (n-i) B := by
  have H := congrArg (PowerSeries.coeff (n+1)) h
  rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (f:=fun i j => PowerSeries.coeff i (U : PowerSeries ℤ) * PowerSeries.coeff j B),
    Finset.sum_range_succ'] at H
  simp only [Polynomial.coeff_coe, hU, Nat.sub_zero, one_mul] at H
  have he (i : ℕ) : n+1-(i+1)=n-i := by omega
  simp_rw [he] at H
  linarith

theorem characteristic_quotient_coeff_bound (A : Set ℕ) (U : Polynomial ℤ) (B : PowerSeries ℤ)
    (hU : U.coeff 0 = 1) (hB : PowerSeries.constantCoeff B = 1)
    (h : characteristicSeries A = (U : PowerSeries ℤ)*B) :
    ∃ M : ℝ, 1 ≤ M ∧ ∀ n : ℕ, ‖((PowerSeries.coeff n B : ℤ) : ℂ)‖ ≤ M^n := by
  let T (i : ℕ) : ℝ := ‖(U.coeff (i+1) : ℂ)‖
  let S := ∑ i ∈ Finset.range U.natDegree, T i
  let M := 1+S
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun _ _ => norm_nonneg _
  have hM : 1 ≤ M := by dsimp [M]; linarith
  have hSum (n : ℕ) : (∑ i ∈ Finset.range n,T i) ≤ S := by
    change (∑ i ∈ Finset.range n,T i) ≤ ∑ i ∈ Finset.range U.natDegree,T i
    by_cases hn : n ≤ U.natDegree
    · exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hn) (fun _ _ _ => norm_nonneg _)
    · apply le_of_eq
      symm
      apply Finset.sum_subset (Finset.range_mono (by omega))
      intro i _ hi
      have hh : U.natDegree < i+1 := by rw [Finset.mem_range] at hi; omega
      simp only [T,Polynomial.coeff_eq_zero_of_natDegree_lt hh,Int.cast_zero,norm_zero]
  refine ⟨M,hM,?_⟩
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    cases n with
    | zero =>
      rw [PowerSeries.coeff_zero_eq_constantCoeff_apply,hB,Int.cast_one,norm_one,pow_zero]
    | succ n =>
      have He := formal_quotient_coeff_succ U B (characteristicSeries A) hU h n
      rw [He,Int.cast_sub,Int.cast_sum]
      have hF := indicatorScalar_norm_le A (n+1)
      change ‖((PowerSeries.coeff (n+1) (characteristicSeries A) : ℤ) : ℂ)‖ ≤ 1 at hF
      have hSsum : ‖∑ i ∈ Finset.range (n+1),
          ((U.coeff (i+1) * PowerSeries.coeff (n-i) B : ℤ) : ℂ)‖ ≤ S*M^n := by
        refine (norm_sum_le _ _).trans ?_
        calc
          _ ≤ ∑ i ∈ Finset.range (n+1), T i * M^n := by
            apply Finset.sum_le_sum
            intro i _
            rw [Int.cast_mul,norm_mul]
            exact mul_le_mul_of_nonneg_left
              ((ih (n-i) (by omega)).trans (pow_le_pow_right₀ hM (Nat.sub_le n i)))
              (norm_nonneg _)
          _ = (∑ i ∈ Finset.range (n+1), T i) * M^n := (Finset.sum_mul _ _ _).symm
          _ ≤ _ := mul_le_mul_of_nonneg_right (hSum (n+1)) (by positivity)
      have Hbound := (norm_sub_le _ _).trans (add_le_add hF hSsum)
      refine Hbound.trans ?_
      rw [pow_succ',show M=1+S by rfl,add_mul,one_mul]
      have hpow : 1 ≤ M^n := one_le_pow₀ hM
      linarith

theorem characteristic_quotient_summable_near_zero (A : Set ℕ) (U : Polynomial ℤ)
    (B : PowerSeries ℤ) (hU : U.coeff 0 = 1) (hB : PowerSeries.constantCoeff B = 1)
    (h : characteristicSeries A = (U : PowerSeries ℤ)*B) :
    ∃ M : ℝ, 1 ≤ M ∧ ∀ z : ℂ, ‖z‖ < 1/M → Summable (fun n => ‖evalTerm B z n‖) := by
  obtain ⟨M,hM,hbound⟩ := characteristic_quotient_coeff_bound A U B hU hB h
  refine ⟨M,hM,?_⟩
  intro z hz
  have hpos : 0 < M := zero_lt_one.trans_le hM
  have hlt : M*‖z‖ < 1 := (lt_div_iff₀' hpos).mp hz
  have H := summable_geometric_of_lt_one (mul_nonneg hpos.le (norm_nonneg _)) hlt
  refine H.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => ?_)
  rw [evalTerm,norm_mul,norm_pow,mul_pow]
  exact mul_le_mul_of_nonneg_right (hbound n) (by positivity)

#print axioms characteristic_quotient_summable_near_zero
end KiwiLean.P3a
