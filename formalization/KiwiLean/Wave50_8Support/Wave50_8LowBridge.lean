module

public import KiwiLean.Wave50_8Support.Wave50_8FominBridge

@[expose] public section

open scoped BigOperators
open Real ArithmeticFunction
namespace KiwiLean.Wave50_8

def correctionDivisors (n : ℕ) : Finset ℕ := n.divisors.filter (fun d => 1 < d)

theorem correctionDivisors_eq_erase (n : ℕ) :
    correctionDivisors n = n.divisors.erase 1 := by
  ext d
  simp only [correctionDivisors,Finset.mem_filter,Finset.mem_erase]
  constructor
  · exact fun h => ⟨by omega,h.1⟩
  · intro h
    have := Nat.pos_of_mem_divisors h.2
    exact ⟨h.2,by omega⟩

def rowWeight (n : ℕ) (transpose : Bool) (d : ℕ) : ℝ :=
  (moebius d : ℝ) * if transpose then (cycleSign n d : ℝ) else 1

theorem rowWeight_abs_le (n : ℕ) (t : Bool) (d : ℕ) : |rowWeight n t d| ≤ 1 := by
  have H : |(moebius d:ℝ)| ≤ 1 := by exact_mod_cast (abs_moebius_le_one (n := d))
  cases t
  · simpa [rowWeight] using H
  · have K : |(cycleSign n d:ℝ)| = 1 := by exact_mod_cast cycleSign_abs n d
    simpa [rowWeight,abs_mul,K] using H

theorem rowWeight_sum (n : ℕ) (hn : 2 < n) (t : Bool) :
    ∑ d ∈ correctionDivisors n, rowWeight n t d = -1 := by
  rw [correctionDivisors_eq_erase]
  cases t
  · have H := Finset.sum_erase_add n.divisors (fun d => moebius d)
      (Nat.one_mem_divisors.mpr (by omega : n ≠ 0))
    rw [moebius_sum_eq_zero n (by omega),moebius_apply_one] at H
    have H' : (∑ d ∈ n.divisors.erase 1, moebius d) = -1 := by omega
    simpa [rowWeight] using
      (show (∑ d ∈ n.divisors.erase 1, (moebius d:ℝ)) = -1 by exact_mod_cast H')
  · simpa [rowWeight] using
      (show (∑ d ∈ n.divisors.erase 1, (moebius d:ℝ)*(cycleSign n d:ℝ)) = -1 by
        exact_mod_cast moebius_cycleSign_nontrivial_sum n hn)

theorem normalized_low_rows (n : ℕ) (hn : 4 ≤ n) (t : Bool) :
    let S := correctionDivisors n
    let w := rowWeight n t
    let x := (n:ℝ)
    RowEstimate n (exp 1) ((∑ d ∈ S, w d*(-1)) / (x-1)) ∧
    RowEstimate n (exp 1) ((∑ d ∈ S, w d*(if d=2 then x/2 else 0)) / (x*(x-3)/2)) ∧
    RowEstimate n (exp 1) ((∑ d ∈ S, w d*(1-if d=2 then x/2 else 0)) / ((x-1)*(x-2)/2)) := by
  let S := correctionDivisors n
  let w := rowWeight n t
  let x := (n:ℝ)
  have hnR : 4 ≤ x := by dsimp [x]; exact_mod_cast hn
  have hN : 0 < x := by linarith
  have h1 : 0 < x-1 := by linarith
  have h2 : 0 < x-2 := by linarith
  have h3 : 0 < x-3 := by linarith
  obtain ⟨A,B,C⟩ := low_character_sums S w x (rowWeight_sum n (by omega) t)
  have hEven (h : 2 ∈ S) : Even n := even_iff_two_dvd.mpr
    (Nat.dvd_of_mem_divisors (Finset.mem_filter.mp h).1)
  have HW : |w 2| ≤ 1 := rowWeight_abs_le n t 2
  have HB : |w 2 * (x/2)| ≤ x/2 := by
    rw [abs_mul,abs_of_nonneg (div_nonneg hN.le (by norm_num : (0:ℝ) ≤ 2))]
    simpa using mul_le_mul_of_nonneg_right HW (show 0 ≤ x/2 by positivity)
  have Hpair : (x/2)/(x*(x-3)/2) = 1/(x-3) := by
    field_simp [hN.ne',h3.ne']
  have Hext : (1+x/2)/((x-1)*(x-2)/2) = (x+2)/((x-1)*(x-2)) := by field_simp [h1.ne',h2.ne']; ring
  have HextOdd : 1/((x-1)*(x-2)/2) = 2/((x-1)*(x-2)) := by field_simp [h1.ne',h2.ne']
  change RowEstimate n _ ((∑ d ∈ S, w d*(-1)) / (x-1)) ∧
    RowEstimate n _ ((∑ d ∈ S, w d*(if d=2 then x/2 else 0)) / (x*(x-3)/2)) ∧
    RowEstimate n _ ((∑ d ∈ S, w d*(1-if d=2 then x/2 else 0)) / ((x-1)*(x-2)/2))
  refine ⟨.standard ?_,.pair ?_,.exterior ?_⟩
  · rw [A,abs_of_nonneg (by positivity)]
  · have hp : 0 < x*(x-3)/2 := div_pos (mul_pos hN h3) (by norm_num)
    rw [B,abs_div,abs_of_pos hp]
    by_cases h : 2∈S
    · rw [ite_eq_left h,ite_eq_left (hEven h),← Hpair]
      exact div_le_div_of_nonneg_right HB hp.le
    · rw [ite_eq_right h,abs_zero,zero_div]
      split_ifs
      · exact div_nonneg (by norm_num) h3.le
      · exact le_rfl
  · have hp : 0 < (x-1)*(x-2)/2 := div_pos (mul_pos h1 h2) (by norm_num)
    rw [C,abs_div,abs_of_pos hp]
    by_cases h : 2∈S
    · rw [ite_eq_left h,ite_eq_left (hEven h),← Hext]
      apply div_le_div_of_nonneg_right _ hp.le
      calc
        _ ≤ |(-1:ℝ)| + |w 2*(x/2)| := abs_sub _ _
        _ ≤ _ := by simpa only [abs_neg,abs_one] using add_le_add (le_refl (1:ℝ)) HB
    · rw [ite_eq_right h,sub_zero,abs_neg,abs_one,HextOdd]
      split_ifs
      · exact div_le_div_of_nonneg_right (by linarith) (mul_nonneg h1.le h2.le)
      · exact le_rfl

#print axioms normalized_low_rows
end KiwiLean.Wave50_8
