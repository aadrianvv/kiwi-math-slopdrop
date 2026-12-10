module

public import Mathlib.NumberTheory.ArithmeticFunction.Moebius
public import Mathlib.Tactic

@[expose] public section

open scoped BigOperators
open Finset ArithmeticFunction
namespace KiwiLean.Wave50_8

def cycleSign (n d : ℕ) : ℤ :=
  if 2 ∣ n then if 2 ∣ n/d then 1 else -1 else 1

theorem moebius_sum_eq_zero (n : ℕ) (hn : 1 < n) :
    ∑ d ∈ n.divisors, moebius d = 0 := by
  rw [← coe_mul_zeta_apply,moebius_mul_coe_zeta,one_apply_ne hn.ne']

theorem even_quotient_filter (n : ℕ) (hn : 0 < n) (h2 : 2 ∣ n) :
    n.divisors.filter (fun d => 2 ∣ n/d) = (n/2).divisors := by
  ext d
  simp only [mem_filter,Nat.mem_divisors]
  have hN : n ≠ 0 := hn.ne'
  have hQ : n/2 ≠ 0 := by
    have H := Nat.div_mul_cancel h2
    omega
  constructor
  · rintro ⟨⟨hd,_⟩,he⟩
    refine ⟨(Nat.dvd_div_iff_mul_dvd h2).mpr ?_,hQ⟩
    simpa [mul_comm] using (Nat.dvd_div_iff_mul_dvd hd).mp he
  · rintro ⟨hd,_⟩
    have hh := (Nat.dvd_div_iff_mul_dvd h2).mp hd
    have hdn : d ∣ n := (dvd_mul_left _ _).trans hh
    refine ⟨⟨hdn,hN⟩,(Nat.dvd_div_iff_mul_dvd hdn).mpr ?_⟩
    simpa [mul_comm] using hh

/-- On an even order, 2 times the Möbius mass over the even quotients,
less the total mass, is the signed mass. The even-quotient divisors are
exactly those of n/2. This avoids squarefree splitting. -/
theorem moebius_cycleSign_sum_eq_zero (n : ℕ) (hn : 2 < n) :
    ∑ d ∈ n.divisors, moebius d * cycleSign n d = 0 := by
  have H := moebius_sum_eq_zero n (by omega)
  by_cases h2 : 2 ∣ n
  · have Hq : 1 < n/2 := by
      have hh := Nat.div_mul_cancel h2
      omega
    have Hhalf := moebius_sum_eq_zero (n/2) Hq
    have Hf := even_quotient_filter n (by omega) h2
    have HF : (∑ d ∈ n.divisors.filter (fun d => 2 ∣ n/d), moebius d) = 0 := by rw [Hf]; exact Hhalf
    unfold cycleSign
    simp only [ite_eq_left h2]
    have EQ (d : ℕ) : moebius d * (if 2 ∣ n/d then 1 else -1) =
        2*(if 2 ∣ n/d then moebius d else 0)-moebius d := by
      by_cases h : 2 ∣ n/d
      · simp only [ite_eq_left h]
        ring
      · simp [h]
    simp_rw [EQ]
    rw [Finset.sum_sub_distrib,← Finset.mul_sum,← Finset.sum_filter,HF,H]
    norm_num
  · simpa [cycleSign, h2] using H

theorem moebius_cycleSign_nontrivial_sum (n : ℕ) (hn : 2 < n) :
    ∑ d ∈ n.divisors.erase 1, moebius d * cycleSign n d = -1 := by
  have H := Finset.sum_erase_add n.divisors (fun d => moebius d * cycleSign n d)
    (Nat.one_mem_divisors.mpr (by omega : n ≠ 0))
  rw [moebius_cycleSign_sum_eq_zero n hn] at H
  have h1 : cycleSign n 1 = 1 := by unfold cycleSign; rw [Nat.div_one]; split_ifs <;> rfl
  simp only [moebius_apply_one,h1,one_mul] at H
  omega

#print axioms moebius_cycleSign_nontrivial_sum
end KiwiLean.Wave50_8
