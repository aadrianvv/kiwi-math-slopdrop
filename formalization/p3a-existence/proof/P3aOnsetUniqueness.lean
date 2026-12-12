import RationalProduct
import Mathlib.RingTheory.PowerSeries.NoZeroDivisors
import Mathlib.Algebra.BigOperators.NatAntidiagonal

namespace KiwiLean.P3a
open PowerSeries Polynomial
open scoped BigOperators Classical

/-- With a unique weight one and constant term one, the weighted-product
identity determines the formal series uniquely, coefficient by coefficient. -/
theorem weighted_series_unique {ι : Type*} [Fintype ι] (w : ι → ℕ) (hw : ∀ i, 0 < w i)
    (i₀ : ι) (h₀ : w i₀ = 1) (hother : ∀ i ≠ i₀, 1 < w i)
    (F G : ℤ⟦X⟧) (hF : PowerSeries.constantCoeff F = 1) (hG : PowerSeries.constantCoeff G=1)
    (hprod : (∏ i,PowerSeries.expand (w i) (hw i).ne' F) =
      ∏ i,PowerSeries.expand (w i) (hw i).ne' G) : F = G := by
  let S := (Finset.univ : Finset ι).erase i₀
  let F' := ∏ i ∈ S, PowerSeries.expand (w i) (hw i).ne' F
  let G' := ∏ i ∈ S, PowerSeries.expand (w i) (hw i).ne' G
  have hep (H : ℤ⟦X⟧) : PowerSeries.expand (w i₀) (hw i₀).ne' H = H := by
    simp [h₀]
  have hFG : F*F' = G*G' := by
    have H (H : ℤ⟦X⟧) : H*(∏ i ∈ S, PowerSeries.expand (w i) (hw i).ne' H) =
        ∏ i, PowerSeries.expand (w i) (hw i).ne' H := by
      conv_lhs => arg 1; rw [←hep H]
      exact Finset.mul_prod_erase (Finset.univ : Finset ι) (fun i => PowerSeries.expand (w i) (hw i).ne' H) (Finset.mem_univ i₀)
    exact (H F).trans (hprod.trans (H G).symm)
  have hc0 : PowerSeries.coeff 0 F' = 1 ∧ PowerSeries.coeff 0 G' = 1 := by
    simp [F',G',PowerSeries.coeff_zero_eq_constantCoeff,hF,hG]
  ext n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hn : n=0
    · simp [hn,PowerSeries.coeff_zero_eq_constantCoeff,hF,hG]
    have htail (j : ℕ) (hj : j≤n) : PowerSeries.coeff j F' = PowerSeries.coeff j G' := by
      unfold F' G'
      rw [PowerSeries.coeff_prod,PowerSeries.coeff_prod]
      apply Finset.sum_congr rfl
      intro σ hσ
      apply Finset.prod_congr rfl
      intro i hi
      have hsum := (Finset.mem_finsuppAntidiag.mp hσ).1
      have hi' : σ i ≤ n := by
        have H := Finset.single_le_sum (f:=fun i => σ i) (fun _ _ => Nat.zero_le _) hi
        rw [hsum] at H
        exact H.trans hj
      have hwi := hother i (Finset.mem_erase.mp hi).1
      have H : σ i / w i < n := (Nat.div_le_div_right hi').trans_lt
        (Nat.div_lt_self (Nat.pos_of_ne_zero hn) hwi)
      simp only [PowerSeries.coeff_expand,ih _ H]
    have hh := congrArg (PowerSeries.coeff n) hFG
    rw [PowerSeries.coeff_mul,PowerSeries.coeff_mul,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
      Finset.sum_range_succ,Finset.sum_range_succ,Nat.sub_self,hc0.1,hc0.2,mul_one,mul_one] at hh
    have hs : (∑ i ∈ Finset.range n, PowerSeries.coeff i F * PowerSeries.coeff (n-i) F') =
        ∑ i ∈ Finset.range n, PowerSeries.coeff i G * PowerSeries.coeff (n-i) G' := by
      apply Finset.sum_congr rfl
      intro i hi
      rw [ih _ (Finset.mem_range.mp hi),htail _ (Nat.sub_le _ _)]
    rw [hs] at hh
    exact add_left_cancel hh

theorem normalized_sets_same_weighted_numerator {ι : Type*} [Fintype ι]
    (w : ι → ℕ) (hw : ∀ i, 0 < w i) (i₀ : ι) (h₀ : w i₀ = 1)
    (hother : ∀ i ≠ i₀, 1 < w i)
    (A B : Set ℕ) (hA : 0 ∈ A) (hB : 0 ∈ B) (Q : ℤ[X])
    (hAQ : (1-PowerSeries.X)*(∏ i,PowerSeries.expand (w i) (hw i).ne'
      (characteristicSeries A)) = (Q:ℤ⟦X⟧))
    (hBQ : (1-PowerSeries.X)*(∏ i,PowerSeries.expand (w i) (hw i).ne'
      (characteristicSeries B)) = (Q:ℤ⟦X⟧)) : A = B := by
  have hn : (1-PowerSeries.X : ℤ⟦X⟧) ≠ 0 := by
    intro h
    have H := congrArg (PowerSeries.coeff (R := ℤ) 0) h
    simp at H
  have H := weighted_series_unique w hw i₀ h₀ hother (characteristicSeries A)
    (characteristicSeries B) (by simp [←PowerSeries.coeff_zero_eq_constantCoeff_apply,characteristicSeries,hA])
    (by simp [←PowerSeries.coeff_zero_eq_constantCoeff_apply,characteristicSeries,hB])
    (mul_left_cancel₀ hn (hAQ.trans hBQ.symm))
  ext j
  have H' := congrArg (PowerSeries.coeff j) H
  by_cases ha : j ∈ A <;> by_cases hb : j ∈ B <;>
    simp [characteristicSeries,ha,hb] at H' ⊢

#print axioms weighted_series_unique
#print axioms normalized_sets_same_weighted_numerator
end KiwiLean.P3a
