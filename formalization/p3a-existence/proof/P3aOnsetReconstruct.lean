import Mathlib.RingTheory.PowerSeries.Expand
import Mathlib.Algebra.BigOperators.NatAntidiagonal
import Mathlib.Tactic

namespace KiwiLean.P3a
open PowerSeries Polynomial
open scoped BigOperators

/-- Compute coefficients of the product of the expanded series, omitting
the distinguished weight-one factor. -/
def weightedTailCoeff {ι : Type*} [Fintype ι] [DecidableEq ι]
    (w : ι → ℕ) (i₀ : ι) (g : ℕ → ℤ) (m : ℕ) : ℤ :=
  let S := (Finset.univ : Finset ι).erase i₀
  ∑ l ∈ Finset.finsuppAntidiag S m,
    ∏ i ∈ S, if w i ∣ l i then g (l i / w i) else 0

/-- The constant-one input series is reconstructed with exact arithmetic
from the desired weighted-product coefficients. -/
def weightedReconstructCoeff {ι : Type*} [Fintype ι] [DecidableEq ι]
    (w : ι → ℕ) (i₀ : ι) (p : ℕ → ℤ) (n : ℕ) : ℤ :=
  if n=0 then 1 else p n -
    ∑ i ∈ Finset.range n,
      (if _hi : i < n then weightedReconstructCoeff w i₀ p i else 0) *
        weightedTailCoeff w i₀ (fun j => if _hj : j < n then
          weightedReconstructCoeff w i₀ p j else 0) (n-i)
termination_by n

/-- The effective triangular reconstruction has exactly the desired
weighted product for every constant-one target. -/
theorem weighted_reconstruction_product {ι : Type*} [Fintype ι] [DecidableEq ι]
    (w : ι → ℕ) (hw : ∀ i, 0 < w i) (i₀ : ι) (h₀ : w i₀=1)
    (hother : ∀ i ≠ i₀, 1 < w i) (p : ℕ → ℤ) (hp : p 0=1) :
    let F : ℤ⟦X⟧ := PowerSeries.mk (weightedReconstructCoeff w i₀ p)
    ∏ i, PowerSeries.expand (w i) (hw i).ne' F = PowerSeries.mk p := by
  dsimp only
  let f := weightedReconstructCoeff w i₀ p
  let F : ℤ⟦X⟧ := PowerSeries.mk f
  let S := (Finset.univ : Finset ι).erase i₀
  let H := ∏ i ∈ S, PowerSeries.expand (w i) (hw i).ne' F
  have P : ∏ i, PowerSeries.expand (w i) (hw i).ne' F = F*H := by
    have H₀ : PowerSeries.expand (w i₀) (hw i₀).ne' F = F := by simp [h₀]
    unfold H S
    conv_rhs => arg 1; rw [←H₀]
    exact (Finset.mul_prod_erase (Finset.univ : Finset ι)
      (fun i => PowerSeries.expand (w i) (hw i).ne' F) (Finset.mem_univ i₀)).symm
  have hf0 : f 0 = 1 := by
    change weightedReconstructCoeff w i₀ p 0 = 1
    rw [weightedReconstructCoeff]
    rfl
  have hFc : PowerSeries.constantCoeff F = 1 := by
    rw [←PowerSeries.coeff_zero_eq_constantCoeff]
    simpa only [F,PowerSeries.coeff_mk] using hf0
  have hHc : PowerSeries.constantCoeff H = 1 := by simp [H,hFc]
  have hH0 : PowerSeries.coeff 0 H = 1 :=
    by rw [PowerSeries.coeff_zero_eq_constantCoeff,hHc]
  change (∏ i, PowerSeries.expand (w i) (hw i).ne' F) = _
  rw [P]
  ext n
  by_cases hn : n=0
  · subst n
    rw [PowerSeries.coeff_zero_eq_constantCoeff, map_mul,hFc,hHc]
    simp [hp]
  · have Ht (j : ℕ) (hj : j≤n) :
        weightedTailCoeff w i₀ (fun k => if k < n then f k else 0) j =
          PowerSeries.coeff j H := by
      unfold weightedTailCoeff H
      rw [PowerSeries.coeff_prod]
      apply Finset.sum_congr rfl
      intro σ hσ
      apply Finset.prod_congr rfl
      intro i hi
      have hsum := (Finset.mem_finsuppAntidiag.mp hσ).1
      have hi' : σ i ≤ n := by
        have HH := Finset.single_le_sum (f:=fun i => σ i) (fun _ _ => Nat.zero_le _) hi
        rw [hsum] at HH
        exact HH.trans hj
      have hwi := hother i (Finset.mem_erase.mp hi).1
      have H' : σ i / w i < n := (Nat.div_le_div_right hi').trans_lt
        (Nat.div_lt_self (Nat.pos_of_ne_zero hn) hwi)
      simp [PowerSeries.coeff_expand,F,H']
    rw [PowerSeries.coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,Finset.sum_range_succ,
      Nat.sub_self,hH0,mul_one,PowerSeries.coeff_mk]
    have Hr : f n = p n -
        ∑ i ∈ Finset.range n, f i * PowerSeries.coeff (n-i) H := by
      change weightedReconstructCoeff w i₀ p n = _
      rw [weightedReconstructCoeff,ite_eq_right hn]
      congr 1
      apply Finset.sum_congr rfl
      intro i hi
      rw [dite_eq_left (Finset.mem_range.mp hi)]
      change f i * weightedTailCoeff w i₀ (fun k => if _ : k < n then f k else 0) (n-i) = _
      exact congrArg (f i * ·) (Ht (n-i) (Nat.sub_le _ _))
    simp only [F, PowerSeries.coeff_mk]
    rw [Hr]
    ring

#print axioms weighted_reconstruction_product
end KiwiLean.P3a
