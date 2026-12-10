import KiwiLean.Nill.Wave1_1ToricAbstract
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Algebra.BigOperators.Ring.Finset

open Polynomial
open scoped Polynomial
namespace KiwiLean.Wave1_1Toric

theorem binomialKernel_eq_coeff (r j : ℕ) :
    binomialKernel r j = ((X-1 : ℝ[X])^r).coeff j := by
  rw [sub_eq_add_neg,← map_one Polynomial.C,← map_neg,coeff_X_add_C_pow]
  unfold binomialKernel
  ring

theorem boolean_kernel_sum {ι : Type*} [DecidableEq ι] (S : Finset ι) {j : ℕ}
    (hj : j < S.card) :
    (∑ s ∈ S.powerset.erase ∅, binomialKernel s.card j) = -(if j=0 then 1 else 0) := by
  have h : (∑ s ∈ S.powerset, ((X-1 : ℝ[X])^s.card)) = X^S.card := by
    have H := Finset.prod_add (fun _ : ι => (X-1 : ℝ[X])) (fun _ => 1) S
    simpa only [sub_add_cancel,Finset.prod_const,one_pow,mul_one] using H.symm
  have h' := congrArg (fun p : ℝ[X] => p.coeff j) h
  rw [finsetSum_coeff,← Finset.sum_erase_add _ _ (Finset.empty_mem_powerset _)] at h'
  simp only [Finset.card_empty,pow_zero,coeff_one,coeff_X_pow,ite_eq_right (Nat.ne_of_lt hj)] at h'
  simpa only [binomialKernel_eq_coeff,eq_neg_iff_add_eq_zero] using h'

/-- A finite interval with Boolean strict-lower elements has g = 1.
Only the rank-difference-preserving subset correspondence is needed. -/
theorem boolean_toricCoeff {F : Type*} {ι : Type*} [DecidableEq ι]
    (rank : F → ℕ) (below : F → Finset F)
    (hbelow : ∀ x y, y ∈ below x → rank y < rank x)
    (S : F → Finset ι) (hr : ∀ x, (S x).card = rank x)
    (hE : ∀ x, ∃ e : (below x) ≃ ((S x).powerset.erase ∅),
      ∀ y, (e y).val.card = rank x - rank y.val)
    (x : F) (j : ℕ) :
    toricCoeff rank below hbelow x j = if j=0 then 1 else 0 := by
  classical
  induction h : rank x using Nat.strong_induction_on generalizing x j with
  | h n ih =>
    rw [toricCoeff]
    by_cases hz : rank x = 0
    · rw [ite_eq_left hz]
    · rw [ite_eq_right hz]
      by_cases hJ : 2*j < rank x
      · rw [ite_eq_left hJ]
        have hterm (y : below x) :
            (∑ i ∈ Finset.range (j+1), toricCoeff rank below hbelow y.val i *
              binomialKernel (rank x-rank y.val) (j-i)) =
            binomialKernel (rank x-rank y.val) j := by
          have hp := hbelow x y.val y.property
          simp_rw [ih (rank y.val) (h ▸ hp) y.val _ rfl,ite_mul,zero_mul,one_mul]
          rw [Finset.sum_ite_eq' _ _ _]
          simp
        simp_rw [hterm]
        obtain ⟨e,he⟩ := hE x
        have hS : (∑ i : below x, binomialKernel (rank x-rank i.val) j) =
            ∑ s : (S x).powerset.erase ∅, binomialKernel s.val.card j :=
          Fintype.sum_equiv e _ _ (fun y => congrArg (fun r => binomialKernel r j) (he y).symm)
        have K := boolean_kernel_sum (S x) (j := j) (by rw [hr]; omega)
        rw [← Finset.sum_attach,show ((S x).powerset.erase ∅).attach = Finset.univ from by ext; simp] at K
        rw [show (below x).attach = Finset.univ from by ext; simp,hS,K,neg_neg]
      · have hj : j ≠ 0 := by rintro rfl; omega
        rw [ite_eq_right hJ,ite_eq_right hj]

#print axioms boolean_toricCoeff
end KiwiLean.Wave1_1Toric
