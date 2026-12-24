import ValuationKernelInjective
namespace KiwiLean.P3a
open scoped BigOperators

theorem clippedDifference_bound {ι : Type*} [DecidableEq ι] (S : Finset ι)
    (f : (ι→ℕ)→ℝ) (M : ℝ) (h : ∀ j, |f j| ≤ M) :
    ∀ j, |clippedDifference S f j| ≤ S.powerset.card * M := by
  intro j
  unfold clippedDifference
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  rw [← nsmul_eq_mul, ← Finset.sum_const]
  apply Finset.sum_le_sum
  intro T _
  rw [abs_mul,abs_pow,abs_neg,abs_one,one_pow,one_mul]
  exact h _

/-- Boundedness of the radial profile forces uniform boundedness of the
Euler coefficients. The coefficient deduction needs no analytic theorem. -/
theorem valuation_euler_bounded_of_radial_profile {J : Type*} [Fintype J] [Nonempty J]
    (w : J→ℕ) (hw : ∀ i, 0<w i)
    (S : Finset ℕ) (hS : ∀ p∈S,p.Prime) (hW : ∀ i,(w i).primeFactors⊆S)
    (f e : (S→ℕ)→ℝ) (P : Finset (S→ℕ)) (r : (S→ℕ)→ℝ)
    (hRad : ∀ j, (∑ i, clippedShift (valuationVector S (w i)) f j) =
      ∑ u ∈ P, if j≤u then r u else 0)
    (hE : ∀ v, (∑ i, if valuationVector S (w i)≤v then e (v-valuationVector S (w i)) else 0) =
      if v∈P then r v else 0)
    (M : ℝ) (hf : ∀ v, |f v|≤M) :
    ∀ v, |e v|≤(2:ℝ)^Fintype.card S*M := by
  classical
  let sg := (-1:ℝ)^Fintype.card S
  let g (v : S→ℕ) := clippedDifference Finset.univ f (v+1)
  have hc : ∀ v, (∑ i, if valuationVector S (w i)≤v then g (v-valuationVector S (w i)) else 0) =
      if v∈P then sg*r v else 0 :=
    clippedRadial_to_Euler (fun i => valuationVector S (w i)) f P r hRad
  have hh : ∀ v, (∑ i, if valuationVector S (w i)≤v then
      g (v-valuationVector S (w i))-sg*e (v-valuationVector S (w i)) else 0)=0 := by
    intro v
    have H (i : J) : (if valuationVector S (w i)≤v then
      g (v-valuationVector S (w i))-sg*e (v-valuationVector S (w i)) else 0) =
        (if valuationVector S (w i)≤v then g (v-valuationVector S (w i)) else 0) -
        sg*(if valuationVector S (w i)≤v then e (v-valuationVector S (w i)) else 0) := by
      split_ifs <;> simp
    simp_rw [H,Finset.sum_sub_distrib,← Finset.mul_sum,hc,hE]
    split_ifs <;> simp
  have he := valuation_weight_kernel_injective w hw S hS hW (fun v => g v-sg*e v) hh
  intro v
  have H := sub_eq_zero.mp (he v)
  have hbound := clippedDifference_bound (Finset.univ : Finset S) f M hf (v+1)
  change |g v| ≤ _ at hbound
  rw [H,abs_mul,show |sg|=1 by simp [sg,abs_pow],one_mul,
    Finset.card_powerset,Finset.card_univ,Nat.cast_pow,Nat.cast_ofNat] at hbound
  exact hbound

#print axioms valuation_euler_bounded_of_radial_profile
end KiwiLean.P3a
