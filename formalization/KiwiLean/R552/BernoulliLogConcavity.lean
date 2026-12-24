import KiwiLean.R552.BernoulliMoments

/-! # Log-concavity of a finite Bernoulli coefficient law

Integer indices are extended by zeros outside the finite support.
Convolution by one nonnegative linear factor preserves log-concavity
and the interval support, by an exact three-term expansion.
-/

set_option autoImplicit false

open Set Finset Polynomial
open scoped BigOperators Classical
noncomputable section
namespace KiwiLean.R552

def integerCoeff (P : ℝ[X]) (k : ℤ) : ℝ :=
  if 0 ≤ k then P.coeff k.toNat else 0

@[simp] theorem integerCoeff_nat (P : ℝ[X]) (k : ℕ) : integerCoeff P k = P.coeff k := by
  simp [integerCoeff]

private theorem bernoulliPGF_cons (p : ℝ) (s : Multiset ℝ) :
    bernoulliPGF (p ::ₘ s) = (Polynomial.C (1-p)+Polynomial.C p*X)*bernoulliPGF s := by
  simp only [bernoulliPGF,Multiset.map_cons,Multiset.prod_cons]

theorem integerCoeff_linear_step (P : ℝ[X]) (p : ℝ) (j : ℤ) :
    integerCoeff ((Polynomial.C (1-p)+Polynomial.C p*X)*P) j =
      (1-p)*integerCoeff P j + p*integerCoeff P (j-1) := by
  by_cases hj : 0 ≤ j
  · lift j to ℕ using hj with k
    cases k with
    | zero =>
      norm_num [integerCoeff,add_mul,mul_assoc,coeff_add,coeff_C_mul]
    | succ k =>
      have hK : ((k+1:ℕ):ℤ)-1 = (k:ℤ) := by omega
      rw [hK]
      simp only [integerCoeff_nat,add_mul,mul_assoc,coeff_add,coeff_C_mul,coeff_X_mul]
  · have hJ : ¬ (0:ℤ) ≤ j-1 := by omega
    simp only [integerCoeff,hj,hJ,ite_false,mul_zero,add_zero]

theorem bernoulliCoeff_nonneg (s : Multiset ℝ) (hs : ∀ a ∈ s, 0 ≤ a ∧ a ≤ 1) (j : ℤ) :
    0 ≤ integerCoeff (bernoulliPGF s) j := by
  induction s using Multiset.induction_on generalizing j with
  | empty =>
    simp only [bernoulliPGF,Multiset.map_zero,Multiset.prod_zero,integerCoeff]
    split
    · rw [Polynomial.coeff_one]; split <;> norm_num
    · exact le_rfl
  | cons a t ih =>
    have ha := hs a (Multiset.mem_cons_self _ _)
    have hT (b : ℝ) (hb : b ∈ t) := hs b (Multiset.mem_cons_of_mem hb)
    rw [bernoulliPGF_cons,integerCoeff_linear_step]
    exact add_nonneg (mul_nonneg (sub_nonneg.mpr ha.2) (ih hT j))
      (mul_nonneg ha.1 (ih hT (j-1)))

theorem bernoulliCoeff_zero_of_outside (s : Multiset ℝ) {j : ℤ}
    (hj : j < 0 ∨ (s.card:ℤ) < j) : integerCoeff (bernoulliPGF s) j = 0 := by
  rcases hj with hj | hj
  · simp [integerCoeff,hj.not_ge]
  · have hJ : 0 ≤ j := by omega
    simp only [integerCoeff,hJ,ite_true]
    apply coeff_eq_zero_of_natDegree_lt
    have H := bernoulliPGF_degree_le s
    omega

theorem bernoulliCoeff_pos (s : Multiset ℝ) (hs : ∀ a ∈ s, 0 < a ∧ a < 1)
    {j : ℤ} (hj : 0 ≤ j) (hjU : j ≤ (s.card:ℤ)) :
    0 < integerCoeff (bernoulliPGF s) j := by
  induction s using Multiset.induction_on generalizing j with
  | empty =>
    have he : j = 0 := by simp at hjU; omega
    subst j
    simp [bernoulliPGF,integerCoeff]
  | cons a t ih =>
    have ha := hs a (Multiset.mem_cons_self _ _)
    have hT (b : ℝ) (hb : b ∈ t) := hs b (Multiset.mem_cons_of_mem hb)
    rw [bernoulliPGF_cons,integerCoeff_linear_step]
    by_cases h : j=0
    · subst j
      have hh := ih hT (j := 0) (by omega) (by omega)
      have hh' := bernoulliCoeff_nonneg t (fun b hb => ⟨(hT b hb).1.le,(hT b hb).2.le⟩) (0-1)
      exact add_pos_of_pos_of_nonneg (mul_pos (sub_pos.mpr ha.2) hh) (mul_nonneg ha.1.le hh')
    · have hp : 0 ≤ j-1 := by omega
      have hU : j-1 ≤ (t.card:ℤ) := by simp only [Multiset.card_cons,Nat.cast_add,Nat.cast_one] at hjU; omega
      have hh := ih hT hp hU
      have hh' := bernoulliCoeff_nonneg t (fun b hb => ⟨(hT b hb).1.le,(hT b hb).2.le⟩) j
      exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr ha.2.le) hh') (mul_pos ha.1 hh)

theorem bernoulliCoeff_logConcave (s : Multiset ℝ) (hs : ∀ a ∈ s, 0 < a ∧ a < 1) (j : ℤ) :
    integerCoeff (bernoulliPGF s) (j-1)*integerCoeff (bernoulliPGF s) (j+1) ≤
      (integerCoeff (bernoulliPGF s) j)^2 := by
  induction s using Multiset.induction_on generalizing j with
  | empty =>
    by_cases hj : j-1 = 0
    · have hn : (0:ℤ) < j+1 := by omega
      rw [bernoulliCoeff_zero_of_outside (0 : Multiset ℝ) (j := j+1)
        (Or.inr (by simpa only [Multiset.card_zero,Nat.cast_zero] using hn)),mul_zero]
      exact sq_nonneg _
    · have hn : j-1 < 0 ∨ (0:ℤ) < j-1 := by omega
      have hN : j-1 < 0 ∨ ((0:Multiset ℝ).card:ℤ) < j-1 := by simpa using hn
      rw [bernoulliCoeff_zero_of_outside _ hN,zero_mul]
      exact sq_nonneg _
  | cons a t ih =>
    let A (i : ℤ) := integerCoeff (bernoulliPGF t) i
    have ha := hs a (Multiset.mem_cons_self _ _)
    have ht (r : ℝ) (hr : r ∈ t) := hs r (Multiset.mem_cons_of_mem hr)
    have hn (i : ℤ) : 0 ≤ A i := bernoulliCoeff_nonneg t (fun r hr => ⟨(ht r hr).1.le,(ht r hr).2.le⟩) i
    have R : A (j-1)*A (j+1) ≤ (A j)^2 := ih ht j
    have L : A (j-2)*A j ≤ (A (j-1))^2 := by
      have H := ih ht (j-1)
      simpa only [show j-1-1=j-2 by omega,show j-1+1=j by omega,A] using H
    have C : A (j-2)*A (j+1) ≤ A (j-1)*A j := by
      by_cases hL : j-2 < 0
      · rw [show A (j-2)=0 from bernoulliCoeff_zero_of_outside t (Or.inl hL),zero_mul]
        exact mul_nonneg (hn _) (hn _)
      by_cases hR : (t.card:ℤ) < j+1
      · rw [show A (j+1)=0 from bernoulliCoeff_zero_of_outside t (Or.inr hR),mul_zero]
        exact mul_nonneg (hn _) (hn _)
      have hA₁ : 0 < A (j-1) := bernoulliCoeff_pos t ht (by omega) (by omega)
      have hA₂ : 0 < A j := bernoulliCoeff_pos t ht (by omega) (by omega)
      apply le_of_mul_le_mul_left _ (mul_pos hA₁ hA₂)
      have H := mul_le_mul L R (mul_nonneg (hn _) (hn _)) (sq_nonneg _)
      convert H using 1 <;> ring
    simp only [bernoulliPGF_cons,integerCoeff_linear_step,
      show j-1-1=j-2 by omega,show j+1-1=j by omega]
    change ((1-a)*A (j-1)+a*A (j-2))*((1-a)*A (j+1)+a*A j) ≤
      ((1-a)*A j+a*A (j-1))^2
    have HL := mul_le_mul_of_nonneg_left R (sq_nonneg (1-a))
    have HR := mul_le_mul_of_nonneg_left L (sq_nonneg a)
    have HC := mul_le_mul_of_nonneg_left C (mul_nonneg ha.1.le (sub_nonneg.mpr ha.2.le))
    nlinarith only [HL,HR,HC]

#print axioms bernoulliCoeff_logConcave

end KiwiLean.R552
