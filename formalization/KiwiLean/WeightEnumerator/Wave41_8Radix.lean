import KiwiLean.WeightEnumerator.Wave41_8Verifier
import Mathlib.Algebra.Polynomial.Eval.Degree

namespace KiwiLean.Wave41_8
open scoped BigOperators Classical
noncomputable section

def radix (n b : ℕ) (f : Fin n → ℕ) : ℕ := ∑ i,f i*b^i.val

theorem radix_succ (n b : ℕ) (f : Fin (n+1) → ℕ) :
    radix (n+1) b f=f 0+b*radix n b (fun i => f i.succ) := by
  unfold radix
  rw [Fin.sum_univ_succ,Finset.mul_sum]
  simp only [Fin.val_zero,pow_zero,mul_one,Fin.val_succ,pow_succ]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  ring

theorem radix_inj {b n : ℕ} (hb : 1<b) {f g : Fin n → ℕ}
    (hf : ∀ i,f i<b) (hg : ∀ i,g i<b) (he : radix n b f=radix n b g) : f=g := by
  induction n with
  | zero => funext i; exact Fin.elim0 i
  | succ n ih =>
    rw [radix_succ,radix_succ] at he
    have H := congrArg (·%b) he
    have H₀ : f 0=g 0 := by
      simpa only [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt (hf 0),Nat.mod_eq_of_lt (hg 0)] using H
    rw [H₀,Nat.add_left_cancel_iff] at he
    have H₁ := ih (fun i => hf i.succ) (fun i => hg i.succ) (Nat.eq_of_mul_eq_mul_left (by omega) he)
    funext j
    refine Fin.cases H₀ (fun i => congrFun H₁ i) j

theorem poly_eval_radix {n b : ℕ} (p : Polynomial ℕ) (hp : p.natDegree<n) :
    p.eval b=radix n b (fun i => p.coeff i.val) := by
  rw [Polynomial.eval_eq_sum_range' hp,radix]
  exact (Fin.sum_univ_eq_sum_range (fun i => p.coeff i*b^i) n).symm

theorem poly_eval_inj_of_digits {n b : ℕ} (hb : 1<b) {p q : Polynomial ℕ}
    (hp : p.natDegree<n) (hq : q.natDegree<n)
    (hpc : ∀ i<n,p.coeff i<b) (hqc : ∀ i<n,q.coeff i<b) :
    p.eval b=q.eval b ↔ p=q := by
  constructor
  · intro h
    rw [poly_eval_radix p hp,poly_eval_radix q hq] at h
    have E := radix_inj hb (fun i => hpc i i.isLt) (fun i => hqc i i.isLt) h
    ext j
    by_cases hj : j<n
    · exact congrFun E ⟨j,hj⟩
    · exact (Polynomial.coeff_eq_zero_of_natDegree_lt (by omega : p.natDegree<j)).trans
        (Polynomial.coeff_eq_zero_of_natDegree_lt (by omega : q.natDegree<j)).symm
  · exact congrArg (Polynomial.eval b)

#print axioms poly_eval_inj_of_digits
end
end KiwiLean.Wave41_8
