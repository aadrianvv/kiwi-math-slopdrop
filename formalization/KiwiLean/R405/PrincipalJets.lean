import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Calculus.DSlope
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Tactic

/-! # Finite principal parts without Riemann--Roch
Each analytic Taylor numerator has an explicit polynomial jet with analytic
remainder, allowing cancellation of all pole coefficients by ordinary finite
linear algebra. No general theorem about compact Riemann surfaces is imported. -/
namespace KiwiLean.R405
open Set Filter Function Topology
open scoped BigOperators

theorem finite_taylor_read (D : ℕ) {f : ℂ → ℂ} (hf : AnalyticAt ℂ f 0) :
    ∃ (a : Fin D → ℂ) (t : ℂ → ℂ), AnalyticAt ℂ t 0 ∧
      ∀ z, f z= (∑ k : Fin D, a k*z^(k:ℕ)) + z^D*t z := by
  induction D generalizing f with
  | zero => exact ⟨fun _ => 0,f,hf,by simp⟩
  | succ D ih =>
    obtain ⟨_,hp⟩ := hf
    obtain ⟨a,t,ht,H⟩ := ih hp.has_fpower_series_dslope_fslope.analyticAt
    refine ⟨Fin.cons (f 0) a,t,ht,?_⟩
    intro z
    have Hs := sub_smul_dslope f (0:ℂ) z
    simp only [sub_zero,smul_eq_mul] at Hs
    rw [H z] at Hs
    rw [Fin.sum_univ_succ]
    simp only [Fin.cons_zero,Fin.cons_succ,Fin.val_zero,Fin.val_succ,pow_zero,mul_one,pow_succ]
    have hsum : (∑ i : Fin D, a i*(z^(i:ℕ)*z))=(∑ i : Fin D, a i*z^(i:ℕ))*z := by
      rw [Finset.sum_mul]; apply Finset.sum_congr rfl; intro i _; ring
    rw [hsum]
    linear_combination Hs.symm

/-- At each of q possible poles we keep the D principal coefficients plus the
constant coefficient. If there are more columns than observations, one and the
same nonzero relation kills every coefficient simultaneously. -/
theorem finite_jet_kernel {I J : Type*} [Fintype I] [Fintype J]
    (M : I → J → ℂ) (hdim : Fintype.card J < Fintype.card I) :
    ∃ c : I → ℂ, (∃ i, c i ≠ 0) ∧ ∀ j, (∑ i, c i*M i j)=0 := by
  classical
  have hn : ¬ LinearIndependent ℂ M := by
    intro hi
    have h := hi.fintype_card_le_finrank
    rw [Module.finrank_fintype_fun_eq_card] at h
    omega
  rw [Fintype.linearIndependent_iff] at hn
  push Not at hn
  obtain ⟨c,hc,i,hi⟩ := hn
  refine ⟨c,⟨i,hi⟩,fun j => ?_⟩
  simpa only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Pi.zero_apply] using congrFun hc j

/-- Enough filtered monomials even with an ordinary-value constraint at every
pole. A fixed dummy marked point can be included among the q points. -/
theorem many_pole_monomials (q d : ℕ) :
    ∃ N : ℕ, q*(2*d*N+1) < (N+1)*(N+1) := by
  refine ⟨q*(2*d+1)+1,?_⟩
  nlinarith [Nat.zero_le (q^2*d), Nat.zero_le (q^2), Nat.zero_le (q*d)]

#print axioms finite_taylor_read
#print axioms finite_jet_kernel
end KiwiLean.R405
