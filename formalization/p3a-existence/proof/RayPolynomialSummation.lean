import RayResidueProgression
import Mathlib.NumberTheory.BernoulliPolynomials
import Mathlib.Algebra.Order.BigOperators.Group.LocallyFinite

namespace KiwiLean.P3a
open Polynomial
open scoped BigOperators

theorem sum_Ico_int_telescope {G : Type*} [AddCommGroup G]
    (F : ℤ→G) (a b : ℤ) (hab : a≤b) :
    (∑ k∈Finset.Ico a b,(F (k+1)-F k)) = F b - F a := by
  obtain ⟨n,hn⟩ : ∃ n : ℕ, b=a+n := ⟨(b-a).toNat,by omega⟩
  subst b
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.cast_succ,←add_assoc,←Finset.sum_Ico_add_eq_sum_Ico_add_one (by omega),ih (by omega)]
    abel

noncomputable def polyAntidiff {R : Type*} [CommRing R] [Algebra ℚ R]
    (P : R[X]) : R[X] :=
  ∑ j∈P.support,C (P.coeff j * algebraMap ℚ R (1/((j:ℚ)+1))) *
    (Polynomial.bernoulli (j+1)).map (algebraMap ℚ R)

theorem polyAntidiff_eval_difference {R : Type*} [CommRing R] [Algebra ℚ R]
    (P : R[X]) (k : ℤ) :
    (polyAntidiff P).eval ((k+1:ℤ):R)-(polyAntidiff P).eval (k:R)=P.eval (k:R) := by
  classical
  have H (j : ℕ) :
      ((Polynomial.bernoulli (j+1)).map (algebraMap ℚ R)).eval ((k+1:ℤ):R) -
        ((Polynomial.bernoulli (j+1)).map (algebraMap ℚ R)).eval (k:R)
      = algebraMap ℚ R ((j:ℚ)+1) * (k:R)^j := by
    have H := Polynomial.bernoulli_eval_one_add (j+1) (k:ℚ)
    have H' := congrArg (algebraMap ℚ R) H
    rw [map_add,map_mul,map_pow,Nat.cast_succ,Nat.add_sub_cancel] at H'
    have h₁ : ((Polynomial.bernoulli (j+1)).map (algebraMap ℚ R)).eval ((k+1:ℤ):R) =
        algebraMap ℚ R ((Polynomial.bernoulli (j+1)).eval (1+(k:ℚ))) := by
      rw [show (1+(k:ℚ))=((k+1:ℤ):ℚ) by push_cast; ring,eval_map]
      rw [← map_intCast (algebraMap ℚ R) (k+1),eval₂_at_apply]
    have h₂ : ((Polynomial.bernoulli (j+1)).map (algebraMap ℚ R)).eval (k:R) =
        algebraMap ℚ R ((Polynomial.bernoulli (j+1)).eval (k:ℚ)) := by
      rw [eval_map]
      simp
    rw [h₁,h₂,H']
    simp
  rw [polyAntidiff,eval_finsetSum,eval_finsetSum,←Finset.sum_sub_distrib]
  simp only [eval_mul,eval_C,←mul_sub,H]
  rw [eval_eq_sum]
  apply Finset.sum_congr rfl
  intro j hj
  have h : (j:ℚ)+1≠0 := by positivity
  calc
    _ = P.coeff j * (algebraMap ℚ R ((1/((j:ℚ)+1))*((j:ℚ)+1)) * (k:R)^j) := by
      rw [map_mul]
      ring
    _ = _ := by rw [div_mul_cancel₀ _ h,map_one,one_mul]

theorem polynomial_sum_int_interval {R : Type*} [CommRing R] [Algebra ℚ R]
    (P : R[X]) (a b : ℤ) (hab : a≤b+1) :
    (∑ k∈Finset.Icc a b,P.eval (k:R)) =
      (polyAntidiff P).eval ((b+1:ℤ):R)-(polyAntidiff P).eval (a:R) := by
  have h : Finset.Icc a b=Finset.Ico a (b+1) := by
    ext k
    simp only [Finset.mem_Icc,Finset.mem_Ico]
    omega
  rw [h]
  simpa only [polyAntidiff_eval_difference] using
    sum_Ico_int_telescope (fun k : ℤ => (polyAntidiff P).eval (k:R)) a (b+1) hab

#print axioms polynomial_sum_int_interval
end KiwiLean.P3a
