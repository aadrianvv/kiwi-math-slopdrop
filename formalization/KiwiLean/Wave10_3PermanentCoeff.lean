import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.LinearAlgebra.Matrix.Permanent
import Mathlib.Algebra.BigOperators.Ring.Finset

namespace KiwiLean.Wave10_3PermanentCoeff
open Finset MvPolynomial

variable {V R : Type*} [Fintype V] [DecidableEq V] [CommRing R]

noncomputable def exponents (f : V → V) : V →₀ ℕ := ∑ i, Finsupp.single (f i) 1

theorem exponents_apply (f : V → V) (j : V) :
    exponents f j = ((univ : Finset V).filter fun i => f i=j).card := by
  unfold exponents
  simp only [Finset.sum_apply',Finsupp.single_apply,Finset.card_filter,eq_comm]

theorem exponents_top_iff (f : V → V) : exponents f = exponents id ↔ Function.Bijective f := by
  constructor
  · intro h
    have H (j : V) : ((univ : Finset V).filter fun i => f i=j).card = 1 := by
      rw [← exponents_apply, h,exponents_apply]
      have ee : (univ.filter fun i : V => id i=j) = {j} := by ext i; simp
      rw [ee,card_singleton]
    constructor
    · intro a b hab
      obtain ⟨i,hi⟩ := card_eq_one.mp (H (f a))
      have ha : a ∈ (univ : Finset V).filter (fun k => f k = f a) := by simp
      have hb : b ∈ (univ : Finset V).filter (fun k => f k = f a) := by simp [hab.symm]
      rw [hi,mem_singleton] at ha hb
      exact ha.trans hb.symm
    · intro j
      obtain ⟨i,hi⟩ := card_pos.mp (by rw [H j]; decide)
      exact ⟨i,(mem_filter.mp hi).2⟩
  · intro h
    exact (Equiv.sum_comp (Equiv.ofBijective f h) (fun i => (Finsupp.single i 1 : V →₀ ℕ)))

noncomputable def columnForms (M : Matrix V V R) : MvPolynomial V R :=
  ∏ i : V, ∑ j : V, monomial (Finsupp.single j 1) (M j i)

/-- The top square-free coefficient of the product of column forms is
the permanent, over every commutative coefficient ring. -/
theorem top_coeff_eq_permanent (M : Matrix V V R) :
    (columnForms M).coeff (exponents (id : V→V)) = M.permanent := by
  classical
  unfold columnForms
  rw [Fintype.prod_sum]
  have E (f : V→V) : (∏ i : V, monomial (Finsupp.single (f i) 1) (M (f i) i) : MvPolynomial V R) =
      monomial (exponents f) (∏ i : V, M (f i) i) := (monomial_sum_prod _ _ _).symm
  simp_rw [E,coeff_sum,coeff_monomial]
  have h (f : V→V) : exponents f = exponents id ↔ Function.Bijective f := exponents_top_iff f
  simp_rw [h]
  rw [← sum_filter]
  rw [Finset.sum_subtype (p:=fun f : V→V => Function.Bijective f) _ (fun f => by simp) (fun f => ∏ i : V, M (f i) i)]
  unfold Matrix.permanent
  let e : {f : V→V // Function.Bijective f} ≃ Equiv.Perm V :=
    ⟨fun f => Equiv.ofBijective f.val f.property,fun p => ⟨p,p.bijective⟩,
      fun _ => Subtype.ext rfl,fun _ => Equiv.ext (fun _ => rfl)⟩
  exact Fintype.sum_equiv e _ _ fun _ => rfl

#print axioms top_coeff_eq_permanent
end KiwiLean.Wave10_3PermanentCoeff
