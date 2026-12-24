import SUnitFinitePatternCover
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.GroupTheory.Perm.Fin

namespace KiwiLean.P3a
open scoped BigOperators Classical

def crossPairWord {ν : Type*} (q : ℕ) (neg : ν≃ν) (p : Equiv.Perm (Fin q))
    (x : Fin q→ν) : Fin q⊕Fin q→ν :=
  Sum.elim x (fun j => neg (x (p.symm j)))

theorem crossPairWord_injective_right_distinct {ν : Type*} (q : ℕ) (neg : ν≃ν)
    (p r : Equiv.Perm (Fin q)) (x y : Fin q→ν)
    (hx : Function.Injective x) (h : crossPairWord q neg p x=crossPairWord q neg r y) :
    p=r ∧ x=y := by
  have he : x=y := funext fun i => congrFun h (Sum.inl i)
  subst y
  refine ⟨?_,rfl⟩
  have H : p.symm=r.symm := by
    apply Equiv.ext
    intro j
    exact hx (neg.injective (congrFun h (Sum.inr j)))
  simpa using congrArg Equiv.symm H

theorem crossPairWord_zero_sum {ν : Type*} (q : ℕ) (neg : ν≃ν) (f : ν→ℤ)
    (hf : ∀ i,f (neg i)=-f i) (p : Equiv.Perm (Fin q)) (x : Fin q→ν) :
    (∑ i,f (crossPairWord q neg p x i))=0 := by
  rw [Fintype.sum_sum_type]
  simp only [crossPairWord,Sum.elim_inl,Sum.elim_inr,hf,Finset.sum_neg_distrib]
  have H := Fintype.sum_equiv p.symm (fun j => f (x (p.symm j))) (fun j => f (x j)) (fun _ => rfl)
  rw [H,add_neg_cancel]

theorem crossPairWord_product {ν : Type*} (q : ℕ) (neg : ν≃ν) (a : ν→ℂ)
    (ha : ∀ i,a (neg i)=star (a i)) (p : Equiv.Perm (Fin q)) (x : Fin q→ν) :
    (∏ i,a (crossPairWord q neg p x i)) = ((∏ j,‖a (x j)‖^2 : ℝ):ℂ) := by
  rw [Fintype.prod_sum_type]
  simp only [crossPairWord,Sum.elim_inl,Sum.elim_inr,ha]
  have H := Fintype.prod_equiv p.symm (fun j => star (a (x (p.symm j)))) (fun j => star (a (x j))) (fun _ => rfl)
  rw [H,←Finset.prod_mul_distrib,Complex.ofReal_prod]
  apply Finset.prod_congr rfl
  intro j _
  change a (x j) * (starRingEnd ℂ) (a (x j)) = _
  rw [Complex.mul_conj,Complex.sq_norm]

open scoped Classical in
noncomputable def distinctLeftCrossPairs {ν : Type*} [Fintype ν] (q : ℕ) (neg : ν≃ν) :
    Finset (Fin q⊕Fin q→ν) :=
  (Finset.univ.product (Finset.univ.filter (fun x : Fin q→ν => Function.Injective x))).image
    (fun p : Equiv.Perm (Fin q)×(Fin q→ν) => crossPairWord q neg p.1 p.2)

theorem distinctLeftCrossPairs_total {ν : Type*} [Fintype ν]
    (q : ℕ) (neg : ν≃ν) (a : ν→ℂ) (ha : ∀ i,a (neg i)=star (a i)) :
    (∑ v∈distinctLeftCrossPairs q neg, (∏ i,a (v i)).re) =
      (Nat.factorial q:ℝ) * ∑ x∈Finset.univ.filter (fun x : Fin q→ν => Function.Injective x),∏ j,‖a (x j)‖^2 := by
  classical
  rw [distinctLeftCrossPairs,Finset.sum_image]
  · rw [Finset.product_eq_sprod,Finset.sum_product]
    simp only [crossPairWord_product q neg a ha,Complex.ofReal_re,Finset.sum_const,
      Finset.card_univ,Fintype.card_perm,Fintype.card_fin,nsmul_eq_mul]
  · intro p hp r hr he
    obtain ⟨h₁,h₂⟩ := crossPairWord_injective_right_distinct q neg p.1 r.1 p.2 r.2
      ((Finset.mem_filter.mp (Finset.mem_product.mp hp).2).2) he
    exact Prod.ext h₁ h₂

#print axioms distinctLeftCrossPairs_total
end KiwiLean.P3a
