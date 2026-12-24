module

public import KiwiLean.P26a.FaceReduction
public import KiwiLean.P26a.StarCochains

public section

/-!
# Polynomial ideals of stars in a common polynomial ring

We retain all vertices in the polynomial ring, including those outside
a star. A monomial survives on the star of s precisely when adjoining
its support to s still gives a face. This coefficient criterion is
equivalent to generation by the corresponding nonfaces.
-/

set_option autoImplicit false

namespace KiwiLean.P26a.FaceRing.Stars

open MvPolynomial

variable {V : Type*} [DecidableEq V] (Δ : Complex V) (F : Type*) [Field F]

@[expose] def ideal (Δ : Complex V) (F : Type*) [Field F] (s : Finset V) : Ideal (MvPolynomial V F) where
  carrier := {p | ∀ m : V →₀ ℕ, Δ.face (s ∪ m.support) → p.coeff m = 0}
  zero_mem' := fun _ _ => rfl
  add_mem' {p q} hp hq m hm := by change p.coeff m + q.coeff m = 0; rw [hp m hm, hq m hm, add_zero]
  smul_mem' a p hp m hm := by
    rw [smul_eq_mul, coeff_mul]
    apply Finset.sum_eq_zero
    intro x hx
    have eq := Finset.mem_antidiagonal.mp hx
    rw [← eq, Finsupp.support_add_eq_union] at hm
    rw [hp x.2 (Δ.down (Finset.union_subset_union_right
      Finset.subset_union_right) hm), mul_zero]

variable {Δ F}

theorem mem {s : Finset V} {p : MvPolynomial V F} : p ∈ ideal Δ F s ↔
    ∀ m : V →₀ ℕ, Δ.face (s ∪ m.support) → p.coeff m = 0 := Iff.rfl

theorem mono {s t : Finset V} (h : s ⊆ t) : ideal Δ F s ≤ ideal Δ F t :=
  fun _ hp m hm => hp m (Δ.down (Finset.union_subset_union h (Finset.Subset.refl _)) hm)

theorem mon_mem {s t : Finset V} (bad : ¬ Δ.face (s ∪ t)) : mon F t ∈ ideal Δ F s := by
  let e := Finsupp.indicator t fun _ _ => 1
  have supp : e.support = t := by
    ext x
    by_cases h : x ∈ t <;> simp [e, Finsupp.mem_support_iff, Finsupp.indicator, h]
  have eq : mon F t = monomial e 1 := by
    simpa [mon,e] using prod_X_pow (R := F) (fun _ : V => 1) t
  intro m hm
  have ne : e ≠ m := fun em => bad (by rwa [← em,supp] at hm)
  rw [eq, coeff_monomial, ite_eq_right ne]

theorem ideal_le {s : Finset V} {J : Ideal (MvPolynomial V F)}
    (h : ∀ t, ¬ Δ.face (s ∪ t) → mon F t ∈ J) : ideal Δ F s ≤ J := by
  intro p hp
  rw [p.as_sum]
  apply J.sum_mem
  intro m hm
  have bad : ¬ Δ.face (s ∪ m.support) := fun face => (mem_support_iff.mp hm) (hp m face)
  rw [monomial_eq, Finsupp.prod]
  apply J.mul_mem_left
  apply J.mem_of_dvd _ (h _ bad)
  apply Finset.prod_dvd_prod_of_dvd
  intro i hi
  exact dvd_pow_self _ (Finsupp.mem_support_iff.mp hi)

theorem ideal_empty : ideal Δ F ∅ = Δ.ideal F := by
  apply le_antisymm
  · apply ideal_le
    intro t bad
    rw [Finset.empty_union] at bad
    exact Ideal.subset_span ⟨t,bad,rfl⟩
  · apply Complex.ideal_le
    intro t ht
    exact mon_mem (by rw [Finset.empty_union]; exact ht.1)

theorem graded (s : Finset V) (p : MvPolynomial V F) (hp : p ∈ ideal Δ F s) (k : ℕ) :
    homogeneousComponent k p ∈ ideal Δ F s := by
  intro m hm
  simp [coeff_homogeneousComponent,hp m hm]

#print axioms ideal_empty
#print axioms graded

end KiwiLean.P26a.FaceRing.Stars
