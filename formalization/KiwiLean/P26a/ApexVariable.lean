module

public import KiwiLean.P26a.GlobalRegular

public section

/-!
# The first parameter on a star

Isolate the greatest exponent of the apex variable among the nonzero
terms surviving on the star. Multiplication by a form with nonzero
apex coefficient gives a nonzero term one exponent higher.
-/

set_option autoImplicit false

namespace KiwiLean.P26a.FaceRing.Stars

open MvPolynomial

variable {V F : Type*} [DecidableEq V] [Fintype V] [Field F] {Δ : Complex V}
    {s : Finset V} {v : V} {x : V → F} {p : MvPolynomial V F}

theorem first_regular (hv : v ∈ s) (ne : x v ≠ 0)
    (zero : form x * p ∈ ideal Δ F s) : p ∈ ideal Δ F s := by
  classical
  by_contra hn
  rw [mem] at hn
  push Not at hn
  obtain ⟨m,hm,cm⟩ := hn
  let S := p.support.filter fun a => Δ.face (s ∪ a.support)
  have mem : m ∈ S := Finset.mem_filter.mpr ⟨mem_support_iff.mpr cm, hm⟩
  obtain ⟨a,ha,max⟩ := Finset.exists_max_image S (fun a => a v) ⟨m,mem⟩
  obtain ⟨nz,face⟩ := Finset.mem_filter.mp ha
  let b := a + Finsupp.single v 1
  have good : Δ.face (s ∪ b.support) := by
    apply Δ.down _ face
    rw [show b = _ from rfl, Finsupp.support_add_eq_union, Finsupp.support_single _ one_ne_zero]
    exact Finset.union_subset Finset.subset_union_left
      (Finset.union_subset Finset.subset_union_right (Finset.singleton_subset_iff.mpr
        (Finset.mem_union_left _ hv)))
  have eq := zero b good
  rw [form, Finset.sum_mul, coeff_sum, Finset.sum_eq_single v] at eq
  · rw [smul_mul_assoc, coeff_smul, show b = Finsupp.single v 1 + a from add_comm _ _, coeff_X_mul, smul_eq_mul] at eq
    exact (mul_ne_zero ne (mem_support_iff.mp nz)) eq
  · intro w _ nw
    rw [smul_mul_assoc, coeff_smul, coeff_X_mul']
    by_cases hw : w ∈ b.support
    · rw [ite_eq_left hw]
      let c := b - Finsupp.single w 1
      have sub : c.support ⊆ b.support := by
        intro i hi
        rw [Finsupp.mem_support_iff] at hi ⊢
        intro z
        apply hi
        simp [c,z]
      have cm : p.coeff c = 0 := by
        by_contra h
        have le := max c (Finset.mem_filter.mpr ⟨mem_support_iff.mpr h,
          Δ.down (Finset.union_subset_union_right sub) good⟩)
        simp [c,b,nw] at le
      exact (congrArg (fun z => x w • z) cm).trans (smul_zero _)
    · rw [ite_eq_right hw, smul_zero]
  · simp

#print axioms first_regular

end KiwiLean.P26a.FaceRing.Stars
