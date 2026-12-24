import CyclotomicPrimeMass
import EulerRootMultiplicity

namespace KiwiLean.P3a
open Polynomial
open scoped BigOperators Classical

theorem cyclotomic_rootMultiplicity_at_primitive {n j : ℕ} (hj : 0<j)
    {z : ℂ} (hz : IsPrimitiveRoot z n) :
    (cyclotomic j ℂ).rootMultiplicity z = if n=j then 1 else 0 := by
  classical
  by_cases h : n=j
  · subst j
    rw [ite_eq_left rfl]
    have hn0 : (n:ℂ)≠0 := by exact_mod_cast hj.ne'
    let _ : NeZero (n:ℂ) := ⟨hn0⟩
    exact le_antisymm (rootMultiplicity_le_one_of_separable (separable_cyclotomic n ℂ) z)
      ((rootMultiplicity_pos (cyclotomic_ne_zero n ℂ)).mpr (hz.isRoot_cyclotomic hj))
  · rw [ite_eq_right h]
    apply rootMultiplicity_eq_zero
    intro he
    have H := (isRoot_cyclotomic_iff_charZero hj).mp he
    exact h (hz.eq_orderOf.trans H.eq_orderOf.symm)

theorem cyclotomic_product_rootMultiplicity_count (D : Multiset ℕ)
    (hD : ∀ j∈D,0<j) (n : ℕ) {z : ℂ} (hz : IsPrimitiveRoot z n) :
    (((D.map (fun j => cyclotomic j ℤ)).prod).map (algebraMap ℤ ℂ)).rootMultiplicity z =
      D.count n := by
  classical
  rw [Polynomial.map_multiset_prod,Multiset.map_map]
  have H (P : ℂ[X]) (hP : P∈D.map ((Polynomial.map (algebraMap ℤ ℂ)) ∘ (fun j => cyclotomic j ℤ))) :
      P≠0 := by
    obtain ⟨j,hj,rfl⟩ := Multiset.mem_map.mp hP
    simp [map_cyclotomic,cyclotomic_ne_zero]
  rw [rootMultiplicity_multiset _ H,Multiset.map_map]
  have he (j : ℕ) (hj : j∈D) :
      ((cyclotomic j ℤ).map (algebraMap ℤ ℂ)).rootMultiplicity z =
        (if n=j then 1 else 0) := by
    rw [map_cyclotomic,cyclotomic_rootMultiplicity_at_primitive (hD j hj) hz]
  change (D.map (fun j => ((cyclotomic j ℤ).map (algebraMap ℤ ℂ)).rootMultiplicity z)).sum = _
  rw [Multiset.map_congr rfl (fun j hj => he j hj)]
  clear he H
  induction D using Multiset.induction_on with
  | empty => simp
  | cons j D ih =>
    rw [Multiset.map_cons,Multiset.sum_cons,ih (fun t ht => hD t (Multiset.mem_cons_of_mem ht))]
    by_cases h : n=j
    · subst j
      simp [add_comm]
    · simp [h]

#print axioms cyclotomic_product_rootMultiplicity_count
end KiwiLean.P3a
