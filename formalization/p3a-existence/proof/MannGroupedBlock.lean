import MannDegreeObstruction
namespace KiwiLean.P3a
open Polynomial
open scoped BigOperators

noncomputable def groupedMonomialSum {K ι : Type*} [Field K]
    (T : Finset ι) (c : ι→K) (r : ι→ℕ) : K[X] :=
  ∑ i∈T, monomial (r i) (c i)

theorem groupedMonomialSum_coeff {K ι : Type*} [Field K]
    (T : Finset ι) (c : ι→K) (r : ι→ℕ) (j : ℕ) :
    (groupedMonomialSum T c r).coeff j = ∑ i∈T.filter (fun i => r i=j),c i := by
  classical
  rw [groupedMonomialSum,finsetSum_coeff,Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro i _
  rw [coeff_monomial]

theorem groupedMonomialSum_degree {K ι : Type*} [Field K]
    (T : Finset ι) (c : ι→K) (r : ι→ℕ) (d : ℕ) (hr : ∀ i∈T,r i≤d) :
    (groupedMonomialSum T c r).natDegree ≤ d := by
  classical
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro n hn
  rw [groupedMonomialSum_coeff]
  apply Finset.sum_eq_zero
  intro i hi
  obtain ⟨hit,hir⟩ := Finset.mem_filter.mp hi
  have H := hr i hit
  omega

/-- If every coefficient group of a minimal vanishing block vanishes,
the whole block belongs to a single residue class. -/
theorem minimal_block_grouped_zero_forces_equal {K L ι : Type*} [Field K] [Field L]
    [Algebra K L] (T : Finset ι) (c : ι→K) (r : ι→ℕ) (x : L)
    (hmin : ∀ V ⊂ T, V.Nonempty → (∑ i∈V,algebraMap K L (c i)*x^r i)≠0)
    (hG : groupedMonomialSum T c r=0) :
    ∀ i∈T,∀ j∈T,r i=r j := by
  classical
  intro i hi j hj
  let V := T.filter (fun k => r k=r i)
  have hiV : i∈V := Finset.mem_filter.mpr ⟨hi,rfl⟩
  have hVS : V⊆T := Finset.filter_subset _ _
  have hsum : (∑ k∈V,c k)=0 := by rw [←groupedMonomialSum_coeff T c r (r i),hG,coeff_zero]
  have hV : (∑ k∈V,algebraMap K L (c k)*x^r k)=0 := by
    have H (k : ι) (hk : k∈V) : r k=r i := (Finset.mem_filter.mp hk).2
    have HH : (∑ k∈V,algebraMap K L (c k)*x^r k) =
        ∑ k∈V,algebraMap K L (c k)*x^r i := Finset.sum_congr rfl (fun k hk => by rw [H k hk])
    rw [HH,←Finset.sum_mul,←map_sum,hsum,map_zero,zero_mul]
  have he : V=T := by
    by_contra hn
    exact hmin V (ssubset_of_subset_of_ne hVS hn) ⟨i,hiV⟩ hV
  exact ((Finset.mem_filter.mp (he.symm ▸ hj)).2).symm

theorem groupedMonomialSum_eval {K L ι : Type*} [Field K] [Field L]
    [Algebra K L] (T : Finset ι) (c : ι→K) (r : ι→ℕ) (x : L) :
    aeval x (groupedMonomialSum T c r) = ∑ i∈T, algebraMap K L (c i)*x^r i := by
  rw [groupedMonomialSum,map_sum]
  exact Finset.sum_congr rfl fun i _ => by rw [aeval_monomial]

#print axioms minimal_block_grouped_zero_forces_equal
end KiwiLean.P3a
