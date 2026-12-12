import RayAffineResidueFloor
import RayParametricPolynomialSum

namespace KiwiLean.P3a
open scoped BigOperators Classical

def maxEndpointWinner {ι : Type*} [LinearOrder ι] (S : Finset ι) (f : ι→ℤ) (i : ι) : Prop :=
  i ∈ S ∧ ∀ j ∈ S, (if j < i then f j + 1 else f j) ≤ f i

theorem affine_max_endpoint_winner_unique {ι : Type*} [LinearOrder ι]
    (S : Finset ι) (hS : S.Nonempty) (f : ι→ℤ) :
    ∃! i, maxEndpointWinner S f i := by
  classical
  let m := (S.image f).max' (hS.image f)
  let T := S.filter (fun i => f i=m)
  have hT : T.Nonempty := by
    obtain ⟨i,hi,he⟩ := Finset.mem_image.mp (Finset.max'_mem (S.image f) (hS.image f))
    exact ⟨i,Finset.mem_filter.mpr ⟨hi,he⟩⟩
  let i := T.min' hT
  have hi := Finset.mem_filter.mp (Finset.min'_mem T hT)
  have H (j : ι) (hj : j∈S) : f j≤m :=
    Finset.le_max' (S.image f) _ (Finset.mem_image.mpr ⟨j,hj,rfl⟩)
  have hi' : maxEndpointWinner S f i := by
    refine ⟨hi.1,fun j hj => ?_⟩
    rw [hi.2]
    by_cases hji : j < i
    · rw [ite_eq_left hji]
      have hne : f j≠m := by
        intro he
        exact (not_le_of_gt hji) (Finset.min'_le T j (Finset.mem_filter.mpr ⟨hj,he⟩))
      have Hj := H j hj
      omega
    · rw [ite_eq_right hji]
      exact H j hj
  refine ⟨i,hi',?_⟩
  intro j hj
  rcases lt_trichotomy j i with h | h | h
  · have H₁ := hi'.2 j hj.1
    have H₂ := hj.2 i hi'.1
    rw [ite_eq_left h] at H₁
    rw [ite_eq_right (not_lt_of_ge h.le)] at H₂
    omega
  · exact h
  · have H₁ := hi'.2 j hj.1
    have H₂ := hj.2 i hi'.1
    rw [ite_eq_right (not_lt_of_ge h.le)] at H₁
    rw [ite_eq_left h] at H₂
    omega

theorem affine_max_endpoint_exact_sum {ι : Type*} [LinearOrder ι] (S : Finset ι)
    (hs : S.Nonempty) (f : ι→ℤ) (R : ℤ→ℚ) :
    (∑ i∈S,if maxEndpointWinner S f i then R (f i) else 0) =
      R ((S.image f).max' (hs.image f)) := by
  classical
  obtain ⟨i,hi,hu⟩ := affine_max_endpoint_winner_unique S hs f
  rw [Finset.sum_eq_single_of_mem i hi.1]
  · rw [ite_eq_left hi]
    congr 1
    apply le_antisymm
    · exact Finset.le_max' (S.image f) _ (Finset.mem_image.mpr ⟨i,hi.1,rfl⟩)
    · apply Finset.max'_le (S.image f) _ _
      intro z hz
      obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hz
      have h := hi.2 j hj
      split at h <;> omega
  · intro j _ hji
    exact ite_eq_right (fun hj => hji (hu j hj))

#print axioms affine_max_endpoint_exact_sum
end KiwiLean.P3a
