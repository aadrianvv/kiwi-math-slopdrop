module

public import KiwiLean.SpeyerP2aFullSupport.SpeyerRootChart

@[expose] public section

namespace KiwiLean.Speyer.Structure
open scoped BigOperators Classical
variable {V I : Type*} [AddCommGroup V] [Module ℝ V] [Fintype I]

def nonnegativeChart (e : V ≃ₗ[ℝ] (I → ℝ)) : ConvexCone ℝ V where
  carrier := {x | ∀ i, 0 ≤ e x i}
  smul_mem' := by
    intro c hc x hx i
    simpa only [map_smul, Pi.smul_apply, smul_eq_mul] using mul_nonneg hc.le (hx i)
  add_mem' := by
    intro x hx y hy i
    simpa only [map_add, Pi.add_apply] using add_nonneg (hx i) (hy i)

theorem generated_standardBasis [DecidableEq I] (e : V ≃ₗ[ℝ] (I → ℝ)) :
    generatedCone (Set.range (fun i : I => e.symm (Pi.single i (1 : ℝ)))) = nonnegativeChart e := by
  apply le_antisymm
  · apply ConvexCone.hull_min
    rintro x (rfl | ⟨i,rfl⟩) j
    · simp
    · rw [e.apply_symm_apply]
      by_cases h : j=i
      · simp [h]
      · simp [Pi.single_eq_of_ne h]
  · intro x hx
    let u : I → V := fun i => e.symm (Pi.single i (1 : ℝ))
    let S := Set.range u
    have hu (i : I) : e x i • u i ∈ generatedCone S := by
      rcases eq_or_lt_of_le (hx i) with hzero | hp
      · simpa only [← hzero,zero_smul] using zero_mem_generated S
      · exact (generatedCone S).smul_mem hp (mem_generated S ⟨i,rfl⟩)
    have hsum (A : Finset I) : ∑ i ∈ A, e x i • u i ∈ generatedCone S := by
      induction A using Finset.induction_on with
      | empty => simpa only [Finset.sum_empty] using zero_mem_generated S
      | insert i A hi ih =>
        rw [Finset.sum_insert hi]
        exact (generatedCone S).add_mem (hu i) ih
    have he : (∑ i : I, e x i • u i) = x := by
      apply e.injective
      ext j
      simp only [map_sum,map_smul,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,
        u,LinearEquiv.apply_symm_apply]
      rw [Finset.sum_eq_single_of_mem j (Finset.mem_univ _)]
      · simp
      · intro k _ h
        rw [Pi.single_eq_of_ne h.symm,mul_zero]
    simpa only [he] using hsum Finset.univ

variable {n : ℕ}

theorem order_root_nonnegative (s : FinOrder (n+1)) {i j : Fin (n+1)}
    (h : atPos s i ≤ atPos s j) :
    (rootVector i j : RealZeroSum n) ∈ nonnegativeChart (realPrefixChart s) := by
  intro k
  change 0 ≤ prefixCoord s (rootVector i j : ZeroSumVec n ℝ) k
  rw [prefixCoord_root]
  by_cases hj : atPos s j < k.val+1
  · have hi := lt_of_le_of_lt h hj
    simp [hi,hj]
  · by_cases hi : atPos s i < k.val+1 <;> simp [hi,hj]

theorem adjacent_generated (s : FinOrder (n+1)) :
    generatedCone (V:=RealZeroSum n) (Set.range (fun i : Fin n => (rootVector (s i.castSucc) (s i.succ) : RealZeroSum n))) =
      nonnegativeChart (realPrefixChart s) := by
  have H (i : Fin n) : (rootVector (s i.castSucc) (s i.succ) : RealZeroSum n) =
      (realPrefixChart s).symm (Pi.single i (1 : ℝ)) := by
    apply (realPrefixChart s).injective
    rw [LinearEquiv.apply_symm_apply]
    exact prefixChart_adjacent (K:=ℝ) s i
  simp only [H,generated_standardBasis]

theorem generated_eq_of_adjacent_and_nonnegative (s : FinOrder (n+1)) (W : Set (RealZeroSum n))
    (hW : ∀ w∈W, w ∈ nonnegativeChart (realPrefixChart s))
    (hA : ∀ i : Fin n, (rootVector (s i.castSucc) (s i.succ) : RealZeroSum n) ∈ W) :
    generatedCone W = nonnegativeChart (realPrefixChart s) := by
  apply le_antisymm
  · apply ConvexCone.hull_min
    rintro w (rfl | hw)
    · intro i
      simp
    · exact hW w hw
  · rw [← adjacent_generated s]
    apply generated_mono
    rintro x ⟨i,rfl⟩
    exact hA i

#print axioms generated_eq_of_adjacent_and_nonnegative
end KiwiLean.Speyer.Structure
