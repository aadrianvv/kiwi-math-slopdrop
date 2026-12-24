import RadialLineForcesTiling
import P3aPositiveWeightsAssembly

namespace KiwiLean.P3a

/-- Only the eventual recurrence is needed: exponent zero lets us fill
finitely many initial holes without changing eventual unique coverage. -/
theorem tiles_of_radial_eventual_unit (B : Finset ℕ) (hzero : 0 ∈ B)
    (g : ℕ → ℕ) (hg : g 0 = 0)
    (hfinal : ∃ N, ∀ j ≥ N, (∑ i ∈ B, g (j+1-i)) = 1) :
    TilesFiniteCyclic B := by
  classical
  obtain ⟨N,hN⟩ := hfinal
  let G (j : ℕ) := if 0 < j ∧ j ≤ N then max 1 (g j) else g j
  have H (j : ℕ) : g j ≤ G j := by
    unfold G
    split
    · exact le_max_right _ _
    · exact le_rfl
  apply tiles_of_radial_nat_profile B hzero G (by simp [G,hg])
  · intro j
    by_cases hj : N ≤ j
    · have h := Finset.sum_le_sum (s := B) (fun i _ => H (j+1-i))
      rw [hN j hj] at h
      exact h
    · have hz := Finset.single_le_sum (f := fun i => G (j+1-i))
        (fun i _ => Nat.zero_le _) hzero
      have hh : 1 ≤ G (j+1) := by
        unfold G
        rw [ite_eq_left ⟨by omega,by omega⟩]
        exact le_max_left _ _
      rw [Nat.sub_zero] at hz
      exact Nat.succ_le_iff.mp (hh.trans hz)
  · refine ⟨N+B.sup id,fun j hj => ?_⟩
    rw [Finset.sum_congr rfl (g := fun i => g (j+1-i))]
    · exact hN _ (by omega)
    · intro i hi
      have h := Finset.le_sup (f := id) hi
      change i ≤ B.sup id at h
      exact ite_eq_right (by omega)

theorem positive_weight_tiling_of_radial_eventual_unit {ι : Type*} [Fintype ι]
    (w k : ι → ℕ) {b : ℕ} (hb : 1 < b) (hw : ∀ i, w i = b ^ k i)
    (hzero : ∃ i, k i = 0)
    (g : ℕ → ℕ) (hg0 : g 0 = 0) (hg : ∃ N, ∀ n ≥ N, (∑ i, g (n-k i)) = 1) :
    IsPositiveWeightTiling w := by
  classical
  have hk := radial_nat_eventual_unit_forces_distinct k g hg
  let B := Finset.univ.image k
  have hB0 : 0 ∈ B := by
    obtain ⟨i,hi⟩ := hzero
    exact Finset.mem_image.mpr ⟨i,Finset.mem_univ _,hi⟩
  have ht := tiles_of_radial_eventual_unit B hB0 g hg0 (by
    obtain ⟨N,hN⟩ := hg
    refine ⟨N,fun j hj => ?_⟩
    unfold B
    rw [Finset.sum_image (fun x _ y _ h => hk h)]
    exact hN _ (by omega))
  exact isPositiveWeightTiling_of_index_map hb k hk hB0 ht hw

#print axioms positive_weight_tiling_of_radial_eventual_unit
end KiwiLean.P3a
