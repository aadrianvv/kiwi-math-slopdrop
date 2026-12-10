import KiwiLean.Nill.Wave1_1AllFacetBudgets

open Set
namespace KiwiLean.Wave1_1
variable {E K : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [Finite K]

/-- Every proper-face term receives an intrinsic-volume budget proportional
to the sum of the top facets. This includes the empty-face convention. -/
theorem actual_flag_volume_proper_sum {S : Set E} (hS : S.Finite)
    [Fintype (exposedFaceSet (convexHull ℝ S))]
    (A : Module.Basis K ℝ E) (hA : S ⊆ Submodule.span ℤ (range A))
    (N : ℕ) (hN : exposedFaceRank (convexHull ℝ S) ≤ N)
    (D : ℝ)
    (hTop : let P := convexHull ℝ S
      ∑ G ∈ primalFaceCovers P ⟨P,IsExposed.refl _⟩, actualFaceVolume A hS hA G ≤
        D * actualFaceVolume A hS hA ⟨P,IsExposed.refl _⟩) :
    let P := convexHull ℝ S
    ∑ F ∈ Finset.univ.filter (fun F => 0 < dualFaceRank P F),
        actualFlagCount P F * actualFaceVolume A hS hA F ≤
      (∑ k ∈ Finset.range N, (2*(N+1)*(N+2):ℝ)^k) *
        D * actualFaceVolume A hS hA ⟨P,IsExposed.refl _⟩ := by
  classical
  let P := convexHull ℝ S
  let Q : exposedFaceSet P := ⟨P,IsExposed.refl _⟩
  let C : ℝ := 2*(N+1)*(N+2)
  let v := actualFaceVolume A hS hA
  let U : Finset (exposedFaceSet P) := Finset.univ.filter (fun F => 0 < dualFaceRank P F)
  change (∑ F ∈ U, actualFlagCount P F * v F) ≤ (∑ k ∈ Finset.range N, C^k) * D * v Q
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have mem (F : exposedFaceSet P) (hF : F ∈ U) :
      dualFaceRank P F - 1 ∈ Finset.range N := by
    have hp : 0 < dualFaceRank P F := (Finset.mem_filter.mp hF).2
    have hle : dualFaceRank P F ≤ N := (Nat.sub_le ..).trans hN
    exact Finset.mem_range.mpr (by omega)
  rw [← Finset.sum_fiberwise_of_maps_to mem (fun F => actualFlagCount P F * v F)]
  rw [Finset.sum_mul,Finset.sum_mul]
  apply Finset.sum_le_sum
  intro k _
  have he : U.filter (fun F => dualFaceRank P F - 1 = k) =
      Finset.univ.filter (fun F => dualFaceRank P F = k+1) := by
    ext f
    simp only [U,Finset.mem_filter,Finset.mem_univ,true_and]
    omega
  rw [he,actual_flag_weight_layer]
  exact chainVolume_top_step (primalFaceCovers P) v C hC
    (actualFaceVolume_facet_uniform hS A hA N hN) k Q D hTop

#print axioms actual_flag_volume_proper_sum
end KiwiLean.Wave1_1
