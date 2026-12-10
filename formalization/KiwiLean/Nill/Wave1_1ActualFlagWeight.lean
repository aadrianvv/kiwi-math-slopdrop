import KiwiLean.Nill.Wave1_1DualFlags
import KiwiLean.Nill.Wave1_1FlagTranspose

open Set
namespace KiwiLean.Wave1_1
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

noncomputable def primalFaceCovers (P : Set E) [Fintype (exposedFaceSet P)]
    (F : exposedFaceSet P) : Finset (exposedFaceSet P) :=
  open Classical in Finset.univ.filter (fun G => F ∈ dualFaceCovers P G)

noncomputable def actualFlagCount (P : Set E) [Fintype (exposedFaceSet P)]
    (F : exposedFaceSet P) : ℝ :=
  open Classical in upwardCount (primalFaceCovers P) ⟨P,IsExposed.refl _⟩ (dualFaceRank P F) F

omit [FiniteDimensional ℝ E] in
theorem actualFlagCount_nonneg (P : Set E) [Fintype (exposedFaceSet P)]
    (F : exposedFaceSet P) : 0 ≤ actualFlagCount P F := by
  classical
  apply upwardCount_nonneg

theorem actualFlagCount_zero_rank (P : Set E) [Fintype (exposedFaceSet P)]
    (F : exposedFaceSet P) (hr : dualFaceRank P F = 0) :
    actualFlagCount P F = 1 := by
  classical
  have he : (F : Set E) = P := by
    by_contra h
    have H := exposedFaceRank_strict F.property (IsExposed.refl P)
      (ssubset_iff_subset_ne.mpr ⟨F.property.subset,h⟩)
    unfold dualFaceRank at hr
    omega
  have hFt : F = ⟨P,IsExposed.refl _⟩ := Subtype.ext he
  simp [actualFlagCount,dualFaceRank,upwardCount,hFt]

theorem actualFlagCount_recurrence (P : Set E) [Fintype (exposedFaceSet P)]
    (F : exposedFaceSet P) (hr : 0 < dualFaceRank P F) :
    actualFlagCount P F = ∑ G ∈ dualFaceCovers P F, actualFlagCount P G := by
  classical
  let Q : exposedFaceSet P := ⟨P,IsExposed.refl _⟩
  obtain ⟨k,hk⟩ : ∃ k, dualFaceRank P F = k+1 := ⟨dualFaceRank P F-1,by omega⟩
  have hm (G : exposedFaceSet P) : F ∈ primalFaceCovers P G ↔ G ∈ dualFaceCovers P F := by
    simp [primalFaceCovers]
  unfold actualFlagCount
  rw [hk,upwardCount]
  simp only [hm,← Finset.sum_filter]
  have hC : Finset.univ.filter (· ∈ dualFaceCovers P F) = dualFaceCovers P F := by ext; simp
  rw [hC]
  apply Finset.sum_congr rfl
  intro G hG
  have hh := dualFaceCovers_step P hG
  rw [hk] at hh
  rw [show dualFaceRank P G = k by omega]

theorem actualDualToricCoeff_le_flag_count {S : Set E} (hS : S.Finite)
    [Fintype (exposedFaceSet (convexHull ℝ S))] (F : exposedFaceSet (convexHull ℝ S))
    (j : ℕ) :
    let N := exposedFaceRank (convexHull ℝ S)
    |actualDualToricCoeff (convexHull ℝ S) F j| ≤
      (1 + ((N : ℝ) + 1) * 2 ^ N * N) ^ (dualFaceRank (convexHull ℝ S) F) *
        actualFlagCount (convexHull ℝ S) F := by
  classical
  let P := convexHull ℝ S
  exact KiwiLean.Wave1_1Toric.toricCoeff_le_recursive_flags (dualFaceRank P) (dualFaceBelow P)
    (dualFaceCovers P) (actualFlagCount P) (exposedFaceRank P) (dualFaceRank_drop P)
    (fun _ _ h => by have H := dualFaceCovers_step P h; omega)
    (dualFaceCovers_extend hS) (fun _ => Nat.sub_le ..) (actualFlagCount_nonneg P)
    (fun G hr => by rw [actualFlagCount_zero_rank P G hr]) (actualFlagCount_recurrence P) F j

theorem actual_flag_weight_layer (P : Set E) [Fintype (exposedFaceSet P)]
    (v : exposedFaceSet P → ℝ) (k : ℕ) :
    (∑ F ∈ Finset.univ.filter (fun F => dualFaceRank P F = k), actualFlagCount P F * v F) =
      chainVolume (primalFaceCovers P) v k ⟨P,IsExposed.refl _⟩ := by
  classical
  let Q : exposedFaceSet P := ⟨P,IsExposed.refl _⟩
  have hQ : dualFaceRank P Q = 0 := Nat.sub_self _
  have hstep (x y : exposedFaceSet P) (h : y ∈ primalFaceCovers P x) :
      dualFaceRank P y = dualFaceRank P x + 1 := dualFaceCovers_step P (Finset.mem_filter.mp h).2 |>.symm
  rw [← flag_weight_transpose (primalFaceCovers P) v Q k,Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro F _
  by_cases h : dualFaceRank P F = k
  · simp [h,actualFlagCount,Q]
  · have H := upwardCount_supported (primalFaceCovers P) (dualFaceRank P) hstep Q k F (by simpa [hQ] using h)
    simp [h,H,Q]

#print axioms actualDualToricCoeff_le_flag_count
#print axioms actual_flag_weight_layer
end KiwiLean.Wave1_1
