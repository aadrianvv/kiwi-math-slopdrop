import KiwiLean.Nill.Wave1_1CanonicalFacetSum
import KiwiLean.Nill.Wave1_1ZeroModel

open Set MeasureTheory
namespace KiwiLean.Wave1_1
variable {E K : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [Finite K]

set_option maxHeartbeats 1500000 in
theorem actualFaceVolume_facet_uniform {S : Set E} (hS : S.Finite)
    [Fintype (exposedFaceSet (convexHull ℝ S))]
    (A : Module.Basis K ℝ E) (hA : S ⊆ Submodule.span ℤ (range A))
    (N : ℕ) (hN : exposedFaceRank (convexHull ℝ S) ≤ N)
    (F : exposedFaceSet (convexHull ℝ S)) :
    (∑ G ∈ primalFaceCovers (convexHull ℝ S) F, actualFaceVolume A hS hA G) ≤
      (2*(N+1)*(N+2):ℝ) * actualFaceVolume A hS hA F := by
  classical
  let P := convexHull ℝ S
  rcases Nat.eq_zero_or_pos (exposedFaceRank (F : Set E)) with h0 | h0
  · have he : primalFaceCovers P F = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro G hG
      have hh := ((primalFaceCovers_iff F G).mp hG).2
      omega
    rw [he,Finset.sum_empty]
    exact mul_nonneg (by positivity) (actualFaceVolume_nonneg A hS hA F)
  · obtain ⟨T⟩ := actual_face_standard_chart A hS hA F.property
      (nonempty_of_positive_face_rank _ h0)
    by_cases h1 : exposedFaceRank (F : Set E) = 1
    · let Z : exposedFaceSet P := ⟨∅,by intro h; exact (not_nonempty_empty h).elim⟩
      have hC : primalFaceCovers P F ⊆ {Z} := by
        intro G hG
        have hr := ((primalFaceCovers_iff F G).mp hG).2
        have he : (G : Set E) = ∅ := by
          by_contra hn
          have hn' := Set.nonempty_iff_ne_empty.mpr hn
          rw [h1,exposedFaceRank,ite_eq_left hn'] at hr
          omega
        exact Finset.mem_singleton.mpr (Subtype.ext he)
      have hV : actualFaceVolume A hS hA F = 1 := by
        have hz : exposedFaceRank (F : Set E)-1 = 0 := by omega
        have hm : T.model.vol = 1 := by
          let model0 : StandardLatticeModel 0 (ambientCount A (F : Set E)) :=
            hz ▸ T.model
          have he0 : model0.vol = T.model.vol := vol_cast (count := ambientCount A (F : Set E)) hz T.model
          rw [← he0]
          exact zero_dimensional_model_volume model0
        exact (actualFaceVolume_eq_of_model A hS hA F (nonempty_of_positive_face_rank _ h0) T.model).trans hm
      have hZ : actualFaceVolume A hS hA Z = 1 := by
        unfold actualFaceVolume
        rw [dite_eq_right (show ¬(∅ : Set E).Nonempty from not_nonempty_empty)]
      have H := Finset.sum_le_sum_of_subset_of_nonneg hC
        (fun x _ _ => actualFaceVolume_nonneg A hS hA x)
      rw [Finset.sum_singleton,hZ] at H
      rw [hV,mul_one]
      exact H.trans (by nlinarith [show 0 ≤ (N:ℝ) by positivity])
    · let d := exposedFaceRank (F : Set E)-2
      have hd : exposedFaceRank (F : Set E) = d+2 := by dsimp [d]; omega
      have hd' : exposedFaceRank (F : Set E)-1 = d+1 := by omega
      let U : StandardFaceChart A F (d+1) := hd' ▸ T
      let v : U.V → Fin (d+1) → ℝ := Subtype.val
      let : Nonempty U.V := U.nonempty.to_subtype
      have he : range v = U.V := Subtype.range_coe
      have hWidth := standard_lattice_unit_width v
        (fun j => U.verticesIntegral j.val j.property) (he ▸ U.fullSpan)
      have H := actualFaceVolume_facet_sum hS A hA F hd U 1 zero_lt_one
        (by simpa only [he] using hWidth)
      rw [div_one] at H
      apply H.trans
      apply mul_le_mul_of_nonneg_right _ (actualFaceVolume_nonneg A hS hA F)
      have hh := (exposedFaceRank_le_top F.property).trans hN
      have hdn : (d:ℝ) ≤ N := by exact_mod_cast (show d ≤ N by omega)
      calc
        _ ≤ 2*((N:ℝ)+1)*((d:ℝ)+2) := mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (by linarith) (by norm_num)) (by positivity)
        _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith) (by positivity)

#print axioms actualFaceVolume_facet_uniform
end KiwiLean.Wave1_1
