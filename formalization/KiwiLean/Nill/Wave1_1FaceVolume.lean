import KiwiLean.Nill.Wave1_1AmbientBoundary
import KiwiLean.Nill.Wave1_1OrdinaryActual

open Set MeasureTheory
namespace KiwiLean.Wave1_1

variable {E K : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [Finite K]

theorem actual_face_standard_chart (A : Module.Basis K ℝ E) {S F : Set E}
    (hS : S.Finite) (hA : S ⊆ Submodule.span ℤ (range A))
    (hF : IsExposed ℝ (convexHull ℝ S) F) (hn : F.Nonempty) :
    Nonempty (StandardFaceChart A F (exposedFaceRank F - 1)) := by
  classical
  obtain ⟨T,hT,hTS,hTF⟩ := finite_generators_exposed_face hS hF hn
  let : Fintype T := hT.fintype
  have ht : T.Nonempty := by
    by_contra! h
    rw [h,convexHull_empty] at hTF
    exact not_nonempty_empty (hTF ▸ hn)
  let : Nonempty T := ht.to_subtype
  let v : T → E := Subtype.val
  have hR : range v = T := Subtype.range_coe
  have H := exists_standard_chart_for_hull A v (fun j => hA (hTS j.property))
  rw [hR,hTF] at H
  have hd : exposedFaceRank F - 1 = Module.finrank ℝ (vectorSpan ℝ T) := by
    rw [exposedFaceRank,ite_eq_left hn,Nat.add_sub_cancel,← hTF,
      ← direction_affineSpan,affineSpan_convexHull,direction_affineSpan]
  rwa [hd]

/-- Ambient normalization is given by the actual counting lattice of a
nonempty face. The empty face carries the Ehrhart numerator convention 1. -/
noncomputable def actualFaceVolume (A : Module.Basis K ℝ E) {S : Set E}
    (hS : S.Finite) (hA : S ⊆ Submodule.span ℤ (range A))
    (F : exposedFaceSet (convexHull ℝ S)) : ℝ :=
  open Classical in
  if h : (F : Set E).Nonempty then
    (Classical.choice (actual_face_standard_chart A hS hA F.property h)).model.vol
  else 1

theorem actualFaceVolume_eq_of_model (A : Module.Basis K ℝ E) {S : Set E}
    (hS : S.Finite) (hA : S ⊆ Submodule.span ℤ (range A))
    (F : exposedFaceSet (convexHull ℝ S)) (hn : (F : Set E).Nonempty)
    (B : StandardLatticeModel (exposedFaceRank (F:Set E)-1) (ambientCount A F)) :
    actualFaceVolume A hS hA F = B.vol := by
  classical
  rw [actualFaceVolume,dite_eq_left hn]
  exact StandardLatticeModel.vol_eq _ _

theorem actualFaceVolume_nonneg (A : Module.Basis K ℝ E) {S : Set E}
    (hS : S.Finite) (hA : S ⊆ Submodule.span ℤ (range A))
    (F : exposedFaceSet (convexHull ℝ S)) :
    0 ≤ actualFaceVolume A hS hA F := by
  classical
  unfold actualFaceVolume
  split
  · exact ENNReal.toReal_nonneg
  · exact zero_le_one

#print axioms actual_face_standard_chart
#print axioms actualFaceVolume_eq_of_model
end KiwiLean.Wave1_1
