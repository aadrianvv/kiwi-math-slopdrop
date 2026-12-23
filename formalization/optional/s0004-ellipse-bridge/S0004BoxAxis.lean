import KiwiLean.S0004.SubsetVolume
import AFEquality.Extrusion

/-! True projection-volume recurrences for Minkowski addition of a coordinate
segment. The extrusion theorem used below is by Julius Chandler (XTT), from
AFEquality at 35a6b97569f3ea5f1fc1ce87af6aec5d96c257f5 (Apache-2.0).
This bridge is written in the campaign's source port to keep dependencies explicit. -/
namespace KiwiLean.S0004
open Set MeasureTheory AFEquality
open scoped Pointwise NNReal BigOperators
variable {ι : Type*} [Fintype ι] [DecidableEq ι] {n : ℕ}

noncomputable def axisMap (i : ι) : ℝ →ₗ[ℝ] (ι → ℝ) :=
  LinearMap.toSpanSingleton ℝ _ (Pi.single i (1 : ℝ))

omit [Fintype ι] in
@[simp] lemma axisMap_apply (i : ι) (r : ℝ) (j : ι) : axisMap i r j = if j=i then r else 0 := by
  change r * (Pi.single i (1 : ℝ) : ι → ℝ) j = _
  rw [Pi.single_apply]
  split <;> simp

noncomputable def coordinateSegment (i : ι) (r : ℝ≥0) : ConvexBody (ι → ℝ) :=
  ⟨axisMap i '' Icc 0 (r:ℝ),(convex_Icc ..).linear_image _,
    isCompact_Icc.image (axisMap i).continuous_of_finiteDimensional,
    (nonempty_Icc.mpr r.2).image _⟩

noncomputable def coordBody (e : Fin n → ι) (K : ConvexBody (ι → ℝ)) : Body n := by
  let E := (WithLp.linearEquiv 2 ℝ (Fin n → ℝ)).symm.toLinearMap.comp (restrictMap e)
  exact ⟨E '' (K : Set _),K.convex.linear_image _,K.isCompact.image E.continuous_of_finiteDimensional,
    K.nonempty.image _⟩

omit [DecidableEq ι] in
lemma bodyVolume_coordBody (e : Fin n → ι) (K : ConvexBody (ι → ℝ)) :
    bodyVolume (coordBody e K) = volume.real (restrictMap e '' (K : Set _)) := by
  let E := MeasurableEquiv.toLp 2 (Fin n → ℝ)
  have he : MeasurePreserving E volume volume := PiLp.volume_preserving_toLp _
  change (volume ((fun y => E (restrictMap e y)) '' (K : Set _))).toReal = _
  rw [← Set.image_image,E.image_eq_preimage_symm,he.symm.measure_preimage_equiv]
  rfl

omit [DecidableEq ι] in
lemma coordBody_add (e : Fin n → ι) (K L : ConvexBody (ι → ℝ)) :
    coordBody e (K+L) = coordBody e K + coordBody e L := by
  apply SetLike.coe_injective
  rw [ConvexBody.coe_add]
  exact Set.image_add (((WithLp.linearEquiv 2 ℝ (Fin n → ℝ)).symm.toLinearMap.comp (restrictMap e)))

omit [DecidableEq ι] in
lemma project_coordBody_cons (i : ι) (e : Fin n → ι) (K : ConvexBody (ι → ℝ)) :
    Extrusion.project 0 (coordBody (Fin.cons i e) K) = coordBody e K := by
  apply SetLike.coe_injective
  change Extrusion.dropCoordinate 0 '' ((fun y => WithLp.toLp 2 (restrictMap (Fin.cons i e) y)) '' (K : Set _)) = _
  rw [Set.image_image]
  rfl

lemma coordBody_cons_segment (i : ι) (e : Fin n → ι) (he : ∀ j, e j ≠ i) (r : ℝ≥0) :
    coordBody (Fin.cons i e) (coordinateSegment i r) = Extrusion.axisSegment 0 r := by
  apply SetLike.coe_injective
  change (fun y => WithLp.toLp 2 (restrictMap (Fin.cons i e) y)) '' (axisMap i '' Icc 0 (r:ℝ)) = _
  rw [Set.image_image]
  change (fun t => WithLp.toLp 2 (restrictMap (Fin.cons i e) (axisMap i t))) '' Icc 0 (r:ℝ) =
    (fun t => t • PiLp.single 2 0 (1:ℝ)) '' Icc 0 (r:ℝ)
  have hh (t : ℝ) : WithLp.toLp 2 (restrictMap (Fin.cons i e) (axisMap i t)) =
      t • PiLp.single 2 0 (1:ℝ) := by
    ext j
    refine Fin.cases ?_ (fun j => ?_) j
    · change axisMap i t i = t * (PiLp.single 2 0 (1:ℝ) : Space (n+1)) 0
      rw [PiLp.single_eq_same,mul_one,axisMap_apply,ite_eq_left rfl]
    · change axisMap i t (e j) = t * (PiLp.single 2 0 (1:ℝ) : Space (n+1)) j.succ
      rw [PiLp.single_eq_of_ne (p:=2) (Fin.succ_ne_zero j),mul_zero,axisMap_apply,ite_eq_right (he j)]
  simp only [hh]

lemma projectionMass_segment_insert (K : ConvexBody (ι → ℝ)) (s : Finset ι) (i : ι)
    (hi : i∉s) (r : ℝ≥0) :
    projectionMass (↑(K+coordinateSegment i r)) (insert i s) =
      projectionMass (K : Set _) (insert i s) + r * projectionMass (K : Set _) s := by
  let e := s.equivFin.symm
  let e' := insertEnumeration s i hi e
  let f (j : Fin s.card) := (e j).val
  have he' : (fun j => (e' j).val) = Fin.cons i f := by
    funext j
    exact Fin.cases rfl (fun _ => rfl) j
  have hf (j : Fin s.card) : f j ≠ i := fun h => hi (h ▸ (e j).property)
  rw [← projectionMass_enum (insert i s) e',← projectionMass_enum (insert i s) e',
    ← projectionMass_enum s e,he']
  rw [← bodyVolume_coordBody,← bodyVolume_coordBody,← bodyVolume_coordBody,coordBody_add,
    coordBody_cons_segment i f hf,Extrusion.bodyVolume_add_axisSegment,project_coordBody_cons]

omit [Fintype ι] in
lemma projectionMass_segment_outside (K : ConvexBody (ι → ℝ)) (s : Finset ι) (i : ι)
    (hi : i∉s) (r : ℝ≥0) :
    projectionMass (↑(K+coordinateSegment i r)) s = projectionMass (K : Set _) s := by
  let P := restrictMap (Subtype.val : s → ι)
  have h0 : P '' (coordinateSegment i r : Set _) = {0} := by
    change P '' (axisMap i '' Icc 0 (r:ℝ)) = {0}
    rw [Set.image_image]
    have hp (t : ℝ) : P (axisMap i t) = 0 := by
      funext j
      change axisMap i t j.val = 0
      have hji : j.val ≠ i := fun h => hi (h ▸ j.property)
      rw [axisMap_apply,ite_eq_right hji]
    simp [hp]
  change volume.real (P '' ((K+coordinateSegment i r : ConvexBody (ι → ℝ)) : Set _)) = _
  rw [ConvexBody.coe_add,Set.image_add,h0,Set.add_singleton]
  simp [projectionMass,P]

#print axioms projectionMass_segment_insert
#print axioms projectionMass_segment_outside
end KiwiLean.S0004
