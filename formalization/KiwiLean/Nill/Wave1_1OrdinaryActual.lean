import KiwiLean.Nill.Wave1_1LocalConstant

open Set Polynomial
open scoped Pointwise PowerSeries Polynomial
namespace KiwiLean.Wave1_1
variable {E I K : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [Finite K]

/-- The canonical ordinary numerator is not merely a truncation: for an
actual nonempty lattice face it agrees exactly with the Ehrhart series. -/
theorem ordinaryNumerator_exact_of_face
    (A : Module.Basis K ℝ E) {S F : Set E} (hS : S.Finite)
    (hA : S ⊆ Submodule.span ℤ (range A)) (hF : IsExposed ℝ (convexHull ℝ S) F)
    (hn : F.Nonempty) :
    (ordinaryNumerator A F : ℝ⟦X⟧) =
      countSeries A F * (1-PowerSeries.X)^exposedFaceRank F := by
  classical
  obtain ⟨T,hT,hTS,hTF⟩ := finite_generators_exposed_face hS hF hn
  let : Fintype T := hT.fintype
  let N := Fintype.card T
  let e : Fin N ≃ T := (Fintype.equivFin T).symm
  let v (i : Fin N) : E := (e i).val
  have ht : T.Nonempty := by
    by_contra! h
    rw [h,convexHull_empty] at hTF
    exact not_nonempty_empty (hTF ▸ hn)
  have : Nonempty T := ht.to_subtype
  have : Nonempty (Fin N) := ⟨e.symm ⟨ht.choose,ht.choose_spec⟩⟩
  have hR : range v = T := by
    ext x
    exact ⟨by rintro ⟨i,rfl⟩; exact (e i).property,
      fun hx => ⟨e.symm ⟨x,hx⟩,by simp [v]⟩⟩
  obtain ⟨P,hP,hE⟩ := intrinsic_polytope_series_numerator v A
    (fun _ _ H => e.injective (Subtype.ext H)) (fun i => hA (hTS (e i).property))
  rw [hR,hTF] at hE
  unfold ordinaryNumerator
  have hdim : exposedFaceRank F = Module.finrank ℝ (vectorSpan ℝ T)+1 := by
    rw [exposedFaceRank,ite_eq_left hn,← hTF,← direction_affineSpan,
      affineSpan_convexHull,direction_affineSpan]
  rw [ite_eq_left hn,hdim,← hE]
  rw [hR] at hP
  ext j
  rw [Polynomial.coeff_coe,PowerSeries.coeff_trunc,Polynomial.coeff_coe]
  split
  · rfl
  rename_i H
  rw [coeff_eq_zero_of_natDegree_lt (by omega)]

#print axioms ordinaryNumerator_exact_of_face
end KiwiLean.Wave1_1
