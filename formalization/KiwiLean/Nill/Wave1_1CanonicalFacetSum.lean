import KiwiLean.Nill.Wave1_1FaceVolume
import KiwiLean.Nill.Wave1_1ActualFlagWeight

open Set MeasureTheory
namespace KiwiLean.Wave1_1
variable {E K : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [Finite K]

omit [FiniteDimensional ℝ E] in
theorem primalFaceCovers_iff {P : Set E} [Fintype (exposedFaceSet P)]
    (F G : exposedFaceSet P) :
    G ∈ primalFaceCovers P F ↔ (G : Set E) ⊂ (F : Set E) ∧
      exposedFaceRank (G : Set E)+1 = exposedFaceRank (F : Set E) := by
  classical
  simp [primalFaceCovers,dualFaceCovers,dualFaceBelow]

omit [FiniteDimensional ℝ E] in
theorem nonempty_of_positive_face_rank (G : Set E) (hr : 0 < exposedFaceRank G) : G.Nonempty := by
  by_contra! h
  simp [h,exposedFaceRank] at hr

theorem vol_cast {m n : ℕ} {count : ℕ → ℕ} (h : m = n)
    (M : StandardLatticeModel m count) : (h ▸ M : StandardLatticeModel n count).vol = M.vol := by
  cases h
  rfl

/-- Rewrite the geometric facet budget in exactly the face indexing and
normalization used by the toric flag sum. -/
theorem actualFaceVolume_facet_sum {S : Set E} (hS : S.Finite)
    [Fintype (exposedFaceSet (convexHull ℝ S))]
    (A : Module.Basis K ℝ E) (hA : S ⊆ Submodule.span ℤ (range A))
    (F : exposedFaceSet (convexHull ℝ S)) {d : ℕ}
    (hF : exposedFaceRank (F : Set E) = d+2)
    (T : StandardFaceChart A F (d+1)) (w : ℝ) (hw : 0 < w)
    (hwidth : ∀ l : (Fin (d+1) → ℝ) →ₗ[ℝ] ℝ,
      (∃ u : (Fin (d+1) → ℤ) →ₗ[ℤ] ℤ, Function.Surjective u ∧
        ∀ x : Fin (d+1) → ℤ, l (fun j => (x j:ℝ)) = (u x:ℝ)) →
      ∃ x ∈ convexHull ℝ (T.V : Set (Fin (d+1) → ℝ)),
        ∃ y ∈ convexHull ℝ (T.V : Set (Fin (d+1) → ℝ)), w ≤ l x-l y) :
    (∑ G ∈ primalFaceCovers (convexHull ℝ S) F, actualFaceVolume A hS hA G) ≤
      2*(d+1)*(d+2)/w * actualFaceVolume A hS hA F := by
  classical
  let P := convexHull ℝ S
  let C := primalFaceCovers P F
  obtain ⟨I,_,G,B,hI,hAll,hBound⟩ := ambient_chart_boundary T w hw hwidth
  let : Fintype S := hS.fintype
  let v : S → E := Subtype.val
  have hR : range v = S := Subtype.range_coe
  have hf (i : I) := (hAll (G i)).mpr ⟨i,rfl⟩
  let L (i : I) : exposedFaceSet P := ⟨G i,by
    have H := exposed_transitive_polytope v (hR.symm ▸ F.property) (hf i).1
    rwa [hR] at H⟩
  have hC (i : I) : L i ∈ C := by
    apply (primalFaceCovers_iff F (L i)).mpr
    have he : (L i : Set E) ≠ (F : Set E) := by
      intro he
      have hr := (hf i).2.2
      change G i = (F:Set E) at he
      rw [he,hF] at hr
      omega
    exact ⟨ssubset_iff_subset_ne.mpr ⟨(hf i).1.subset,he⟩,by rw [hF]; exact (hf i).2.2⟩
  let φ (i : I) : C := ⟨L i,hC i⟩
  have hin : Function.Injective φ := by
    intro i j H
    exact hI (congrArg (fun g : C => (g.val : Set E)) H)
  have hsur : Function.Surjective φ := by
    intro x
    obtain ⟨hx,hr⟩ := (primalFaceCovers_iff F x.val).mp x.property
    have hp : 0 < exposedFaceRank (x.val : Set E) := by omega
    have hG := (hAll (x.val : Set E)).mp
      ⟨x.val.property.mono F.property.subset (le_of_lt hx),
        nonempty_of_positive_face_rank _ hp,hr.trans hF⟩
    obtain ⟨i,hi⟩ := hG
    exact ⟨i,Subtype.ext (Subtype.ext hi)⟩
  let e := Equiv.ofBijective φ ⟨hin,hsur⟩
  have hV (i : I) : actualFaceVolume A hS hA (L i) = (B i).vol := by
    have hi : exposedFaceRank (L i : Set E)-1 = d := by
      have hh := (hf i).2.2
      change exposedFaceRank (G i)-1 = d
      omega
    exact (actualFaceVolume_eq_of_model A hS hA (L i) (hf i).2.1 (hi.symm ▸ B i)).trans
      (vol_cast hi.symm (B i))
  have hP : actualFaceVolume A hS hA F = T.model.vol := by
    have hdim : exposedFaceRank (F:Set E)-1 = d+1 := by omega
    exact (actualFaceVolume_eq_of_model A hS hA F (nonempty_of_positive_face_rank _ (by omega))
      (hdim.symm ▸ T.model)).trans (vol_cast hdim.symm T.model)
  have heq : (∑ x : C, actualFaceVolume A hS hA x.val) = ∑ i, (B i).vol :=
    (Fintype.sum_equiv e (fun i => (B i).vol)
      (fun x : C => actualFaceVolume A hS hA x.val) (fun i => (hV i).symm)).symm
  change (∑ g ∈ C, actualFaceVolume A hS hA g) ≤ _
  rw [← Finset.sum_attach,show C.attach = Finset.univ from by ext; simp,heq,hP]
  exact hBound

#print axioms actualFaceVolume_facet_sum
end KiwiLean.Wave1_1
