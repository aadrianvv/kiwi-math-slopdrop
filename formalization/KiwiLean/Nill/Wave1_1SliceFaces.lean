import KiwiLean.Nill.Wave1_1SweepHeight

open Set
namespace KiwiLean.Wave1_1

variable {E I : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [Fintype I]

def sectionCrossingFaces (l : I → E →ₗ[ℝ] ℝ) (b : I → ℝ)
    (f : E →ₗ[ℝ] ℝ) (c : ℝ) : Set (Set E) :=
  {F | ∃ x ∈ halfspacePolytope l b ∩ {x | f x = c}, F = activeFace l b (halfspacePolytope l b) x}

def nonemptyExposedFaces (D : Set E) : Set (Set E) :=
  {G | IsExposed ℝ D G ∧ G.Nonempty}

/-- Exposed faces of a hyperplane section correspond exactly to the
ambient faces having an exact active-set representative on that slice. -/
noncomputable def section_crossing_faces_equiv (l : I → E →ₗ[ℝ] ℝ) (b : I → ℝ)
    (hbounded : ∃ R : ℝ, ∀ y ∈ halfspacePolytope l b, ‖y‖ ≤ R)
    (f : E →ₗ[ℝ] ℝ) (c : ℝ) :
    sectionCrossingFaces l b f c ≃
      nonemptyExposedFaces (halfspacePolytope l b ∩ {x | f x = c}) := by
  classical
  let P := halfspacePolytope l b
  let Q : Set E := {x | f x = c}
  let D := P ∩ Q
  let φ (F : sectionCrossingFaces l b f c) : nonemptyExposedFaces D := by
    refine ⟨(F:Set E) ∩ Q,?_⟩
    obtain ⟨x,hx,hF⟩ := F.property
    have hx' : x ∈ activeFace l b D x := ⟨hx,fun _ h => h⟩
    change (F:Set E) = activeFace l b P x at hF
    rw [hF,← activeFace_section]
    exact ⟨activeFace_isExposed l b inter_subset_left x,⟨x,hx'⟩⟩
  have hφinj : Function.Injective φ := by
    intro F G H
    obtain ⟨x,hx,hF⟩ := F.property
    obtain ⟨y,hy,hG⟩ := G.property
    have HE := congrArg (fun W : nonemptyExposedFaces D => W.val) H
    change (F:Set E) ∩ Q = (G:Set E) ∩ Q at HE
    change (F:Set E) = activeFace l b P x at hF
    change (G:Set E) = activeFace l b P y at hG
    have Hx : x ∈ (F:Set E) ∩ Q :=
      ⟨hF ▸ (show x ∈ activeFace l b P x from ⟨hx.1,fun _ h => h⟩),hx.2⟩
    have Hy : y ∈ (G:Set E) ∩ Q :=
      ⟨hG ▸ (show y ∈ activeFace l b P y from ⟨hy.1,fun _ h => h⟩),hy.2⟩
    have hxy : x ∈ activeFace l b P y := hG ▸ (HE ▸ Hx).1
    have hyx : y ∈ activeFace l b P x := hF ▸ (HE ▸ Hy).1
    apply Subtype.ext
    rw [hF,hG]
    ext z
    exact ⟨fun ⟨hz,ht⟩ => ⟨hz,fun i hi => ht i (hxy.2 i hi)⟩,
      fun ⟨hz,ht⟩ => ⟨hz,fun i hi => ht i (hyx.2 i hi)⟩⟩
  have hφsurj : Function.Surjective φ := by
    intro G
    obtain ⟨x,hx,hE⟩ := exposed_section_active_representation l b hbounded f c
      (D := D) rfl G.property.1 G.property.2
    let F : sectionCrossingFaces l b f c := ⟨activeFace l b P x,⟨x,G.property.1.subset hx,rfl⟩⟩
    refine ⟨F,Subtype.ext ?_⟩
    change activeFace l b P x ∩ Q = (G:Set E)
    rw [← activeFace_section,hE]
    rfl
  exact Equiv.ofBijective φ ⟨hφinj,hφsurj⟩

theorem section_crossing_faces_equiv_apply (l : I → E →ₗ[ℝ] ℝ) (b : I → ℝ)
    (hbounded : ∃ R : ℝ, ∀ y ∈ halfspacePolytope l b, ‖y‖ ≤ R)
    (f : E →ₗ[ℝ] ℝ) (c : ℝ) (F : sectionCrossingFaces l b f c) :
    (section_crossing_faces_equiv l b hbounded f c F : Set E) =
      (F : Set E) ∩ {x | f x = c} := rfl

#print axioms section_crossing_faces_equiv
end KiwiLean.Wave1_1
