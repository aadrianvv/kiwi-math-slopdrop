import KiwiLean.Nill.Wave1_1SweepFaces
import Mathlib.Algebra.BigOperators.Finprod

open Set
namespace KiwiLean.Wave1_1

variable {E I : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

noncomputable def faceEulerSum (P : Set E) : ℤ :=
  ∑ᶠ F : nonemptyExposedFaces P, sweepWeight (Module.finrank ℝ (vectorSpan ℝ (F:Set E)))

omit [FiniteDimensional ℝ E] in
theorem nonemptyExposedFaces_finite {S : Set E} (hS : S.Finite) :
    (nonemptyExposedFaces (convexHull ℝ S)).Finite := by
  apply (polytopeExposedFaces_finite hS).subset
  rintro F ⟨hF,hn⟩
  obtain ⟨f,b,hf,he⟩ := exposed_normal_form hF hn
  exact Or.inr ⟨f.toLinearMap,b,fun x hx => hf x (subset_convexHull ℝ _ hx),he⟩

omit [FiniteDimensional ℝ E] in
theorem section_nonempty_faces_finite [Fintype I]
    (l : I → E →ₗ[ℝ] ℝ) (b : I → ℝ)
    (hbounded : ∃ R : ℝ, ∀ y ∈ halfspacePolytope l b, ‖y‖ ≤ R)
    (f : E →ₗ[ℝ] ℝ) (c : ℝ) :
    (nonemptyExposedFaces (halfspacePolytope l b ∩ {x | f x = c})).Finite := by
  obtain ⟨C,hC,he⟩ := section_is_finite_hull l b f c hbounded
  rw [he]
  exact nonemptyExposedFaces_finite hC

theorem sum_over_finite_set {X : Type*} {S : Set X} (h : S.Finite) [Fintype S] (w : X → ℤ) :
    ∑ x ∈ h.toFinset, w x = ∑ x : S, w x.val := by
  classical
  refine Finset.sum_bij (fun a ha => (⟨a,h.mem_toFinset.mp ha⟩ : S))
    (fun _ _ => Finset.mem_univ _) (fun _ _ _ _ H => congrArg (fun b : S => b.val) H)
    (fun b _ => ⟨b.val,h.mem_toFinset.mpr b.property,rfl⟩) (fun _ _ => rfl)

omit [FiniteDimensional ℝ E] in
theorem faceEulerSum_eq_sum_toFinset {P : Set E} (h : (nonemptyExposedFaces P).Finite) :
    faceEulerSum P = ∑ F ∈ h.toFinset, sweepWeight (Module.finrank ℝ (vectorSpan ℝ F)) := by
  classical
  let : Fintype (nonemptyExposedFaces P) := h.fintype
  rw [faceEulerSum,finsum_eq_sum_of_fintype]
  exact (sum_over_finite_set h (fun F => sweepWeight (Module.finrank ℝ (vectorSpan ℝ F)))).symm

open Classical in
/-- Euler weight of the section written as a sum over its crossing ambient
faces. A positive-dimensional face contributes one dimension lower. -/
theorem faceEulerSum_section_eq_crossing [Fintype I]
    (l : I → E →ₗ[ℝ] ℝ) (b : I → ℝ)
    (hbounded : ∃ R : ℝ, ∀ y ∈ halfspacePolytope l b, ‖y‖ ≤ R)
    (hP : (nonemptyExposedFaces (halfspacePolytope l b)).Finite)
    (f : E →ₗ[ℝ] ℝ) (c : ℝ)
    (htrans : ∀ (F : Set E), F ∈ nonemptyExposedFaces (halfspacePolytope l b) →
      Module.finrank ℝ (vectorSpan ℝ F) ≠ 0 → ∃ y ∈ vectorSpan ℝ F, f y ≠ 0) :
    faceEulerSum (halfspacePolytope l b ∩ {x | f x = c}) =
      ∑ F ∈ hP.toFinset,
        (if F ∈ sectionCrossingFaces l b f c then
          sweepWeight (Module.finrank ℝ (vectorSpan ℝ F) - 1) else 0) := by
  classical
  let Q : Set E := halfspacePolytope l b ∩ {x | f x = c}
  let R := sectionCrossingFaces l b f c
  have hsub : R ⊆ nonemptyExposedFaces (halfspacePolytope l b) :=
    fun F hF => crossing_face_is_exposed l b f c ⟨F,hF⟩
  have hR : R.Finite := hP.subset hsub
  let : Fintype (nonemptyExposedFaces Q) := (section_nonempty_faces_finite l b hbounded f c).fintype
  let : Fintype R := hR.fintype
  let e := section_crossing_faces_equiv l b hbounded f c
  rw [faceEulerSum,finsum_eq_sum_of_fintype,← Fintype.sum_equiv e
    (fun F : R => sweepWeight (Module.finrank ℝ (vectorSpan ℝ (e F:Set E))))
    (fun F : nonemptyExposedFaces Q => sweepWeight (Module.finrank ℝ (vectorSpan ℝ (F:Set E))))
    (fun _ => rfl)]
  have he (F : R) : Module.finrank ℝ (vectorSpan ℝ (e F:Set E)) =
      Module.finrank ℝ (vectorSpan ℝ (F:Set E))-1 := by
    change Module.finrank ℝ (vectorSpan ℝ (section_crossing_faces_equiv l b hbounded f c F : Set E)) = _
    rw [section_crossing_faces_equiv_apply]
    exact crossing_face_rank l b f c F (htrans _ (hsub F.property))
  simp_rw [he]
  rw [← sum_over_finite_set hR (fun F => sweepWeight (Module.finrank ℝ (vectorSpan ℝ F) - 1)),← Finset.sum_filter]
  congr 1
  ext F
  simp only [Finite.mem_toFinset,Finset.mem_filter]
  exact ⟨fun h => ⟨hsub h,h⟩,And.right⟩

#print axioms faceEulerSum_section_eq_crossing
end KiwiLean.Wave1_1
