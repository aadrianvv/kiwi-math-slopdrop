import KiwiLean.Nill.Wave1_1FigureRank
import KiwiLean.Nill.Wave1_1FaceAtoms

open Set
namespace KiwiLean.Wave1_1

variable {E I : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [Fintype I]

def intervalAbove (P F : Set E) : Set (Set E) :=
  {G | IsExposed ℝ P G ∧ F ⊂ G}

/-- The Eulerian alternating-sum law in every proper face interval of
a finite bounded polytope. Bottom excluded, the weights subtract one
from the relative rank, so the sum is one. -/
theorem polytope_face_interval_euler (l : I → E →ₗ[ℝ] ℝ) (b : I → ℝ)
    (hbounded : ∃ R : ℝ, ∀ y ∈ halfspacePolytope l b, ‖y‖ ≤ R)
    {D F : Set E}
    (hD : IsExposed ℝ (halfspacePolytope l b) D)
    (hF : IsExposed ℝ D F) (hFD : F ⊂ D) :
    (∑ᶠ G : intervalAbove D F, sweepWeight (exposedFaceRank (G:Set E) - exposedFaceRank F - 1)) = 1 := by
  classical
  have hnD : D.Nonempty := by
    obtain ⟨x,hx,_⟩ := (Set.ssubset_iff_exists.mp hFD).2
    exact ⟨x,hx⟩
  obtain ⟨f,c,_,hDe⟩ := exposed_normal_form hD hnD
  obtain ⟨l',b',hP⟩ := section_Hrep l b f.toLinearMap c
  have hh : halfspacePolytope l' b' = D := hP.trans hDe.symm
  have hB : ∃ R : ℝ, ∀ y ∈ halfspacePolytope l' b', ‖y‖ ≤ R := by
    obtain ⟨R,hR⟩ := hbounded
    exact ⟨R,fun y hy => hR _ (hP ▸ hy).1⟩
  rw [← hh] at hF hFD ⊢
  let P := halfspacePolytope l' b'
  obtain hem | hn := F.eq_empty_or_nonempty
  · subst F
    rw [exposedFaceRank_empty]
    have hEq : intervalAbove P ∅ = nonemptyExposedFaces P := by
      ext G
      change (IsExposed ℝ P G ∧ ∅ ⊂ G) ↔ IsExposed ℝ P G ∧ G.Nonempty
      apply and_congr_right
      intro _
      exact ⟨fun H => by obtain ⟨x,hx,_⟩ := (Set.ssubset_iff_exists.mp H).2; exact ⟨x,hx⟩,
        fun ⟨x,hx⟩ => Set.ssubset_iff_exists.mpr ⟨empty_subset _,x,hx,notMem_empty _⟩⟩
    change (∑ᶠ G : intervalAbove P ∅, _) = 1
    rw [hEq]
    have He (G : nonemptyExposedFaces P) : exposedFaceRank (G : Set E) =
        Module.finrank ℝ (vectorSpan ℝ (G:Set E)) + 1 := by
      unfold exposedFaceRank
      rw [ite_eq_left G.property.2]
    simp_rw [He,Nat.sub_zero,Nat.add_sub_cancel]
    exact faceEulerSum_bounded_H_polytope _ l' b' hB (hh ▸ hnD) rfl
  · have hpEq : P = P ∩ {x | (0 : E →ₗ[ℝ] ℝ) x = 0} := by simp
    obtain ⟨x,hx,hEq⟩ := exposed_section_has_exact_active_point l' b' 0 0 (hpEq ▸ hF) hn
    rw [← hpEq] at hEq
    have hxP : x ∈ P := hF.subset hx
    have hne : activeFace l' b' P x ≠ P := by
      rw [← hEq]
      exact (Set.ssubset_iff_subset_ne.mp hFD).2
    have H := upper_face_interval_euler l' b' hxP hne
    change (∑ᶠ G : intervalAbove P F, _) = 1
    rw [hEq]
    change (∑ᶠ G : upperExposedFaces l' b' x, _) = 1
    have hDim (G : upperExposedFaces l' b' x) :
        exposedFaceRank (G : Set E) - exposedFaceRank (activeFace l' b' P x) - 1 =
          Module.finrank ℝ (vectorSpan ℝ (G:Set E)) -
            Module.finrank ℝ (vectorSpan ℝ (activeFace l' b' P x)) - 1 := by
      have ha : (activeFace l' b' P x).Nonempty := ⟨x,hxP,fun _ h => h⟩
      have hG := ha.mono (Set.ssubset_iff_subset_ne.mp G.property.2).1
      simp only [exposedFaceRank,ite_eq_left ha,ite_eq_left hG]
      omega
    simp_rw [hDim]
    exact H

#print axioms polytope_face_interval_euler
end KiwiLean.Wave1_1
