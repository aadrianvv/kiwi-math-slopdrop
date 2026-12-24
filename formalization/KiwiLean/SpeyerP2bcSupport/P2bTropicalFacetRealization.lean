module

public import KiwiLean.SpeyerP2bcSupport.P2bTropicalActivityMatch

@[expose] public section
namespace KiwiLean.Speyer.Structure.Penultimate
open KiwiLean.Speyer.Structure Matroid Set
open scoped Classical BigOperators

variable {E : Type} [Fintype E]

def twoTropicalLabels (M : Matroid E) (w₁ w₂ p : E→ℝ) : Set (Bool×E) :=
  {z | if z.1 then z.2∈tropicalLabel M w₁ p else z.2∈tropicalLabel M w₂ p}

theorem realized_basis_flag_eq_facet (M : Matroid E) (hNL : ∀ i∈M.E,M.IsNonloop i)
    (w₁ w₂ p : E→ℝ) (hgen : LinearIndependent ℚ (fun i=>w₁ i-w₂ i)) {B : Set E}
    (hB : (diagonalDilworth M hNL).IsBase B)
    (hI : tropicalLabel M w₁ p∩tropicalLabel M w₂ p=B)
    (hU : tropicalLabel M w₁ p∪tropicalLabel M w₂ p=M.E) :
    twoTropicalLabels M w₁ w₂ p=activityFacet M hNL (baseScore (fun i=>w₁ i-w₂ i)) B := by
  ext ⟨b,e⟩
  by_cases h : e∈M.E
  · have H : e∈tropicalLabel M w₁ p∪tropicalLabel M w₂ p := hU.symm ▸ h
    by_cases h' : e∈B
    · have hL : e∈tropicalLabel M w₁ p∩tropicalLabel M w₂ p := hI.symm ▸ h'
      cases b
      · simp [twoTropicalLabels,activityFacet,h,h',hL.2]
      · simp [twoTropicalLabels,activityFacet,h,h',hL.1]
    · have K := realized_basis_activity_color M hNL w₁ w₂ p hgen hB hI.symm.subset h h' H
      have N : ¬(e∈tropicalLabel M w₁ p ∧ e∈tropicalLabel M w₂ p) :=
        fun g=>h' (hI ▸ g)
      cases b
      · simp only [twoTropicalLabels,mem_ofPred_eq,Bool.false_eq_true,ite_false,activityFacet,h,h',
          false_or,true_and,false_iff]
        change _ ↔ ¬ _
        exact ⟨fun hy hx=>N ⟨K.mpr hx,hy⟩,fun hn=>H.resolve_left (fun hx=>hn (K.mp hx))⟩
      · simpa only [twoTropicalLabels,mem_ofPred_eq,ite_true,activityFacet,h,h',
          false_or,true_and,true_iff] using K
  · have h₁ : e∉tropicalLabel M w₁ p := fun g=>h g.1
    have h₂ : e∉tropicalLabel M w₂ p := fun g=>h g.1
    cases b <;> simp [twoTropicalLabels,activityFacet,h,h₁,h₂]

theorem activity_facet_tropical_exact (M : Matroid E) (hNL : ∀ i∈M.E,M.IsNonloop i)
    (w₁ w₂ : E→ℝ) (hgen : LinearIndependent ℚ (fun i=>w₁ i-w₂ i)) {B : Set E}
    (hB : (diagonalDilworth M hNL).IsBase B) :
    ∃ p, twoTropicalLabels M w₁ w₂ p=activityFacet M hNL (baseScore (fun i=>w₁ i-w₂ i)) B := by
  obtain ⟨q,hI,hU⟩ := diagonal_basis_tropical_full_support M hNL hB w₁ w₂ hgen
  exact ⟨q,realized_basis_flag_eq_facet M hNL w₁ w₂ q hgen hB hI hU⟩

theorem activity_face_tropical_exists (M : Matroid E) (hNL : ∀ i∈M.E,M.IsNonloop i)
    (w₁ w₂ : E→ℝ) (hgen : LinearIndependent ℚ (fun i=>w₁ i-w₂ i)) (F : Set (Bool×E))
    (hF : activityFace M hNL (baseScore (fun i=>w₁ i-w₂ i)) F) :
    ∃ p,F⊆twoTropicalLabels M w₁ w₂ p := by
  obtain ⟨B,hB,h⟩ := hF
  obtain ⟨p,hp⟩ := activity_facet_tropical_exact M hNL w₁ w₂ hgen hB
  exact ⟨p,hp.symm ▸ h⟩

#print axioms activity_facet_tropical_exact
end KiwiLean.Speyer.Structure.Penultimate
