module

public import KiwiLean.SpeyerP2bcSupport.P2bChartRestriction
public import KiwiLean.SpeyerP2bcSupport.P2bChartColorCounts

@[expose] public section
namespace KiwiLean.Speyer.Structure.Cells
open KiwiLean.Speyer.Structure.Penultimate KiwiLean.Speyer.Structure Matroid Set
open scoped Classical

theorem tropicalAllowed_iff_point {n : ℕ} (M : Matroid (Fin n)) (w₁ w₂ : Fin n→ℝ)
    (S X : Finset (Fin n)) :
    tropicalAllowed M w₁ w₂ S X ↔ X⊆S ∧
      ∃ p : Fin n→ℝ,∀ i∈S,i∈tropicalLabel M (if i∈X then w₁ else w₂) p := by
  constructor
  · rintro ⟨hX,p,hp⟩
    refine ⟨hX,p,?_⟩
    intro i hi
    by_cases h : i∈X
    · have H : (true,i)∈trueChoice S X := Finset.mem_union_left _
        (Finset.mem_image.mpr ⟨_,h,rfl⟩)
      simpa [h] using hp (true,i) H
    · have H : (false,i)∈trueChoice S X := Finset.mem_union_right _
        (Finset.mem_image.mpr ⟨_,Finset.mem_sdiff.mpr ⟨hi,h⟩,rfl⟩)
      simpa [h] using hp (false,i) H
  · rintro ⟨hX,p,hp⟩
    refine ⟨hX,p,?_⟩
    intro a ha
    rcases Finset.mem_union.mp ha with h|h
    · obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp h
      simpa [hi] using hp i (hX hi)
    · obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp h
      have hh := Finset.mem_sdiff.mp hi
      simpa [hh.2] using hp i hh.1

theorem tropicalAllowed_chart {m n : ℕ} (M : Matroid (Fin n)) (f : Fin m ↪ Fin n)
    (hg : range f=M.E) (w₁ w₂ : Fin n→ℝ) (S X : Finset (Fin m)) :
    tropicalAllowed (M.comap f) (w₁∘f) (w₂∘f) S X ↔
      tropicalAllowed M w₁ w₂ (S.map f) (X.map f) := by
  rw [tropicalAllowed_iff_point,tropicalAllowed_iff_point,Finset.map_subset_map]
  have F (i : Fin m) : f i∈X.map f ↔ i∈X := Finset.mem_map' f
  constructor
  · rintro ⟨hs,p,hp⟩
    obtain ⟨q,hq⟩ := chart_extend_scores f f.injective p
    refine ⟨hs,q,?_⟩
    intro j hj
    obtain ⟨i,hi,rfl⟩ := Finset.mem_map.mp hj
    have H := hp i hi
    rw [←hq] at H
    simp only [F]
    by_cases h : i∈X
    · rw [ite_eq_left h] at H ⊢
      exact (tropical_label_comap_chart M f hg q w₁ i).mp H
    · rw [ite_eq_right h] at H ⊢
      exact (tropical_label_comap_chart M f hg q w₂ i).mp H
  · rintro ⟨hs,q,hq⟩
    refine ⟨hs,q∘f,?_⟩
    intro i hi
    have H := hq (f i) ((Finset.mem_map' f).mpr hi)
    simp only [F] at H
    by_cases h : i∈X
    · rw [ite_eq_left h] at H ⊢
      exact (tropical_label_comap_chart M f hg q w₁ i).mpr H
    · rw [ite_eq_right h] at H ⊢
      exact (tropical_label_comap_chart M f hg q w₂ i).mpr H

theorem tropicalAllowed_project {n : ℕ} (M : Matroid (Fin n)) (w₁ w₂ : Fin n→ℝ)
    (S U X : Finset (Fin n)) (hU : (U : Set (Fin n))⊆M.E)
    (h : tropicalAllowed M w₁ w₂ S X) :
    tropicalAllowed (M ↾ (U : Set (Fin n))) w₁ w₂ (S∩U) (X∩U) := by
  rw [tropicalAllowed_iff_point] at h ⊢
  obtain ⟨hX,p,hp⟩ := h
  refine ⟨Finset.inter_subset_inter hX Subset.rfl,p,?_⟩
  intro i hi
  obtain ⟨his,hiu⟩ := Finset.mem_inter.mp hi
  have K : i∈X∩U ↔ i∈X := by simp [hiu]
  simp only [K]
  exact tropical_label_restrict M _ p hU hiu (hp i his)

#print axioms tropicalAllowed_chart
end KiwiLean.Speyer.Structure.Cells
