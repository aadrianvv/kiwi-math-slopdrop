module
public import KiwiLean.Wave14_4Links
@[expose] public section
namespace KiwiLean.Wave14_4
open Finset

/-- Membership in a cone whose apex occurs in none of the old facets. -/
theorem cone_mem_erase_iff {F : FacetFamily} {x : ℤ} {f : Facet}
    (h : ∀ g ∈ F, x ∉ g) :
    f ∈ coneFacets F x ↔ x ∈ f ∧ f.erase x ∈ F := by
  constructor
  · rintro hf
    obtain ⟨g,hg,rfl⟩ := mem_image.mp hf
    exact ⟨mem_insert_self .., by rwa [erase_insert (h g hg)]⟩
  · rintro ⟨hx,hg⟩
    exact mem_image.mpr ⟨_,hg,insert_erase hx⟩

/-- Check one signed label at a time by removing the chosen apex. -/
def signedCheck : ℕ → Facet → Bool
  | 0, f => decide (f = ∅)
  | k+1, f =>
    let x : ℤ := (1+k : ℕ)
    (decide (x ∈ f) && signedCheck k (f.erase x)) ||
      (decide (-x ∈ f) && signedCheck k (f.erase (-x)))

theorem signedCheck_iff (k : ℕ) (f : Facet) :
    signedCheck k f = true ↔ f ∈ signedFacets 1 k := by
  induction k generalizing f with
  | zero => simp [signedCheck, signedFacets]
  | succ k ih =>
    let x : ℤ := (1+k : ℕ)
    have fresh (g) (hg : g ∈ signedFacets 1 k) : x ∉ g ∧ -x ∉ g := by
      constructor <;> intro hx <;> have bound := signed_facet_label_bound hg hx <;> simp [x] at bound <;> omega
    simp only [signedCheck, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, ih,
      signedFacets, mem_union]
    rw [cone_mem_erase_iff (fun g hg => (fresh g hg).1),
      cone_mem_erase_iff (fun g hg => (fresh g hg).2)]
end KiwiLean.Wave14_4
