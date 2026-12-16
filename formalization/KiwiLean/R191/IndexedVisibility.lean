import KiwiLean.R191.FaceSupports
import KiwiLean.R191.FacetOrientation

/-!
# R191 §4–5: visible facet supports and sample indices

Mapping indexed d-sets to their sampled point sets covers every geometric
visible facet support. We choose one index per point for surjectivity, so
the combinatorial comparison itself does not require distinct samples.
-/

set_option autoImplicit false
open Finset Module
open scoped Classical

namespace KiwiLean.R191

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {n : ℕ}

noncomputable def visibleIndexSets (x : E) (y : Fin n → E) : Finset (Finset (Fin n)) :=
  (univ.powersetCard (finrank ℝ E)).filter fun I => I.image y ∈ visibleSupports (univ.image y) x

theorem mem_visibleIndexSets {x : E} {y : Fin n → E} {I : Finset (Fin n)} :
    I ∈ visibleIndexSets x y ↔
      I.card = finrank ℝ E ∧ I.image y ∈ visibleSupports (univ.image y) x := by
  simp [visibleIndexSets, mem_powersetCard]

theorem card_visibleSupports_le (x : E) (y : Fin n → E) :
    (visibleSupports (univ.image y) x).card ≤ (visibleIndexSets x y).card := by
  refine card_le_card_of_surjOn (fun I : Finset (Fin n) => I.image y) ?_
  intro F hF
  obtain ⟨⟨hs,hsize⟩,_⟩ := mem_visibleSupports.mp hF
  have hi (z : F) : ∃ i, y i = z.val := by
    obtain ⟨i,_,he⟩ := mem_image.mp (hs z.property)
    exact ⟨i,he⟩
  choose i he using hi
  have hinj : Function.Injective i := by
    intro a b hab
    exact Subtype.ext (by rw [← he a, ← he b, hab])
  have him : (univ.image i).image y = F := by
    ext z
    constructor
    · intro hz
      obtain ⟨k,hk,rfl⟩ := mem_image.mp hz
      obtain ⟨a,_,rfl⟩ := mem_image.mp hk
      rw [he]
      exact a.property
    · intro hz
      let a : F := ⟨z,hz⟩
      exact mem_image.mpr ⟨i a,mem_image.mpr ⟨a,mem_univ _,rfl⟩,he a⟩
  refine ⟨univ.image i,mem_visibleIndexSets.mpr ⟨?_,by rw [him]; exact hF⟩,him⟩
  rw [card_image_of_injective _ hinj,card_univ,Fintype.card_coe,hsize]

variable [FiniteDimensional ℝ E]

/-- Every counted d-set has a common supporting cut in the required
orientation, and the unused observations are on its nonpositive side. -/
theorem visibleIndexSets_cut {x : E} {y : Fin n → E} {I : Finset (Fin n)}
    (hI : I ∈ visibleIndexSets x y) :
    ∃ p : CutParams E, p.2 < p.1 x ∧ (∀ i, p.1 (y i) ≤ p.2) ∧
      (∀ i ∈ I, p.2 = p.1 (y i)) := by
  obtain ⟨_,u,hu,hx⟩ := mem_visibleSupports.mp (mem_visibleIndexSets.mp hI).2
  have he (z : E) : u z = u.linear z + u 0 := congrFun u.decomp z
  refine ⟨(u.linear.toContinuousLinearMap,-u 0),?_,?_,?_⟩
  · change -u 0 < u.linear x
    linarith [he x]
  · intro i
    change u.linear (y i) ≤ -u 0
    have h := hu.1 (y i) (mem_image.mpr ⟨i,mem_univ _,rfl⟩)
    linarith [he (y i)]
  · intro i hi
    change -u 0 = u.linear (y i)
    have h := (hu.2 (y i) (mem_image.mpr ⟨i,mem_univ _,rfl⟩)).mpr
      (mem_image.mpr ⟨i,hi,rfl⟩)
    linarith [he (y i)]

end KiwiLean.R191
