import KiwiLean.Nill.Wave1_1FacesOfFaces
import Mathlib.Data.Set.Finite.Powerset

open Set
namespace KiwiLean.Wave1_1

def polytopeExposedFaces {E : Type*} [AddCommGroup E] [Module ℝ E] (S : Set E) :
    Set (Set E) :=
  {F | F = ∅ ∨ ∃ (f : E →ₗ[ℝ] ℝ) (b : ℝ),
    (∀ x ∈ S, f x ≤ b) ∧ F = convexHull ℝ S ∩ {x | f x = b}}

theorem polytopeExposedFaces_finite {E : Type*} [AddCommGroup E] [Module ℝ E]
    {S : Set E} (hs : S.Finite) : (polytopeExposedFaces S).Finite := by
  apply (hs.powerset.image (convexHull ℝ)).subset
  rintro F (rfl | ⟨f,b,hf,rfl⟩)
  · exact ⟨∅, empty_subset _, convexHull_empty⟩
  · refine ⟨S ∩ {x | f x = b}, inter_subset_left, ?_⟩
    exact convexHull_exposed_eq S f b hf

theorem polytopeExposedFaces_top {E : Type*} [AddCommGroup E] [Module ℝ E]
    (S : Set E) : convexHull ℝ S ∈ polytopeExposedFaces S := by
  refine Or.inr ⟨0,0, by simp, ?_⟩
  simp

theorem polytopeExposedFaces_inter {E : Type*} [AddCommGroup E] [Module ℝ E]
    {S X Y : Set E} (hx : X ∈ polytopeExposedFaces S) (hy : Y ∈ polytopeExposedFaces S) :
    X ∩ Y ∈ polytopeExposedFaces S := by
  rcases hx with rfl | ⟨f,b,hf,rfl⟩
  · exact Or.inl (empty_inter _)
  rcases hy with rfl | ⟨g,c,hg,rfl⟩
  · exact Or.inl (inter_empty _)
  refine Or.inr ⟨f+g,b+c,fun x hx => add_le_add (hf x hx) (hg x hx),?_⟩
  ext x
  constructor
  · rintro ⟨⟨hx,h₁⟩,_,h₂⟩
    exact ⟨hx, show f x + g x = b+c by rw [h₁,h₂]⟩
  · rintro ⟨hx,hxfg⟩
    have Hf : f x ≤ b := convexHull_min (fun z hz => hf z hz)
      ((convex_Iic b).linear_preimage f) hx
    have Hg : g x ≤ c := convexHull_min (fun z hz => hg z hz)
      ((convex_Iic c).linear_preimage g) hx
    change f x+g x=b+c at hxfg
    exact ⟨⟨hx,by change f x = b; linarith⟩, hx, by change g x = c; linarith⟩

#print axioms polytopeExposedFaces_finite
#print axioms polytopeExposedFaces_inter
end KiwiLean.Wave1_1

