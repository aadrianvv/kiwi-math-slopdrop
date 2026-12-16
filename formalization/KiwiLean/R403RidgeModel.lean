import KiwiLean.R403AreaBalance
import KiwiLean.R403RidgeFrame
import KiwiLean.R403BoundaryGap
import KiwiLean.R403TangentFacet

/-! # Constructing the second crossing from genuine ridge data

We choose the slab with the selected facet at height zero; the negative
of the supporting functional is its inward height. The transverse
direction is chosen after all walls are known, avoiding finitely many
proper subspaces of the facet's tangent space.
-/

set_option autoImplicit false

open Set Filter Topology MeasureTheory
open scoped Classical
noncomputable section
namespace KiwiLean.R403

universe u

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {K : Set E} {f : E →L[ℝ] ℝ} {c p : E}
    {l : f.ker →L[ℝ] ℝ} {x y : f.ker}

private theorem ridge_width (hV : ∃ V : Set E, V.Finite ∧ convexHull ℝ V = K)
    (hk : Convex ℝ K) (hp : p ∈ K) (hm : ∀ z ∈ K, f z ≤ f p) (hpatch : Patch K f p)
    (hl : l ≠ 0) (hx : x ∈ tangentSection K f p) (hy : y ∈ tangentSection K f p)
    (hmin : ∀ z ∈ tangentSection K f p, l x ≤ l z)
    (hmax : ∀ z ∈ tangentSection K f p, l z ≤ l y) : 0 < l (y-x) := by
  obtain ⟨V,h,h'⟩ := tangentSection.finite_hull hV hp hm
  obtain ⟨ι,_,W,_,_,_,hw,hwidth⟩ := exists_support_slab h h'
    (tangentSection.convex hk f p) ⟨_,tangentSection.zero_interior hpatch⟩ hl hx hy hmin hmax
  rw [← hw,hwidth]
  exact W.pos

theorem exists_ridge_frame (hV : ∃ V : Set E, V.Finite ∧ convexHull ℝ V = K)
    (hk : Convex ℝ K) (hi : (interior K).Nonempty)
    (hs : ∀ z, z ∈ K ↔ c+c-z ∈ K)
    (hf : f ≠ 0) (hp : p ∈ K) (hm : ∀ z ∈ K, f z ≤ f p) (hpatch : Patch K f p)
    (hl : l ≠ 0) (hx : x ∈ tangentSection K f p) (hy : y ∈ tangentSection K f p)
    (hmin : ∀ z ∈ tangentSection K f p, l x ≤ l z)
    (hmax : ∀ z ∈ tangentSection K f p, l z ≤ l y) :
    ∃ (ι : Type u) (_ : Finite ι) (S : Slab E f.ker ι),
      S.p = p+x ∧ S.tangent = f.ker.subtypeL ∧ S.height = -f ∧
        RidgeFrame K S l (y-x) (c+c-(p+x)-(p+x)) := by
  have hw := ridge_width hV hk hp hm hpatch hl hx hy hmin hmax
  let r := p+(x:E)
  let r' := c+c-r
  have hr : r ∈ K := hx
  have hr' : r' ∈ K := (hs _).mp hr
  have hhi : ∀ z ∈ K, f z ≤ f r := by
    dsimp only [r]
    rw [map_add,show f x = 0 from x.property,add_zero]
    exact hm
  have hlo : ∀ z ∈ K, f r' ≤ f z := by
    intro z hz
    have hh := hhi _ ((hs _).mp hz)
    rw [map_sub] at hh
    dsimp only [r']
    rw [map_sub]
    linarith
  obtain ⟨V,hV,h⟩ := hV
  obtain ⟨ι,hι,W,hW,hp',ht,hh,hd⟩ := exists_support_slab hV h hk hi hf hr' hr hlo hhi
  let S := W.opposite (r-r')
  have ho : S.p = r := by change W.p+(r-r') = r; rw [hp',add_sub_cancel]
  have het : S.tangent = f.ker.subtypeL := ht
  have heh : S.height = -f := congrArg Neg.neg hh
  have ht' (t : f.ker) : S.tangent t = (t:E) := by rw [het]; rfl
  refine ⟨ι,hι,S,ho,het,heh,W.opposite_description hd hW,?_,?_,?_,?_,?_,?_,hw,?_⟩
  · rw [het]
    exact Subtype.val_injective
  · intro z hz
    rw [heh] at hz
    exact ⟨⟨z,neg_eq_zero.mp hz⟩,ht' _⟩
  · intro z
    rw [ho]
    change r+z ∈ K ↔ r+(c+c-r-r-z) ∈ K
    rw [show r+(c+c-r-r-z) = c+c-(r+z) by abel]
    exact hs _
  · change -W.height (r'-r) = W.width
    rw [← map_neg,neg_sub,hd]
  · rwa [ho]
  · rw [ho,ht']
    change p+(x:E)+((y:E)-x) ∈ K
    rw [add_assoc,add_sub_cancel]
    exact hy
  · intro t h
    rw [ho,ht'] at h
    have hh : x+t ∈ tangentSection K f p := by
      change p+((x:E)+t) ∈ K
      rw [← add_assoc]
      exact h
    have h₁ := hmin _ hh
    have h₂ := hmax _ hh
    rw [map_add] at h₁ h₂
    rw [map_sub]
    constructor <;> linarith

end KiwiLean.R403
