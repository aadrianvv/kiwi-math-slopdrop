import KiwiLean.R001.ReindexWitness
import Mathlib.Analysis.Convex.Combination

/-! The only nonintegral generators of a wedge are the corners of its top
box. Their common denominator divides p and their span has dimension i. -/
namespace KiwiLean.R001
open KiwiLean.Wave3_7 Set
noncomputable section

private def topChoices (n i a p k : ℕ) : WedgeAxis n i → Set ℝ
  | .inl _ => {0}
  | .inr none => {(a:ℝ)*k/p}
  | .inr (some _) => {0,(k:ℝ)}

/-- Corners of the exposed top box in its original wedge coordinates. -/
def wedgeTopGenerators (n i a p k : ℕ) : Set (WedgeAxis n i → ℝ) :=
  univ.pi (topChoices n i a p k)

theorem wedgeTop_eq_hull (n i a p k : ℕ) :
    wedgeTop n i a p k = convexHull ℝ (wedgeTopGenerators n i a p k) := by
  rw [wedgeTopGenerators,convexHull_pi]
  ext x
  simp only [mem_pi,mem_univ,forall_const,Sum.forall,Option.forall,topChoices,
    convexHull_singleton,mem_singleton_iff,convexHull_pair,
    segment_eq_Icc (Nat.cast_nonneg (α := ℝ) k)]
  rfl

theorem wedgeTopGenerators_finrank (n i a p k : ℕ) (hk : 0 < k) :
    Module.finrank ℝ (affineSpan ℝ (wedgeTopGenerators n i a p k)).direction = i := by
  have hh := wedgeTop_finrank n i a p k hk
  rwa [wedgeTop_eq_hull,affineSpan_convexHull] at hh

theorem wedgeTopGenerators_integral_at (n i a p k : ℕ) (hp : 0 < p)
    {x : WedgeAxis n i → ℝ} (hx : x ∈ wedgeTopGenerators n i a p k) :
    ∃ z : WedgeAxis n i → ℤ, castPoint z = (p:ℝ) • x := by
  classical
  let z : WedgeAxis n i → ℤ
    | .inl _ => 0
    | .inr none => a*k
    | .inr (some j) => if x (.inr (some j))=0 then 0 else p*k
  refine ⟨z,?_⟩
  funext j
  have hj : x j ∈ topChoices n i a p k j := hx j (mem_univ _)
  have pn : (p:ℝ) ≠ 0 := by exact_mod_cast hp.ne'
  rcases j with j | (j | j)
  · change x (.inl j)=0 at hj
    change ((0:ℤ):ℝ)=(p:ℝ)*x (.inl j)
    simp [hj]
  · change x (.inr none)=(a:ℝ)*k/p at hj
    change (((a:ℤ)*k:ℤ):ℝ)=(p:ℝ)*x (.inr none)
    rw [hj]
    push_cast
    field_simp
  · have hh : x (.inr (some j))=0 ∨ x (.inr (some j))=(k:ℝ) := hj
    change (((if x (.inr (some j)) = 0 then 0 else (p:ℤ)*k):ℤ):ℝ) =
      (p:ℝ)*x (.inr (some j))
    by_cases hz : x (.inr (some j))=0
    · simp [hz]
    · have he := hh.resolve_left hz
      rw [ite_eq_right hz,he]
      push_cast; rfl

/-- At scale p the new nonintegral generators of a wedge are cleared; the
base generators already lie on the undeformed lattice. -/
theorem wedgeBody_generators (n i a p U k : ℕ) (ha : 0 < a) (hp : 0 < p)
    (hU : 0 < U) (hk : 0 < k) :
    ∃ V : Finset (WedgeAxis n i → ℤ),
      wedgeBody n i a p U k =
        convexHull ℝ ((castPoint '' (V : Set (WedgeAxis n i → ℤ))) ∪ wedgeTopGenerators n i a p k) := by
  obtain ⟨V,hV⟩ := wedgeBase_integral n i a p U k ha hU hk
  refine ⟨V,?_⟩
  rw [wedgeBody_hull n i a p U k ha hp hU hk,hV,wedgeTop_eq_hull,
    convexHull_convexHull_union_left,convexHull_convexHull_union_right]

/-- A generator presentation with explicit bounds for the possibly fractional part.
Integer generators need no distinguished site. -/
structure CapGenerators {J : Type*} (P : Set (J → ℝ)) (dim p : ℕ) where
  lattice : Set (J → ℤ)
  top : Set (J → ℝ)
  hull : P = convexHull ℝ (castPoint '' lattice ∪ top)
  dim_le : Module.finrank ℝ (affineSpan ℝ top).direction ≤ dim
  clear : ∀ x ∈ top, ∃ z : J → ℤ, castPoint z = (p:ℝ) • x

def wedge_cap_generators (n i q p U k : ℕ) (hq : 0 < q) (hp : 0 < p)
    (hU : 0 < U) (hk : 0 < k) : CapGenerators (wedgeBody n i q p U k) i p where
  lattice := (wedgeBody_generators n i q p U k hq hp hU hk).choose
  top := wedgeTopGenerators n i q p k
  hull := (wedgeBody_generators n i q p U k hq hp hU hk).choose_spec
  dim_le := (wedgeTopGenerators_finrank _ _ _ _ _ hk).le
  clear := fun _ hx ↦ wedgeTopGenerators_integral_at _ _ _ _ _ hp hx

theorem affine_chart_clears {J : Type*} (L : LatticeLinearEquiv J) (t : J → ℤ) (p : ℕ)
    (x : J → ℝ) (z : J → ℤ) (hz : castPoint z = (p:ℝ) • x) :
    castPoint (p • t + L.integer.symm z) = (p:ℝ) • L.place t x := by
  have ha (u v : J → ℤ) : castPoint (u+v) = castPoint u + castPoint v := by
    funext j; simp [castPoint]
  have hc : castPoint (p • t) = (p:ℝ) • castPoint t := by funext j; simp [castPoint]
  have inv : castPoint (L.integer.symm z) = L.real.symm (castPoint z) := by
    apply L.real.injective
    rw [L.int_cast,LinearEquiv.apply_symm_apply,LinearEquiv.apply_symm_apply]
  rw [ha,hc,inv,hz,L.place_apply,map_smul,smul_add]

def CapGenerators.place {J : Type*} {P : Set (J → ℝ)} {dim p : ℕ}
    (c : CapGenerators P dim p) (L : LatticeLinearEquiv J) (t : J → ℤ) :
    CapGenerators (L.place t '' P) dim p where
  lattice := (fun z ↦ t+L.integer.symm z) '' c.lattice
  top := L.place t '' c.top
  hull := by
    have e (z : J → ℤ) : L.place t (castPoint z) = castPoint (t+L.integer.symm z) := by
      simpa using (affine_chart_clears L t 1 _ z (by simp)).symm
    conv_lhs => rw [c.hull]
    rw [show (⇑(L.place t)) = (⇑(L.place t).toAffineMap) from rfl,
      AffineMap.image_convexHull,image_union,image_image,image_image]
    simp only [AffineEquiv.coe_toAffineMap,e]
  dim_le := (placed_face_finrank L t c.top).trans_le c.dim_le
  clear := by
    rintro _ ⟨x,hx,rfl⟩
    obtain ⟨z,hz⟩ := c.clear x hx
    exact ⟨_,affine_chart_clears L t p x z hz⟩

def CapGenerators.reindex {J K : Type*} {P : Set (J → ℝ)} {dim p : ℕ}
    (c : CapGenerators P dim p) (e : J ≃ K) : CapGenerators (coordImage e P) dim p where
  lattice := axes ℤ e '' c.lattice
  top := coordImage e c.top
  hull := by
    conv_lhs => rw [coordImage_eq_image,c.hull]
    rw [← LinearEquiv.coe_coe,LinearMap.image_convexHull,
      image_union,coordImage_eq_image,image_image,image_image]
    rfl
  dim_le := (reindex_face_finrank e c.top).trans_le c.dim_le
  clear := by
    rw [coordImage_eq_image]
    rintro _ ⟨x,hx,rfl⟩
    obtain ⟨z,hz⟩ := c.clear x hx
    refine ⟨axes ℤ e z,?_⟩
    change axes ℝ e (castPoint z) = _
    rw [hz,map_smul]

#print axioms CapGenerators.place
#print axioms CapGenerators.reindex
#print axioms wedgeBody_generators
#print axioms wedgeTopGenerators_finrank
#print axioms wedgeTopGenerators_integral_at
end
end KiwiLean.R001
