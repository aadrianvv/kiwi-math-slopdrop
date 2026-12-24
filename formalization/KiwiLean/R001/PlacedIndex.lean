import KiwiLean.R001.TopIndex
import KiwiLean.Wave3_7WedgeFit
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-! Exact face indices are invariant under the integral-affine charts
used to place the local Ehrhart witnesses. -/
namespace KiwiLean.R001
open KiwiLean.Wave3_7 Set
noncomputable section

/-- Lattice points in affine spans of dilated faces survive unimodular
placement, including the integral translation at the dilated scale. -/
theorem placed_span_index_iff {J : Type*} (L : LatticeLinearEquiv J) (t : J → ℤ)
    (F : Set (J → ℝ)) (k : ℕ) :
    (∃ z : J → ℤ, castPoint z ∈ affineSpan ℝ
      ((fun x ↦ (k:ℝ) • x) '' (L.place t '' F))) ↔
    (∃ z : J → ℤ, castPoint z ∈ affineSpan ℝ ((fun x ↦ (k:ℝ) • x) '' F)) := by
  let f := L.place (k • t)
  have hc : castPoint (k • t) = (k:ℝ) • castPoint t := by ext j; simp [castPoint]
  have hcast (u v : J → ℤ) : castPoint (u+v) = castPoint u + castPoint v := by
    ext j; simp [castPoint]
  have commute (x : J → ℝ) : (k:ℝ) • L.place t x = f ((k:ℝ) • x) := by
    rw [LatticeLinearEquiv.place_apply,show f ((k:ℝ) • x) = _ from L.place_apply _ _,
      hc,smul_add,map_smul]
  have he : (fun x ↦ (k:ℝ) • x) '' (L.place t '' F) =
      f '' ((fun x ↦ (k:ℝ) • x) '' F) := by
    rw [image_image,image_image]
    simp only [commute]
  let S := affineSpan ℝ ((fun x ↦ (k:ℝ) • x) '' F)
  have hs : affineSpan ℝ (f '' ((fun x ↦ (k:ℝ) • x) '' F)) = S.map f.toAffineMap :=
    (AffineSubspace.map_span f.toAffineMap _).symm
  have move (z : J → ℤ) : f (castPoint z) = castPoint (k • t + L.integer.symm z) := by
    rw [show f (castPoint z) = _ from L.place_apply _ _, hcast]
    congr 1
    apply L.real.injective
    rw [LinearEquiv.apply_symm_apply,L.int_cast,LinearEquiv.apply_symm_apply]
  rw [he,hs]
  constructor
  · rintro ⟨z,hz⟩
    let u := L.integer (z - k • t)
    have hu : f (castPoint u) = castPoint z := by
      rw [move]
      congr 1
      simp [u]
    rw [← hu] at hz
    exact ⟨u,(AffineSubspace.mem_map_iff_mem_of_injective f.injective).mp hz⟩
  · rintro ⟨z,hz⟩
    refine ⟨k • t + L.integer.symm z,?_⟩
    rw [← move]
    exact AffineSubspace.mem_map_of_mem f.toAffineMap hz

/-- Unimodular placement carries the exposing functional as well as the set. -/
theorem placed_exposed {J : Type*} [Fintype J] (L : LatticeLinearEquiv J) (t : J → ℤ)
    {A F : Set (J → ℝ)} (hF : IsExposed ℝ A F) :
    IsExposed ℝ (L.place t '' A) (L.place t '' F) := by
  classical
  rintro ⟨_,x,hx,rfl⟩
  obtain ⟨l,rfl⟩ := hF ⟨x,hx⟩
  let p := LinearMap.toContinuousLinearMap (l.toLinearMap.comp L.real.toLinearMap)
  have eq (y : J → ℝ) : p (L.place t y) = p (castPoint t) + l y := by
    change l (L.real (L.place t y)) = l (L.real (castPoint t)) + l y
    rw [LatticeLinearEquiv.place_apply,map_add,LinearEquiv.apply_symm_apply,map_add]
  refine ⟨p,?_⟩
  ext z
  constructor
  · rintro ⟨y,hy,rfl⟩
    refine ⟨⟨y,hy.1,rfl⟩,?_⟩
    rintro _ ⟨w,hw,rfl⟩
    rw [eq,eq]
    exact add_le_add_right (hy.2 w hw) _
  · rintro ⟨⟨y,hy,rfl⟩,hz⟩
    refine ⟨y,⟨hy,fun w hw ↦ ?_⟩,rfl⟩
    have hh := hz _ ⟨w,hw,rfl⟩
    rw [eq,eq] at hh
    exact le_of_add_le_add_left hh

theorem placed_closed {J : Type*} [Fintype J] (L : LatticeLinearEquiv J) (t : J → ℤ)
    {F : Set (J → ℝ)} (hF : IsClosed F) : IsClosed (L.place t '' F) := by
  have eq : L.place t '' F = (L.place t).symm ⁻¹' F := by
    ext x
    constructor
    · rintro ⟨y,hy,rfl⟩
      simpa only [mem_preimage,AffineEquiv.symm_apply_apply] using hy
    · intro hx
      exact ⟨_,hx,(L.place t).apply_symm_apply x⟩
  rw [eq]
  apply hF.preimage
  rw [show (⇑(L.place t).symm) = (fun x ↦ L.real (x - castPoint t)) from funext (L.place_symm_apply t)]
  exact L.real.toLinearMap.continuous_of_finiteDimensional.comp (continuous_id.sub continuous_const)

/-- The literal top face survives the initial chart and still witnesses the
prescribed denominator. It lies strictly below the base, where later
locality arguments can promote it to a global exposed face. -/
theorem prepare_wedge_exact_index (n i q p U : ℕ) (hq : 0 < q)
    (hp : 2 ≤ p) (hU : 0 < U) (hcop : p.Coprime q) :
    ∃ (D : PreparedOrthantGraft (wedgeBody (n+1) i q p U 1))
      (F : Set (WedgeAxis (n+1) i → ℝ)),
      IsExposed ℝ (graftCap D.height D.freeRegion D.baseHeight) F ∧
      IsClosed F ∧ (∀ x ∈ F, D.height x < D.baseHeight) ∧
      ∀ k : ℕ, 0 < k → (
        (∃ z : WedgeAxis (n+1) i → ℤ, castPoint z ∈ affineSpan ℝ
          ((fun x ↦ (k:ℝ) • x) '' F)) ↔ p ∣ k) := by
  obtain ⟨D,L,t,he,hh⟩ := prepare_wedge_graft_with_chart n i q p U 1 hq hp hU (by decide)
  let F := wedgeTop (n+1) i q p 1
  refine ⟨D,L.place t '' F,he ▸ placed_exposed L t
    (wedgeTop_isExposed (n+1) i q p U 1 hq (by omega) hU (by decide)),
    placed_closed L t (wedgeTop_closed ..),?_,?_⟩
  · rintro _ ⟨y,hy,rfl⟩
    rw [hh]
    have hy' : y (.inr none) = (q:ℝ)*(1:ℕ)/p := hy.2.1
    have pos : 0 < y (.inr none) := by rw [hy']; positivity
    linarith
  · intro k hk
    rw [placed_span_index_iff,wedgeTop_scale _ _ _ _ _ hk]
    exact wedgeTop_index_iff _ _ _ _ _ (by omega) hcop

#print axioms placed_span_index_iff
#print axioms placed_exposed
#print axioms prepare_wedge_exact_index

end
end KiwiLean.R001
