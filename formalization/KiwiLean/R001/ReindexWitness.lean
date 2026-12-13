import KiwiLean.R001.GlobalWitnesses
import KiwiLean.R001.TopDimension
import KiwiLean.Wave3_7Reindex

/-! Move the exact index witnesses from wedge coordinates to the host without
dropping dimension, exposure, or sidedness. -/
namespace KiwiLean.R001
open KiwiLean.Wave3_7 Set
noncomputable section

variable {J K : Type*}

theorem reindex_span_index_iff (e : J ≃ K) (F : Set (J → ℝ)) (k : ℕ) :
    (∃ z : K → ℤ, castPoint z ∈ affineSpan ℝ
      ((fun x ↦ (k:ℝ) • x) '' coordImage e F)) ↔
    (∃ z : J → ℤ, castPoint z ∈ affineSpan ℝ ((fun x ↦ (k:ℝ) • x) '' F)) := by
  let f := (axes ℝ e).toAffineEquiv
  rw [coordImage_eq_image]
  change (∃ z : K → ℤ, castPoint z ∈ affineSpan ℝ
    ((fun x ↦ (k:ℝ) • x) '' (f '' F))) ↔ _
  have eq : (fun x ↦ (k:ℝ) • x) '' (f '' F) = f '' ((fun x ↦ (k:ℝ) • x) '' F) := by
    rw [image_image,image_image]
    congr 1
  rw [eq,← show _ = affineSpan ℝ (f '' _) from AffineSubspace.map_span f.toAffineMap _]
  have move (z : J → ℤ) : f (castPoint z) = castPoint (axes ℤ e z) := rfl
  constructor
  · rintro ⟨z,hz⟩
    let u := (axes ℤ e).symm z
    have hu : f (castPoint u) = castPoint z := by rw [move,LinearEquiv.apply_symm_apply]
    rw [← hu] at hz
    exact ⟨u,(AffineSubspace.mem_map_iff_mem_of_injective f.injective).mp hz⟩
  · rintro ⟨z,hz⟩
    refine ⟨axes ℤ e z,?_⟩
    rw [← move]
    exact AffineSubspace.mem_map_of_mem f.toAffineMap hz

theorem reindex_face_finrank (e : J ≃ K) (F : Set (J → ℝ)) :
    Module.finrank ℝ (affineSpan ℝ (coordImage e F)).direction =
      Module.finrank ℝ (affineSpan ℝ F).direction := by
  rw [coordImage_eq_image]
  let f := (axes ℝ e).toAffineEquiv.toAffineMap
  change Module.finrank ℝ (affineSpan ℝ (f '' F)).direction = _
  rw [← AffineSubspace.map_span f,AffineSubspace.map_direction]
  exact LinearEquiv.finrank_map_eq (axes ℝ e) _

theorem reindex_isClosed (e : J ≃ K) {F : Set (J → ℝ)} (hF : IsClosed F) :
    IsClosed (coordImage e F) :=
  hF.preimage (continuous_pi fun j ↦ continuous_apply (e j))

theorem reindex_isExposed [Fintype K] (e : J ≃ K) {P F : Set (J → ℝ)}
    (hF : IsExposed ℝ P F) : IsExposed ℝ (coordImage e P) (coordImage e F) := by
  intro hn
  obtain ⟨x,hx⟩ := hn
  obtain ⟨l,hle⟩ := hF ⟨fun j ↦ x (e j),hx⟩
  let p := LinearMap.toContinuousLinearMap (l.toLinearMap.comp (axes ℝ e.symm).toLinearMap)
  refine ⟨p,?_⟩
  ext y
  have hp (w : K → ℝ) : p w = l (fun j ↦ w (e j)) := by
    change l (axes ℝ e.symm w) = _
    congr 1
  constructor
  · intro hy
    have hy' := (hle ▸ (show (fun j ↦ y (e j)) ∈ F from hy))
    refine ⟨hy'.1,fun w hw ↦ ?_⟩
    rw [hp,hp]
    exact hy'.2 _ hw
  · rintro ⟨hy,hmax⟩
    change (fun j ↦ y (e j)) ∈ F
    rw [hle]
    refine ⟨hy,fun w hw ↦ ?_⟩
    let z := axes ℝ e w
    have hzw : (fun j ↦ z (e j)) = w := by funext j; simp [z,axes_apply]
    have hz : z ∈ coordImage e P := by change (fun j ↦ z (e j)) ∈ P; rwa [hzw]
    specialize hmax z hz
    rwa [hp,hp,hzw] at hmax

/-- A tagged unit cap with numerator 1 provides an actual i-dimensional
closed exposed face realizing denominator p in any host coordinates. -/
theorem unit_wedge_witness [Fintype K] (n i p : ℕ) (hp : 2 ≤ p)
    (e : WedgeAxis (n+1) i ≃ K) :
    ∃ (D : PreparedOrthantGraft (coordImage e (wedgeBody (n+1) i 1 p 1 1)))
      (F : Set (K → ℝ)),
      IsExposed ℝ (graftCap D.height D.freeRegion D.baseHeight) F ∧ IsClosed F ∧
      (∀ x ∈ F, D.height x < D.baseHeight) ∧
      Module.finrank ℝ (affineSpan ℝ F).direction = i ∧
      ∀ k : ℕ, 0 < k → (
        (∃ z : K → ℤ, castPoint z ∈ affineSpan ℝ ((fun x ↦ (k:ℝ) • x) '' F)) ↔ p ∣ k) := by
  obtain ⟨D,L,t,he,hh⟩ := prepare_wedge_graft_with_chart n i 1 p 1 1 (by decide) hp (by decide) (by decide)
  let T := wedgeTop (n+1) i 1 p 1
  let G := L.place t '' T
  have ex : IsExposed ℝ (graftCap D.height D.freeRegion D.baseHeight) G := by
    rw [← he]
    exact placed_exposed L t (wedgeTop_isExposed _ _ _ _ _ _ (by decide) (by omega) (by decide) (by decide))
  refine ⟨D.reindex e,coordImage e G,reindex_isExposed e ex,
    reindex_isClosed e (placed_closed L t (wedgeTop_closed ..)),?_,?_,?_⟩
  · intro y hy
    change (fun j ↦ y (e j)) ∈ L.place t '' T at hy
    obtain ⟨x,hx,hxy⟩ := hy
    change D.height (fun j ↦ y (e j)) < D.baseHeight
    rw [← hxy,hh]
    have hpos : 0 < x (.inr none) := by
      rw [show x (.inr none) = (1:ℝ)*1/p from by simpa only [Nat.cast_one] using hx.2.1]
      positivity
    linarith
  · rw [reindex_face_finrank,placed_face_finrank]
    exact wedgeTop_finrank _ _ _ _ _ (by decide)
  · intro k hk
    rw [reindex_span_index_iff,placed_span_index_iff,wedgeTop_scale _ _ _ _ _ hk]
    exact wedgeTop_index_iff _ _ _ _ _ (by omega) (Nat.coprime_one_right _)

#print axioms reindex_span_index_iff
#print axioms unit_wedge_witness
end
end KiwiLean.R001
