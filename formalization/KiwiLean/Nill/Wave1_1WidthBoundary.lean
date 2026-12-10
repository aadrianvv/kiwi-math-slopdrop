import KiwiLean.Nill.Wave1_1FacetVolume
import KiwiLean.Nill.Wave1_1MaxSimplex

open MeasureTheory Set
open scoped ENNReal

noncomputable section
namespace KiwiLean.Wave1_1

def liftHom (m : ℕ) : (Fin m → ℝ) →ᵃ[ℝ] (Fin (m+1) → ℝ) where
  toFun := fun x => Fin.cons (1 : ℝ) x
  linear :=
    { toFun := fun x => Fin.cons (0 : ℝ) x
      map_add' := fun x y => by ext i; refine Fin.cases ?_ (fun j => ?_) i <;> simp
      map_smul' := fun r x => by ext i; refine Fin.cases ?_ (fun j => ?_) i <;> simp }
  map_vadd' := fun p q => by ext i; refine Fin.cases ?_ (fun j => ?_) i <;> simp

private def dropHom (m : ℕ) : (Fin (m+1) → ℝ) →ₗ[ℝ] (Fin m → ℝ) where
  toFun := Fin.tail
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private theorem drop_lift (m : ℕ) (x : Fin m → ℝ) : dropHom m (liftHom m x) = x := by
  ext i
  change (Fin.cons (α := fun _ : Fin (m+1) => ℝ) 1 x) i.succ = x i
  simp

/-- Pull the maximum-simplex barycenter theorem from homogeneous coordinates
back to the given finite vertex polytope. -/
theorem exists_width_height_center {F : Type*} [Fintype F] {m : ℕ}
    (p : F → Fin m → ℝ)
    (hspan : ∃ s, (KiwiLean.Wave1_1MaxSimplex.vertexMatrix (liftHom m ∘ p) s).det ≠ 0) :
    ∃ c ∈ convexHull ℝ (range p),
      ∀ (v : (Fin m → ℝ) →ₗ[ℝ] ℝ) (a : ℝ), (∀ x, v (p x) ≤ a) →
        ∀ x ∈ convexHull ℝ (range p), ∀ y ∈ convexHull ℝ (range p),
          v x-v y ≤ 2*(m+1)*(a-v c) := by
  have hh (x : F) : (liftHom m ∘ p) x 0 = 1 := by simp [liftHom]
  obtain ⟨z,hz,hbound⟩ := KiwiLean.Wave1_1MaxSimplex.convexHull_common_support_center
    (liftHom m ∘ p) 0 hh hspan
  have he : liftHom m '' convexHull ℝ (range p) = convexHull ℝ (range (liftHom m ∘ p)) := by
    rw [AffineMap.image_convexHull, Set.range_comp]
  rw [← he] at hz
  obtain ⟨c,hc,rfl⟩ := hz
  refine ⟨c,hc,?_⟩
  intro v a hv x hx y hy
  have h := hbound (v.comp (dropHom m)) a
    (fun z => by simpa [drop_lift] using hv z) (liftHom m x)
    (he ▸ mem_image_of_mem _ hx) (liftHom m y) (he ▸ mem_image_of_mem _ hy)
  simpa [drop_lift] using h

/-- Uniform inverse-width control of the sum of facet volumes measured in
primitive lattice coordinates, in ambient dimension d+1. -/
theorem inverse_width_facet_bound {I F : Type*} [Fintype I] [Fintype F] {d : ℕ}
    (v : I → (Fin (d+1) → ℝ) →ₗ[ℝ] ℝ) (a : I → ℝ)
    (p : F → Fin (d+1) → ℝ)
    (hpoly : halfspacePolyhedron v a = convexHull ℝ (range p))
    (hspan : ∃ s, (KiwiLean.Wave1_1MaxSimplex.vertexMatrix (liftHom (d+1) ∘ p) s).det ≠ 0)
    (hk : IsCompact (halfspacePolyhedron v a))
    (hf : ∀ i, (volumeSupportedFacet v a i).Nonempty)
    (hn : ∃ x ∈ halfspacePolyhedron v a, ∃ y ∈ halfspacePolyhedron v a, x ≠ y)
    (hdistinct : Function.Injective (volumeSupportedFacet v a))
    (w : ℝ) (hw : 0 < w)
    (hwidth : ∀ i, ∃ x ∈ halfspacePolyhedron v a, ∃ y ∈ halfspacePolyhedron v a, w ≤ v i x-v i y)
    (u : I → (Fin (d+1) → ℤ) →ₗ[ℤ] ℤ) (hu : ∀ i, Function.Surjective (u i))
    (hv : ∀ i, ∀ x : Fin (d+1) → ℤ, v i (fun j => (x j : ℝ)) = (u i x : ℝ)) :
    ∃ (e : I → (Fin (d+1) → ℝ) ≃ₗ[ℝ] ℝ × (Fin d → ℝ)),
      (∀ i, MeasurePreserving (e i) ∧ ∀ x, (e i x).1 = -(v i x)) ∧
      (∑ i, volume (Prod.snd '' (e i '' volumeSupportedFacet v a i))) ≤
        ENNReal.ofReal (2*(d+1)*(d+2)/w) * volume (halfspacePolyhedron v a) := by
  obtain ⟨c,hc,hcenter⟩ := exists_width_height_center p hspan
  let r := w/(2*((d:ℝ)+2))
  have hr : 0 < r := by dsimp [r]; positivity
  have hheight (i : I) : r ≤ a i - v i c := by
    obtain ⟨x,hx,y,hy,hwxy⟩ := hwidth i
    have H := hcenter (v i) (a i)
      (fun z => (show p z ∈ halfspacePolyhedron v a by rw [hpoly]; exact subset_convexHull ℝ _ ⟨z,rfl⟩) i)
      x (hpoly ▸ hx) y (hpoly ▸ hy)
    dsimp [r]
    apply (div_le_iff₀ (by positivity)).mpr
    push_cast at H
    nlinarith
  obtain ⟨x,hx,y,hy,hxy⟩ := hn
  have hnc : ∃ x ∈ halfspacePolyhedron v a, x ≠ c := by
    by_cases h : x = c
    · exact ⟨y,hy,fun h' => hxy (h.trans h'.symm)⟩
    · exact ⟨x,hx,h⟩
  have H := lattice_facet_boundary_bound hk hf hnc hdistinct r hr hheight u hu hv
  have he : ((d:ℝ)+1)/r = 2*(d+1)*(d+2)/w := by
    dsimp [r]
    have hn : (d:ℝ)+2 ≠ 0 := by positivity
    field_simp
  simpa only [he] using H

#print axioms inverse_width_facet_bound
end KiwiLean.Wave1_1

