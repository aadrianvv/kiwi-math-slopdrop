import KiwiLean.P9a.LatticePoly

/-! Slicing a lattice polytope along occupied lattice hyperplanes. -/
namespace KiwiLean.P9a.Poly
open Set Wave2_6
open scoped Classical
noncomputable section

variable {d m : ℕ}

theorem pullback (P : Poly m) {ι : ZVec d → ZVec m} (hi : Function.Injective ι)
    (φ : RVec d →ᵃ[ℝ] RVec m) (he : ∀ x, φ (standardLattice x) = standardLattice (ι x)) :
    ∃ Q : Poly d, Q.pts.card = (P.pts.filter fun y ↦ y ∈ range ι).card ∧
      (P.vertices.filter fun y ↦ y ∈ range ι).card ≤ Q.vertices.card := by
  let s := P.pts.preimage ι hi.injOn
  have hh : φ '' convexHull ℝ (standardLattice '' (s : Set _)) ⊆ P.hull := by
    rw [φ.image_convexHull]
    apply convexHull_min _ P.convex
    rintro _ ⟨_, ⟨z, hz, rfl⟩, rfl⟩
    rw [he, P.mem_hull]
    exact Finset.mem_preimage.mp hz
  have hsat (z) (h : standardLattice z ∈ convexHull ℝ (standardLattice '' (s : Set _))) :
      z ∈ s := by
    have hc := hh (mem_image_of_mem φ h)
    rw [he, P.mem_hull] at hc
    exact Finset.mem_preimage.mpr hc
  let Q : Poly d := ⟨s, hsat⟩
  refine ⟨Q, Finset.card_preimage P.pts ι hi.injOn, ?_⟩
  suffices hs : (P.vertices.filter fun y ↦ y ∈ range ι) ⊆ Q.vertices.image ι from
    (Finset.card_le_card hs).trans Finset.card_image_le
  intro y hy
  obtain ⟨hyv, ⟨z, rfl⟩⟩ := Finset.mem_filter.mp hy
  have hz : z ∈ Q.pts :=
    (Finset.mem_preimage (s := P.pts) (f := ι) (hf := hi.injOn)).mpr (P.vertices_sub hyv)
  have hc : standardLattice (ι z) ∈ φ '' Q.hull :=
    ⟨standardLattice z, (Q.mem_hull z).mpr hz, he z⟩
  have hv : standardLattice (ι z) ∈ (φ '' Q.hull).extremePoints ℝ :=
    inter_extremePoints_subset_extremePoints_of_subset hh ⟨hc, (P.mem_vertices _).mp hyv⟩
  rw [← Q.generated, φ.image_convexHull] at hv
  obtain ⟨_, ⟨w, hw, rfl⟩, h⟩ := extremePoints_convexHull_subset hv
  rw [he] at h
  exact Finset.mem_image.mpr ⟨w, hw, standardLattice_injective h⟩

theorem slice (P : Poly (d+1)) {f : ZVec (d+1) →ₗ[ℤ] ℤ} (hf : f ≠ 0)
    (u : ℤ) (hu : u ∈ P.pts.image f) :
    ∃ Q : Poly d, Q.pts.card = (P.pts.filter fun y ↦ f y = u).card ∧
      (P.vertices.filter fun y ↦ f y = u).card ≤ Q.vertices.card := by
  obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hu
  obtain ⟨ι, φ, hi, he, hr⟩ := slice_chart hf a
  have hfr (A : Finset (ZVec (d+1))) :
      (A.filter fun y ↦ y ∈ range ι) = (A.filter fun y ↦ f y = f a) := by
    ext y
    simp [hr]
  simpa only [hfr] using P.pullback hi φ he

/-- Slices partition all lattice points. Every vertex survives; some of the
other lattice points may become vertices upon slicing. -/
theorem slices (P : Poly (d+1)) {f : ZVec (d+1) →ₗ[ℤ] ℤ} (hf : f ≠ 0) :
    ∃ Q : ↥(P.pts.image f) → Poly d,
      (∑ i, (Q i).pts.card) = P.pts.card ∧
      P.vertices.card ≤ (∑ i, (Q i).vertices.card) ∧
      (∑ i, (Q i).extra) ≤ P.extra := by
  choose Q hQ using fun i : ↥(P.pts.image f) ↦ P.slice hf i.val i.property
  have hc (A : Finset (ZVec (d+1))) (hA : A ⊆ P.pts) :
      (∑ i : ↥(P.pts.image f), (A.filter fun y ↦ f y = i.val).card) = A.card := by
    rw [Finset.univ_eq_attach, Finset.sum_attach (P.pts.image f)
      (fun i ↦ (A.filter fun y ↦ f y = i).card)]
    exact (Finset.card_eq_sum_card_fiberwise (s := A) (f := f) (t := P.pts.image f)
      (fun _ hy ↦ Finset.mem_image_of_mem f (hA hy))).symm
  have ht : (∑ i, (Q i).pts.card) = P.pts.card := by
    simp_rw [fun i ↦ (hQ i).1]
    exact hc P.pts (Finset.Subset.refl _)
  have hv : P.vertices.card ≤ (∑ i, (Q i).vertices.card) := by
    rw [← hc P.vertices P.vertices_sub]
    exact Finset.sum_le_sum fun i _ ↦ (hQ i).2
  have he : (∑ i, (Q i).vertices.card) + (∑ i, (Q i).extra) = P.pts.card := by
    rw [← Finset.sum_add_distrib]
    simp_rw [fun i ↦ (Q i).count]
    exact ht
  have := P.count
  exact ⟨Q, ht, hv, by omega⟩

#print axioms slices
end
end KiwiLean.P9a.Poly
