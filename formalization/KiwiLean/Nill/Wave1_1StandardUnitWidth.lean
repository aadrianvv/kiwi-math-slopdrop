import KiwiLean.Nill.Wave1_1StandardWidthWitness

open Set
namespace KiwiLean.Wave1_1

/-- Every primitive integral form has oscillation at least one on a
full-dimensional integral hull, witnessed by its own vertices. -/
theorem standard_lattice_unit_width {m : ℕ} {J : Type*} [Fintype J] [Nonempty J]
    (v : J → Fin m → ℝ) (hZ : ∀ j i, ∃ k : ℤ, v j i = k)
    (hspan : vectorSpan ℝ (convexHull ℝ (range v)) = ⊤)
    (l : (Fin m → ℝ) →ₗ[ℝ] ℝ)
    (H : ∃ u : (Fin m → ℤ) →ₗ[ℤ] ℤ, Function.Surjective u ∧
      ∀ x : Fin m → ℤ, l (fun j => (x j:ℝ)) = (u x:ℝ)) :
    ∃ x ∈ convexHull ℝ (range v), ∃ y ∈ convexHull ℝ (range v), (1:ℝ) ≤ l x-l y := by
  classical
  obtain ⟨u,hu,hcompat⟩ := H
  have hne : ∃ a b, l (v a) ≠ l (v b) := by
    by_contra! h
    have hk : vectorSpan ℝ (range v) ≤ l.ker := by
      apply Submodule.span_le.mpr
      rintro _ ⟨_,⟨a,rfl⟩,_,⟨b,rfl⟩,rfl⟩
      change l (v a-v b) = 0
      rw [map_sub,h a b,sub_self]
    have hs : vectorSpan ℝ (range v) = ⊤ := by
      rw [← direction_affineSpan,← affineSpan_convexHull,direction_affineSpan,hspan]
    obtain ⟨z,hz⟩ := hu 1
    have h0 : l (fun i => (z i:ℝ)) = 0 := hk (by rw [hs]; trivial)
    rw [hcompat,hz,Int.cast_one] at h0
    exact one_ne_zero h0
  obtain ⟨a,b,hab⟩ := hne
  choose z hz using hZ
  have hl (j : J) : l (v j) = (u (z j):ℝ) := by
    rw [show v j = fun i => (z j i:ℝ) from funext (hz j),hcompat]
  have hv (j : J) : v j ∈ convexHull ℝ (range v) := subset_convexHull ℝ _ ⟨j,rfl⟩
  rcases lt_or_gt_of_ne hab with h|h
  · refine ⟨v b,hv b,v a,hv a,?_⟩
    rw [hl,hl] at h
    rw [hl,hl]
    have hi : u (z a) < u (z b) := by exact_mod_cast h
    exact_mod_cast (show (1:ℤ) ≤ u (z b)-u (z a) by omega)
  · refine ⟨v a,hv a,v b,hv b,?_⟩
    rw [hl,hl] at h
    rw [hl,hl]
    have hi : u (z b) < u (z a) := by exact_mod_cast h
    exact_mod_cast (show (1:ℤ) ≤ u (z a)-u (z b) by omega)

#print axioms standard_lattice_unit_width
end KiwiLean.Wave1_1
