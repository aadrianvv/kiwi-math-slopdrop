import KiwiLean.Nill.Wave1_1ActualBoundary
import KiwiLean.Nill.Wave1_1AffineFaceOrder

open Set MeasureTheory
namespace KiwiLean.Wave1_1

/-- In a constant-height hyperplane, the tail projection preserves
affine dimension. A full-dimensional facet therefore projects onto a
full-dimensional lattice hull in its tail coordinates. -/
theorem projected_facet_full_span {d : ℕ} (e : (Fin (d+1) → ℝ) ≃ₗ[ℝ] ℝ × (Fin d → ℝ))
    (F : Set (Fin (d+1) → ℝ)) (hF : Module.finrank ℝ (vectorSpan ℝ F) = d)
    (t : ℝ) (ht : ∀ x ∈ F, (e x).1 = t) :
    vectorSpan ℝ (Prod.snd '' (e '' F)) = ⊤ := by
  let L := (LinearMap.snd ℝ ℝ (Fin d → ℝ)).comp e.toLinearMap
  let H := (LinearMap.fst ℝ ℝ (Fin d → ℝ)).comp e.toLinearMap
  let W := vectorSpan ℝ F
  have hz : W ≤ LinearMap.ker H := by
    apply Submodule.span_le.mpr
    rintro _ ⟨x,hx,y,hy,rfl⟩
    change H (x-y) = 0
    rw [map_sub]
    change (e x).1 - (e y).1 = 0
    rw [ht x hx,ht y hy,sub_self]
  have hi : Function.Injective (L.comp W.subtype) := by
    intro x y h
    have hx : (e x.val).1 = 0 := hz x.property
    have hy : (e y.val).1 = 0 := hz y.property
    have he : e x.val = e y.val := Prod.ext (hx.trans hy.symm) h
    exact Subtype.ext (e.injective he)
  have htop : LinearMap.range (L.comp W.subtype) = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    rw [LinearMap.finrank_range_of_inj hi,Module.finrank_pi_fintype]
    simpa using hF
  have he : L '' F = Prod.snd '' (e '' F) := by rw [Set.image_image]; rfl
  rw [← he]
  have hm := AffineMap.map_vectorSpan L.toAffineMap (s := F)
  change W.map L = vectorSpan ℝ (L '' F) at hm
  have hsub : (⊤ : Submodule ℝ W).map W.subtype = W := by
    rw [Submodule.map_top,Submodule.range_subtype]
  rw [← hm,← hsub,← Submodule.map_comp,Submodule.map_top]
  exact htop
/-- A projected facet is an actual full-dimensional lattice model,
not an auxiliary volume chosen independently of lattice counts. -/
theorem projected_facet_lattice_model {d : ℕ} {J : Type*} [Fintype J]
    (v : J → Fin (d+1) → ℝ) (hZ : ∀ j i, ∃ k : ℤ, v j i = k)
    (l : (Fin (d+1) → ℝ) →ₗ[ℝ] ℝ) (b : ℝ)
    (hSupport : ∀ j, l (v j) ≤ b)
    (e : (Fin (d+1) → ℝ) ≃ₗ[ℝ] ℝ × (Fin d → ℝ))
    (eZ : (Fin (d+1) → ℤ) ≃ₗ[ℤ] ℤ × (Fin d → ℤ))
    (hcompat : ∀ x : Fin (d+1) → ℤ, e (fun j => (x j:ℝ)) =
      (((eZ x).1:ℝ),fun j => ((eZ x).2 j:ℝ)))
    (he : ∀ x, (e x).1 = -(l x))
    (F : Set (Fin (d+1) → ℝ))
    (hF : F = convexHull ℝ (range v) ∩ {x | l x = b})
    (hn : F.Nonempty) (hd : Module.finrank ℝ (vectorSpan ℝ F) = d)
    (count : ℕ → ℕ)
    (hc : ∀ n, integerPiCount d (Prod.snd '' (e '' F)) n = count n) :
    ∃ M : StandardLatticeModel d count,
      convexHull ℝ (M.vertices : Set (Fin d → ℝ)) = Prod.snd '' (e '' F) := by
  classical
  let L := (LinearMap.snd ℝ ℝ (Fin d → ℝ)).comp e.toLinearMap
  let T := (Finset.univ.filter fun j => l (v j) = b).image (L ∘ v)
  have hT : (T : Set (Fin d → ℝ)) = L '' (range v ∩ {x | l x = b}) := by
    ext x
    simp only [T,Finset.coe_image,Finset.coe_filter,Set.mem_image,Set.mem_ofPred_eq,
      Finset.mem_univ,true_and,Function.comp_apply,Set.mem_inter_iff,Set.mem_range]
    constructor
    · rintro ⟨j,hj,rfl⟩
      exact ⟨v j,⟨⟨j,rfl⟩,hj⟩,rfl⟩
    · rintro ⟨_,⟨⟨j,rfl⟩,hj⟩,rfl⟩
      exact ⟨j,hj,rfl⟩
  have hHull : convexHull ℝ (T : Set (Fin d → ℝ)) = Prod.snd '' (e '' F) := by
    rw [hT,← LinearMap.image_convexHull,Set.image_image,hF,
      ← convexHull_exposed_eq (range v) l b (by rintro _ ⟨j,rfl⟩; exact hSupport j)]
    rfl
  refine ⟨⟨T,?_,?_,?_,?_⟩,hHull⟩
  · by_contra! h
    have h0 := h
    rw [h0,Finset.coe_empty,convexHull_empty] at hHull
    exact (hn.image e |>.image Prod.snd).ne_empty hHull.symm
  · rw [hHull]
    exact projected_facet_full_span e F hd (-b) (fun x hx => by
      rw [he]; exact congrArg Neg.neg ((hF ▸ hx).2))
  · intro x hx i
    obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hx
    choose z hz using hZ j
    have hv : v j = fun i => (z i:ℝ) := funext hz
    refine ⟨(eZ z).2 i,?_⟩
    change (e (v j)).2 i = _
    rw [hv,hcompat]
  · intro n
    rw [hHull]
    exact hc n

#print axioms projected_facet_full_span
#print axioms projected_facet_lattice_model
end KiwiLean.Wave1_1
