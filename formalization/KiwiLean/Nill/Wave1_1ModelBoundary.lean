import KiwiLean.Nill.Wave1_1ProjectedFacet
import KiwiLean.Nill.Wave1_1StandardUnitWidth

open Set MeasureTheory
open scoped ENNReal
namespace KiwiLean.Wave1_1

/-- The sum of the intrinsic lattice volumes of all actual facets of a
standard lattice hull is bounded by its volume divided by a width bound. -/
theorem standard_model_boundary {d : ℕ} {count : ℕ → ℕ}
    (M : StandardLatticeModel (d+1) count) (w : ℝ) (hw : 0 < w)
    (hwidth : ∀ l : (Fin (d+1) → ℝ) →ₗ[ℝ] ℝ,
      (∃ u : (Fin (d+1) → ℤ) →ₗ[ℤ] ℤ, Function.Surjective u ∧
        ∀ x : Fin (d+1) → ℤ, l (fun j => (x j:ℝ)) = (u x:ℝ)) →
      ∃ x ∈ convexHull ℝ (M.vertices : Set (Fin (d+1) → ℝ)),
        ∃ y ∈ convexHull ℝ (M.vertices : Set (Fin (d+1) → ℝ)), w ≤ l x-l y) :
    ∃ (I : Type) (_ : Fintype I) (F : I → Set (Fin (d+1) → ℝ))
      (B : ∀ i, StandardLatticeModel d (integerPiCount (d+1) (F i))),
      Function.Injective F ∧
      (∀ G, G ∈ facetFamily (convexHull ℝ (M.vertices : Set (Fin (d+1) → ℝ))) ↔ G ∈ range F) ∧
      (∑ i, (B i).vol) ≤ 2*(d+1)*(d+2)/w * M.vol := by
  classical
  let v : M.vertices → Fin (d+1) → ℝ := Subtype.val
  let : Nonempty M.vertices := M.nonempty.to_subtype
  have hR : range v = M.vertices := by simp [v]
  have hS : vectorSpan ℝ (convexHull ℝ (range v)) = ⊤ := hR ▸ M.fullSpan
  have hZ : ∀ j i, ∃ k : ℤ, v j i = k := fun j => M.integral j.val j.property
  obtain ⟨I,_,l,b,e,hP,hF,hDistinct,hAll,hFirst,hInteger,hCount,hVol⟩ :=
    actual_lattice_boundary_charts v hZ hS (standard_lattice_nondegenerate_matrix v hS)
      w hw (by simpa only [hR] using hwidth)
  let F := volumeSupportedFacet l b
  have hFace (i : I) : F i = convexHull ℝ (range v) ∩ {x | l i x = b i} := by
    change halfspacePolyhedron l b ∩ _ = _
    rw [hP]; rfl
  have hSupport (i : I) (x : Fin (d+1) → ℝ) (hx : x ∈ convexHull ℝ (range v)) : l i x ≤ b i :=
    (hP.symm ▸ hx) i
  have models (i : I) : ∃ B : StandardLatticeModel d (integerPiCount (d+1) (F i)),
      convexHull ℝ (B.vertices : Set (Fin d → ℝ)) = Prod.snd '' (e i '' F i) := by
    obtain ⟨eZ,hZc⟩ := hInteger i
    have hd : Module.finrank ℝ (vectorSpan ℝ (F i)) + 1 = d+1 := (hF i).2
    exact projected_facet_lattice_model v hZ (l i) (b i)
      (fun j => hSupport i _ (subset_convexHull ℝ _ ⟨j,rfl⟩))
      (e i) eZ hZc (hFirst i) (F i) (hFace i) (hF i).1 (by omega) _
      (fun n => (hCount i n).symm)
  choose B hB using models
  refine ⟨I,inferInstance,F,B,hDistinct,?_,?_⟩
  · intro G
    rw [← hR]
    exact ⟨fun h => by obtain ⟨i,hi⟩ := hAll G h; exact ⟨i,hi⟩,
      by rintro ⟨i,rfl⟩
         exact ⟨(hF i).1,by simpa [Module.finrank_pi_fintype] using (hF i).2,
           l i,b i,hSupport i,hFace i⟩⟩
  · let C : ℝ := 2*(d+1)*(d+2)/w
    have hC : 0 ≤ C := by dsimp [C]; positivity
    have hf (i : I) : volume (Prod.snd '' (e i '' F i)) ≠ ⊤ := by
      rw [← hB i]
      exact ((B i).vertices.finite_toSet.isCompact_convexHull ℝ).measure_ne_top
    have hM : volume (convexHull ℝ (range v)) ≠ ⊤ :=
      ((finite_range v).isCompact_convexHull ℝ).measure_ne_top
    change _ ≤ C * _
    change (∑ i, volume (Prod.snd '' (e i '' F i))) ≤
      ENNReal.ofReal C * volume (convexHull ℝ (range v)) at hVol
    have H := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hM) hVol
    rw [ENNReal.toReal_mul,ENNReal.toReal_ofReal hC,ENNReal.toReal_sum (fun i _ => hf i),hR] at H
    simp only [← hB,← measureReal_def] at H
    exact H

#print axioms standard_model_boundary
end KiwiLean.Wave1_1
