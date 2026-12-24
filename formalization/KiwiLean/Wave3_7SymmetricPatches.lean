import KiwiLean.Wave3_7GraftMembership
import KiwiLean.Wave3_7ChartCut
import KiwiLean.Wave3_7SymmetricHost

/-! Graft and cut constraints in the mirrored chart are the reflections
of their original constraints. -/
namespace KiwiLean.Wave3_7
open Set
noncomputable section

variable {J : Type*} {P₀ Q : Set (J → ℝ)}

theorem PreparedOrthantGraft.patch_chart (D : PreparedOrthantGraft Q)
    (L : LatticeLinearEquiv J) (t : J → ℤ)
    (cover : P₀ ⊆ L.place t '' closedOrthant J)
    (inside : L.place t '' graftCorner D.height (closedOrthant J) D.cutHeight ⊆ P₀) :
    (D.toGraftSite L t cover inside).patch =
      L.place t '' (graftCap D.height D.freeRegion D.baseHeight ∪
        graftConnector D.height (closedOrthant J) D.freeRegion D.baseHeight D.cutHeight ∪
        {x | (D.cutHeight:ℝ) ≤ D.height x}) := by
  let h := D.height
  let e := L.place t
  have far : {x | chartLevel L t h D.cutHeight ≤ chartHeight L h x} =
      e '' {x | (D.cutHeight:ℝ) ≤ h x} := by
    ext x; constructor
    · intro hx
      refine ⟨e.symm x,?_ ,e.apply_symm_apply x⟩
      change chartLevel L t h D.cutHeight ≤ chartHeight L h x at hx
      have hh := chartHeight_apply L t h (e.symm x)
      rw [show (L.place t) (e.symm x) = x from e.apply_symm_apply x] at hh
      rw [hh] at hx
      exact le_of_add_le_add_right hx
    · rintro ⟨y,hy,rfl⟩
      change chartLevel L t h D.cutHeight ≤ chartHeight L h (L.place t y)
      rw [chartHeight_apply]
      exact add_le_add_left (show (D.cutHeight:ℝ) ≤ h y from hy) _
  have conn : (L.place t) '' convexHull ℝ (graftBase h D.freeRegion D.baseHeight ∪
      graftSection h (closedOrthant J) D.cutHeight) =
      convexHull ℝ ((L.place t) '' (graftBase h D.freeRegion D.baseHeight ∪
        graftSection h (closedOrthant J) D.cutHeight)) :=
    AffineMap.image_convexHull e.toAffineMap _
  change (graftCap (chartHeight L h) (e '' D.freeRegion) (chartLevel L t h D.baseHeight) ∪
    convexHull ℝ (graftBase (chartHeight L h) (e '' D.freeRegion) (chartLevel L t h D.baseHeight) ∪
      graftSection (chartHeight L h) P₀ (chartLevel L t h D.cutHeight))) ∪
    {x | chartLevel L t h D.cutHeight ≤ chartHeight L h x} = _
  rw [chart_cap_eq,chart_base_eq,chart_section_eq _ _ _ _ cover inside,← image_union,
    ← conn,far,← image_union,← image_union]
  rfl

theorem reflection_image_chart (L : LatticeLinearEquiv J) (v t : J → ℤ) (A : Set (J → ℝ)) :
    L.opposite.place (v-t) '' A = centralReflect v '' (L.place t '' A) := by
  rw [image_image]
  congr 1
  funext x
  exact opposite_chart_place L v t x

theorem PreparedOrthantGraft.opposite_patch (D : PreparedOrthantGraft Q)
    (L : LatticeLinearEquiv J) (v t : J → ℤ)
    (cover : P₀ ⊆ L.place t '' closedOrthant J)
    (inside : L.place t '' graftCorner D.height (closedOrthant J) D.cutHeight ⊆ P₀)
    (cover' : P₀ ⊆ L.opposite.place (v-t) '' closedOrthant J)
    (inside' : L.opposite.place (v-t) '' graftCorner D.height (closedOrthant J) D.cutHeight ⊆ P₀) :
    (D.toGraftSite L.opposite (v-t) cover' inside').patch =
      centralReflect v '' (D.toGraftSite L t cover inside).patch := by
  rw [D.patch_chart,D.patch_chart,reflection_image_chart]

/-- Reflection transports both the cut half-space and its boundary without
changing the arithmetic parameters. -/
theorem opposite_chart_cut_iff [Fintype J] (L : LatticeLinearEquiv J) (v t : J → ℤ)
    (p M : ℕ) (x : J → ℝ) :
    (M:ℝ) ≤ cutHeightOn J p ((L.opposite.place (v-t)).symm (centralReflect v x)) ↔
      (M:ℝ) ≤ cutHeightOn J p ((L.place t).symm x) := by
  have eq : (L.opposite.place (v-t)).symm (centralReflect v x) = (L.place t).symm x := by
    apply (L.opposite.place (v-t)).injective
    rw [AffineEquiv.apply_symm_apply,opposite_chart_place,AffineEquiv.apply_symm_apply]
  rw [eq]

#print axioms PreparedOrthantGraft.opposite_patch
#print axioms opposite_chart_cut_iff
end
end KiwiLean.Wave3_7
