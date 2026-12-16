import KiwiLean.R404.TriangularCanonicalGoodRecords
import KiwiLean.R404.TriangularTiledStripCrossing

/-! R404 §8, the exact literal closed rectangles provide four
closed side crossings. Glue top/bottom pieces only in their actual
overlaps, and use the literal vertical end tests unchanged. -/

noncomputable section

open Set Finset
open scoped ENNReal Classical BigOperators

namespace KiwiLean.R404.Triangular

private theorem literalShieldClosedTest_sites (k l : ℕ) (i : ShieldClosedIndex) :
    (↑(literalShieldClosedTest k l i).sites : Set Site) = shieldClosedWindow k l i :=
  Set.Finite.coe_toFinset _

private theorem literalShieldClosedTest_forward {k l : ℕ} {i : ShieldClosedIndex} {ω : Config}
    (h : ω ∈ (literalShieldClosedTest k l i).event) :
    ∃ x ∈ shieldClosedStart k l i, ∃ y ∈ shieldClosedEnd k l i,
      Walk (closedSites ω ∩ shieldClosedWindow k l i) x y := by
  obtain ⟨x,hx,y,hy,hW⟩ := h
  refine ⟨x,hx,y,hy,?_⟩
  rw [← literalShieldClosedTest_sites]
  exact hW

private def longLabel (top : Bool) (j : ℤ) : ShieldClosedIndex := (if top then 0 else 1,j)
private def overlapLabel (top : Bool) (j : ℤ) : ShieldClosedIndex := (if top then 2 else 3,j)
private def stripLower (l : ℕ) (top : Bool) : ℤ := if top then 4*(l:ℤ) else -6*(l:ℤ)
private def stripUpper (l : ℕ) (top : Bool) : ℤ := if top then 6*(l:ℤ) else -4*(l:ℤ)
private def stripX (l : ℕ) (j : ℤ) : ℤ := -6*(l:ℤ)+j*(2*(l:ℤ))

private theorem longWindow_eq (k l : ℕ) (top : Bool) (j : ℤ) :
    shieldClosedWindow k l (longLabel top j) =
      latticeAxisRectangle (stripX l j) (stripX l (j+2)) (stripLower l top) (stripUpper l top) := by
  have H₁ : (2*j-4-2)*(l:ℤ) = stripX l j := by unfold stripX; ring
  have H₂ : (2*j-4+2)*(l:ℤ) = stripX l (j+2) := by unfold stripX; ring
  cases top
  · change shieldWindow l (2*j-4-2) (2*j-4+2) (-6) (-4) = _
    simp [shieldWindow,latticeAxisRectangle,stripLower,stripUpper,H₁,H₂]
  · change shieldWindow l (2*j-4-2) (2*j-4+2) 4 6 = _
    simp [shieldWindow,latticeAxisRectangle,stripLower,stripUpper,H₁,H₂]

private theorem overlapWindow_eq (k l : ℕ) (top : Bool) (j : ℤ) :
    shieldClosedWindow k l (overlapLabel top j) =
      latticeAxisRectangle (stripX l (j+1)) (stripX l (j+2)) (stripLower l top) (stripUpper l top) := by
  have H₁ : (2*j-3-1)*(l:ℤ) = stripX l (j+1) := by unfold stripX; ring
  have H₂ : (2*j-3+1)*(l:ℤ) = stripX l (j+2) := by unfold stripX; ring
  cases top
  · change shieldWindow l (2*j-3-1) (2*j-3+1) (-6) (-4) = _
    simp [shieldWindow,latticeAxisRectangle,stripLower,stripUpper,H₁,H₂]
  · change shieldWindow l (2*j-3-1) (2*j-3+1) 4 6 = _
    simp [shieldWindow,latticeAxisRectangle,stripLower,stripUpper,H₁,H₂]

private theorem closedLong_forward {k l : ℕ} (top : Bool) (j : ℤ) {ω : Config}
    (h : ω ∈ (literalShieldClosedTest k l (longLabel top j)).event) :
    horizontalAxisCrossing (closedSites ω) (stripX l j) (stripX l (j+2))
      (stripLower l top) (stripUpper l top) := by
  obtain ⟨x,hx,y,hy,hW⟩ := literalShieldClosedTest_forward h
  rw [longWindow_eq] at hW
  have hX : x.1 = (2*j-4-2)*(l:ℤ) := by cases top <;> exact hx
  have hY : y.1 = (2*j-4+2)*(l:ℤ) := by cases top <;> exact hy
  exact ⟨x,y,hX.trans (by unfold stripX; ring),hY.trans (by unfold stripX; ring),hW⟩

private theorem closedOverlap_forward {k l : ℕ} (top : Bool) (j : ℤ) {ω : Config}
    (h : ω ∈ (literalShieldClosedTest k l (overlapLabel top j)).event) :
    verticalAxisCrossing (closedSites ω) (stripX l (j+1)) (stripX l (j+2))
      (stripLower l top) (stripUpper l top) := by
  obtain ⟨x,hx,y,hy,hW⟩ := literalShieldClosedTest_forward h
  rw [overlapWindow_eq] at hW
  have hX : x.2 = stripLower l top := by cases top <;> exact hx
  have hY : y.2 = stripUpper l top := by cases top <;> exact hy
  exact ⟨x,y,hX,hY,hW⟩

private theorem longLabel_mem {k : ℕ} (top : Bool) {j : ℤ} (hj : 0 ≤ j) (hJ : j ≤ 4*(k:ℤ)+4) :
    longLabel top j ∈ shieldClosedIndices k := by
  refine Finset.mem_union.mpr (.inl (Finset.mem_union.mpr (.inl (Finset.mem_product.mpr ⟨?_,Finset.mem_Icc.mpr ⟨hj,hJ⟩⟩))))
  cases top <;> simp [longLabel]

private theorem overlapLabel_mem {k : ℕ} (top : Bool) {j : ℤ} (hj : 0 ≤ j) (hJ : j ≤ 4*(k:ℤ)+3) :
    overlapLabel top j ∈ shieldClosedIndices k := by
  refine Finset.mem_union.mpr (.inl (Finset.mem_union.mpr (.inr (Finset.mem_product.mpr ⟨?_,Finset.mem_Icc.mpr ⟨hj,hJ⟩⟩))))
  cases top <;> simp [overlapLabel]

private theorem canonicalClosed_horizontal (hPlanar : LatticeRectangleCrossingsIntersect)
    {k l : ℕ} (hl : 0 < l) {ω : Config} (h : ω ∈ canonicalShieldEvent k l) (top : Bool) :
    horizontalAxisCrossing (closedSites ω) (-6*(l:ℤ)) ((8*(k:ℤ)+6)*(l:ℤ))
      (stripLower l top) (stripUpper l top) := by
  let L := (l:ℤ)
  let N := 4*k+4
  have hL : 0 < L := by change 0 < (l:ℤ); exact_mod_cast hl
  have hOrder : stripLower l top < stripUpper l top := by
    cases top <;> dsimp [stripLower,stripUpper] <;> exact (by omega)
  have get (i : ShieldClosedIndex) (hi : i ∈ shieldClosedIndices k) :
      ω ∈ (literalShieldClosedTest k l i).event := Set.mem_iInter.mp (Set.mem_iInter.mp h.2 i) hi
  have H (j : Fin (N+1)) : horizontalAxisCrossing (closedSites ω) (-6*L+(j.val:ℤ)*(2*L))
      (-6*L+((j.val:ℤ)+2)*(2*L)) (stripLower l top) (stripUpper l top) :=
    closedLong_forward top (j.val:ℤ) (get _ (longLabel_mem top (by omega) (by have HJ := j.isLt; dsimp [N] at HJ; omega)))
  have V (j : Fin N) : verticalAxisCrossing (closedSites ω) (-6*L+((j.val:ℤ)+1)*(2*L))
      (-6*L+((j.val:ℤ)+2)*(2*L)) (stripLower l top) (stripUpper l top) :=
    closedOverlap_forward top (j.val:ℤ) (get _ (overlapLabel_mem top (by omega) (by have HJ := j.isLt; dsimp [N] at HJ; omega)))
  have hC := horizontal_tiled_strip_crossing hPlanar (show 0 < 2*L by omega) hOrder H V
  have hEnd : -6*L+((N:ℤ)+2)*(2*L) = (8*(k:ℤ)+6)*L := by dsimp [N]; ring
  rw [hEnd] at hC
  exact hC

private theorem closedEnd_left_forward {k l : ℕ} {ω : Config}
    (h : ω ∈ (literalShieldClosedTest k l (4,0)).event) :
    verticalAxisCrossing (closedSites ω) (-6*(l:ℤ)) (-4*(l:ℤ)) (-6*(l:ℤ)) (6*(l:ℤ)) := by
  obtain ⟨x,hx,y,hy,hw⟩ := literalShieldClosedTest_forward h
  have H : shieldClosedWindow k l (4,0) =
      latticeAxisRectangle (-6*(l:ℤ)) (-4*(l:ℤ)) (-6*(l:ℤ)) (6*(l:ℤ)) := rfl
  rw [H] at hw
  have hX : x.2 = -6*(l:ℤ) := hx
  have hY : y.2 = 6*(l:ℤ) := hy
  exact ⟨x,y,hX,hY,hw⟩

private theorem closedEnd_right_forward {k l : ℕ} {ω : Config}
    (h : ω ∈ (literalShieldClosedTest k l (5,0)).event) :
    verticalAxisCrossing (closedSites ω) ((8*(k:ℤ)+4)*(l:ℤ)) ((8*(k:ℤ)+6)*(l:ℤ)) (-6*(l:ℤ)) (6*(l:ℤ)) := by
  obtain ⟨x,hx,y,hy,hw⟩ := literalShieldClosedTest_forward h
  have H : shieldClosedWindow k l (5,0) =
      latticeAxisRectangle ((8*(k:ℤ)+4)*(l:ℤ)) ((8*(k:ℤ)+6)*(l:ℤ)) (-6*(l:ℤ)) (6*(l:ℤ)) := by
    change shieldWindow l (0+8*(k:ℤ)+5-1) (0+8*(k:ℤ)+5+1) (-6) 6 = _
    rw [show 0+8*(k:ℤ)+5-1 = 8*(k:ℤ)+4 by ring,
      show 0+8*(k:ℤ)+5+1 = 8*(k:ℤ)+6 by ring]
    rfl
  rw [H] at hw
  have hX : x.2 = -6*(l:ℤ) := hx
  have hY : y.2 = 6*(l:ℤ) := hy
  exact ⟨x,y,hX,hY,hw⟩

theorem canonicalShield_closed_sides (hPlanar : LatticeRectangleCrossingsIntersect)
    {k l : ℕ} (hl : 0 < l) {ω : Config} (h : ω ∈ canonicalShieldEvent k l) :
    ShieldClosedSides k l ω := by
  have h₁ : ((4,0) : ShieldClosedIndex) ∈ shieldClosedIndices k :=
    Finset.mem_union.mpr (.inr (by simp))
  have h₂ : ((5,0) : ShieldClosedIndex) ∈ shieldClosedIndices k :=
    Finset.mem_union.mpr (.inr (by simp))
  exact ⟨canonicalClosed_horizontal hPlanar hl h true,canonicalClosed_horizontal hPlanar hl h false,
    closedEnd_left_forward (Set.mem_iInter.mp (Set.mem_iInter.mp h.2 _) h₁),
    closedEnd_right_forward (Set.mem_iInter.mp (Set.mem_iInter.mp h.2 _) h₂)⟩

theorem shieldConfinement_of_rectangle_intersection
    (hPlanar : LatticeRectangleCrossingsIntersect) {k l : ℕ} (hl : 0 < l) :
    ∀ ω ∈ canonicalShieldEvent k l, originCluster ω ⊆ reservoirShieldRectangle k l := by
  intro ω hω
  exact originCluster_subset_rectangle_of_closed_sides hPlanar hl (canonicalShield_closed_sides hPlanar hl hω)

#print axioms shieldConfinement_of_rectangle_intersection

end KiwiLean.R404.Triangular

