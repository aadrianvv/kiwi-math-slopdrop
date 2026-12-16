import KiwiLean.R404.TriangularClosedSideConfinement

/-! Horizontally crossing two rectangles with a vertical crossing of
their overlap gives a horizontal crossing of their union. Iterate
at the exact stride of the shield strips. -/

noncomputable section

open Set
open scoped ENNReal Classical

namespace KiwiLean.R404.Triangular

private theorem latticeAxisRectangle_x_mono {a b c d a' b' : ℤ} (ha : a' ≤ a) (hb : b ≤ b') :
    latticeAxisRectangle a b c d ⊆ latticeAxisRectangle a' b' c d :=
  fun _ hz => ⟨ha.trans hz.1,hz.2.1.trans hb,hz.2.2⟩

private theorem Walk.mono_rectangle_x {U : Set Site} {a b c d a' b' : ℤ} {u v : Site}
    (h : Walk (U ∩ latticeAxisRectangle a b c d) u v) (ha : a' ≤ a) (hb : b ≤ b') :
    Walk (U ∩ latticeAxisRectangle a' b' c d) u v :=
  h.mono (inter_subset_inter_right U (latticeAxisRectangle_x_mono ha hb))

/-- The overlap crossing gives a common connector. Trim the two
horizontal crossings inside the components reachable from their
original left endpoints, retaining the needed connections. -/
theorem horizontal_crossings_glue_overlap (hPlanar : LatticeRectangleCrossingsIntersect)
    {U : Set Site} {a b c d a' b' : ℤ} (ha : a ≤ a') (hOverlap : a' < b)
    (hb : b ≤ b') (hcd : c < d)
    (hLeft : horizontalAxisCrossing U a b c d) (hRight : horizontalAxisCrossing U a' b' c d)
    (hVertical : verticalAxisCrossing U a' b c d) :
    horizontalAxisCrossing U a b' c d := by
  obtain ⟨u,v,hu,hv,hL⟩ := hLeft
  obtain ⟨x,y,hx,hy,hR⟩ := hRight
  obtain ⟨s,t,hs,ht,hVert⟩ := hVertical
  let A := {z | Walk (U ∩ latticeAxisRectangle a b c d) u z}
  let B := {z | Walk (U ∩ latticeAxisRectangle a' b' c d) x z}
  have hwA₀ : Walk ((U ∩ latticeAxisRectangle a b c d) ∩ A) u v :=
    hL.restrict_of_component (fun _ hz => hz)
  have hwB₀ : Walk ((U ∩ latticeAxisRectangle a' b' c d) ∩ B) x y :=
    hR.restrict_of_component (fun _ hz => hz)
  have hwA : Walk A u v := hwA₀.mono Set.inter_subset_right
  have hwB : Walk B x y := hwB₀.mono Set.inter_subset_right
  have hS (z) (hz : z ∈ A) : c ≤ z.2 ∧ z.2 ≤ d :=
    (Walk.target_mem (show Walk (U ∩ latticeAxisRectangle a b c d) u z from hz)).2.2.2
  have hT (z) (hz : z ∈ B) : c ≤ z.2 ∧ z.2 ≤ d :=
    (Walk.target_mem (show Walk (U ∩ latticeAxisRectangle a' b' c d) x z from hz)).2.2.2
  have HA : A ⊆ A ∩ {z | c ≤ z.2 ∧ z.2 ≤ d} := fun z hz => ⟨hz,hS z hz⟩
  have HB : B ⊆ B ∩ {z | c ≤ z.2 ∧ z.2 ≤ d} := fun z hz => ⟨hz,hT z hz⟩
  have h₁ := hwA.mono HA
  have h₂ := hwB.mono HB
  obtain ⟨u₁,v₁,hu₁,hv₁,H₁⟩ := h₁.cross_rectangle_horizontal hOverlap.le (hu.trans_le ha) hv.ge
  obtain ⟨u₂,v₂,hu₂,hv₂,H₂⟩ := h₂.cross_rectangle_horizontal hOverlap.le hx.le (hb.trans_eq hy.symm)
  obtain ⟨z,hZA,hZV⟩ := hPlanar a' b c d A U u₁ v₁ s t hOverlap hcd hu₁ hv₁ hs ht H₁ hVert
  obtain ⟨w,hWB,hWV⟩ := hPlanar a' b c d B U u₂ v₂ s t hOverlap hcd hu₂ hv₂ hs ht H₂ hVert
  have hUZ : Walk (U ∩ latticeAxisRectangle a b c d) u z := hZA.target_mem.1
  have hXW : Walk (U ∩ latticeAxisRectangle a' b' c d) x w := hWB.target_mem.1
  have hU₀ := hUZ.mono_rectangle_x le_rfl hb
  have hU₁ := hZV.symm.mono_rectangle_x ha hb
  have hU₂ := hWV.mono_rectangle_x ha hb
  have hU₃ := hXW.symm.mono_rectangle_x ha le_rfl
  have hU₄ := hR.mono_rectangle_x ha le_rfl
  exact ⟨u,y,hu,hy,(((hU₀.trans hU₁).trans hU₂).trans hU₃).trans hU₄⟩

/-- N+1 widths of 2s, spaced by s, and N vertical connectors. -/
theorem horizontal_tiled_strip_crossing (hPlanar : LatticeRectangleCrossingsIntersect)
    {U : Set Site} {a s c d : ℤ} (hs : 0 < s) (hcd : c < d) {N : ℕ}
    (hH : ∀ j : Fin (N+1),
      horizontalAxisCrossing U (a+(j.val:ℤ)*s) (a+((j.val:ℤ)+2)*s) c d)
    (hV : ∀ j : Fin N,
      verticalAxisCrossing U (a+((j.val:ℤ)+1)*s) (a+((j.val:ℤ)+2)*s) c d) :
    horizontalAxisCrossing U a (a+((N:ℤ)+2)*s) c d := by
  induction N with
  | zero =>
    simpa using hH (0 : Fin 1)
  | succ N ih =>
    have hStart := ih (fun j => hH j.castSucc) (fun j => hV j.castSucc)
    have hLast := hH (Fin.last (N+1))
    have hConnect := hV (Fin.last N)
    have H := horizontal_crossings_glue_overlap hPlanar
      (show a ≤ a+((N:ℤ)+1)*s by
        have hN : 0 ≤ (N:ℤ)+1 := by positivity
        have HP := mul_nonneg hN hs.le
        omega)
      (show a+((N:ℤ)+1)*s < a+((N:ℤ)+2)*s by linarith only [hs])
      (show a+((N:ℤ)+2)*s ≤ a+(((N+1:ℕ):ℤ)+2)*s by push_cast; linarith only [hs])
      hcd hStart hLast hConnect
    exact H

#print axioms horizontal_tiled_strip_crossing

end KiwiLean.R404.Triangular

