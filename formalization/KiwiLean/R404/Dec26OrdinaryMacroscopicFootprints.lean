import KiwiLean.R404.Dec26PhysicalTileCloud
import KiwiLean.R404.RingSpanningGeometry

/-! The cutoff is the Cartesian diameter of the ENTIRE closed hexagon
union. In particular a center-only diameter threshold is not substituted.
A component that survives that literal cutoff must leave its coarse box. -/
noncomputable section
namespace KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment.Seam.IntegerBags
open Set Metric TopologicalSpace RimRead.CCKRoom
open KiwiLean.R398.Arm.Transform.Stop.Peel
open scoped ENNReal Classical

theorem footprint_in_box {R:ℝ} (p:0<R) (W:Set Site) (a c:Site) (t:ℕ)
    (has: component W a ⊆ boxAround c t) :
    diam (footprint (cartTile R) W a) ≤ 2*((2*(t:ℝ)+1)/R) := by
  apply diam_le_of_subset_closedBall (by positivity) (x:=cartCenter R c)
  intro x hx
  obtain ⟨i,hi,hx⟩:=mem_iUnion₂.mp hx
  have rad : siteRadius (i-c) ≤ t := has hi
  have scaledle : dist (cartCenter R i) (cartCenter R c) ≤ 2*(t:ℝ)/R := by
    rw [←cart_scaled,←cart_scaled]
    apply (cart_bound ..).trans
    rw [dist_scaled_eq p]
    exact div_le_div_of_nonneg_right ((euclideanRadius_le_two_siteRadius _).trans
      (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr rad) zero_le_two)) p.le
  calc dist x (cartCenter R c) ≤ dist x (cartCenter R i)+dist (cartCenter R i) (cartCenter R c) :=
         dist_triangle _ _ _
       _ ≤ (2/3:ℝ)*R⁻¹ + 2*(t:ℝ)/R := add_le_add (cart_tile_close p i _ hx) scaledle
       _ ≤ (2*(t:ℝ)+1)/R := by
         rw [← div_eq_mul_inv,←add_div]
         exact div_le_div_of_nonneg_right (by linarith) p.le

theorem grid_counts_literal_footprints {R:ℝ} (p:0<R) (V:Set Site) (fin:V.Finite)
    (ω:Config) (d:ℝ) (C:Finset Site) (r t:ℕ)
    (cover:∀i∈V,∃c∈C,i∈boxAround c r) (small:2*((2*(t:ℝ)+1)/R)<d) :
    (realTileBag p (openSites ω∩V) (fin.subset inter_subset_right) d).carrier.ncard ≤
    (C.biUnion fun c=>spanningPieces V (boxAround c r) (boxAround c t)ᶜ (openSites ω) fin).card := by
  let W := openSites ω∩V
  let S := C.biUnion fun c=>spanningPieces V (boxAround c r) (boxAround c t)ᶜ (openSites ω) fin
  let B : Set (NonemptyCompacts (ℝ×ℝ)) := (realTileBag p W (fin.subset inter_subset_right) d).carrier
  have lift (F : NonemptyCompacts (ℝ×ℝ)) (hF:F∈B) :
      ∃ U∈S,(F:Set (ℝ×ℝ))=⋃i∈U,cartTile R i := by
    rcases hF with ⟨⟨a,ha⟩,rfl⟩
    obtain ⟨c,hc,inner⟩:=cover a ha.1.2
    have leave : ∃y∈component W a,y∉boxAround c t := by
      by_contra! h
      exact small.not_ge (ha.2.trans (footprint_in_box p W a c t h))
    obtain ⟨y,hy,away⟩:=leave
    refine ⟨rimPiece W a,Finset.mem_biUnion.mpr ⟨c,hc,?_⟩,rfl⟩
    apply Finset.mem_filter.mpr
    exact ⟨Finset.mem_image.mpr ⟨a,fin.mem_toFinset.mpr ha.1.2,rfl⟩,
      ⟨a,Walk.refl ha.1,inner⟩,y,hy,away⟩
  let pick (F : NonemptyCompacts (ℝ×ℝ)) : Set Site :=
    if h:F∈B then (lift F h).choose else ∅
  have spec (F) (h:F∈B) : pick F∈S ∧ (F:Set (ℝ×ℝ))=⋃i∈pick F,cartTile R i := by
    rw [show pick F=(lift F h).choose by simp [pick,h]]
    exact (lift F h).choose_spec
  change B.ncard ≤ S.card
  rw [← Set.ncard_coe_finset S]
  apply Set.ncard_le_ncard_of_injOn pick (fun F h => (spec F h).1)
  intro F hF G hG eq
  apply SetLike.ext'
  rw [(spec F hF).2,(spec G hG).2,eq]

#print axioms footprint_in_box
#print axioms grid_counts_literal_footprints
end KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment.Seam.IntegerBags
end

