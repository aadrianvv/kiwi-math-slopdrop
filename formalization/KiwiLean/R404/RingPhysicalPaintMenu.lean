import KiwiLean.R404.RingNativeChart
import KiwiLean.R404.RingPaintMenuBounds

/-! # Finite simultaneous menus of chart-calibrated physical squares

For each index the physical size is the integer part of the midpoint
radius times the conformal radius. Every normalized chart then puts it
in the same prescribed open/closed axial collar. The menu length is
arbitrary and is fixed before making the mesh fine. -/
noncomputable section
namespace KiwiLean.R404.Triangular.PivotalAngle
open Set Filter KiwiLean.R404.RingTransfer KiwiLean.R398.Arm
open KiwiLean.R398.Arm.Transform.Stop KiwiLean.R398.Arm.Transform.Stop.Cardy
open KiwiLean.R398.Arm.Transform.Stop.Peel
open scoped Topology

theorem physical_paint_menu {k : ℕ} (kp : 0 < k) {δ : ℝ} (dp : 0 < δ)
    (fit : δ*(k:ℝ) < 1/2000000000) :
    ∀ᶠ M : ℝ in atTop, ∀ {V : Set Site} (D : DiskMap V), M ≤ radius V → ∀ i < k,
      let a := shoulderLevel δ k i
      let b := shoulderLevel δ k (i+1)
      let n := ⌊((a+b)/2)*radius V⌋₊
      ({w : ℂ | ‖w‖ ≤ 1 ∧ axialValue w < a} ⊆ D.project '' tileRegion (boxAround 0 n)) ∧
      (D.project '' tileRegion (boxAround 0 n) ⊆ {w : ℂ | axialValue w ≤ b}) := by
  filter_upwards [paint_menu_bounds kp dp fit] with M bounds
  intro V D r i ik
  obtain ⟨np,sm,lo,hi⟩ := bounds (radius V) r D.pos i ik
  obtain ⟨inner,outer⟩ := native_paint D np sm
  exact ⟨fun w hw => inner ⟨hw.1,hw.2.trans_le lo⟩,fun w hw => (outer hw).trans hi⟩

#print axioms physical_paint_menu
end KiwiLean.R404.Triangular.PivotalAngle
