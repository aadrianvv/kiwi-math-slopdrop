import KiwiLean.R404.Dec25CorridorCornerTails
import KiwiLean.R404.Dec25CorridorArmWires

/-! Except on one universal unconditioned event, every cyclic four-arm
read between the two physical boundaries extends through the free core. -/
noncomputable section
namespace KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment.Seam.Arms
open Set MeasureTheory Clock
open KiwiLean.R398.Arm (critical)
open scoped Classical

theorem inner_order_corner_error {ε:ℝ}(p:0<ε):
    ∃B:ℕ,1≤B ∧ ∀{R:ℝ}{s:ℕ},2*((s:ℝ)+2+B)<R→
      ∃E:Set Config,MeasurableSet E ∧ (siteLaw critical).real E≤ε ∧
        {u:Config|Nonempty (InnerOrdered s {q|R≤euclideanRadius q} u)}⊆
         freeHole s {q|R≤euclideanRadius q}∪E :=by
  obtain ⟨B,hB,price⟩:=microscopic_corner_tails p
  refine ⟨B,hB,fun {R s} wide=>?_⟩
  obtain ⟨E,m,small,h⟩:=price wide
  refine ⟨E,m,small,?_⟩
  rintro u ⟨A⟩
  by_cases bad:u∈E
  · exact Or.inr bad
  exact Or.inl (ordered_free_fill A (h u A bad))

#print axioms inner_order_corner_error
end KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment.Seam.Arms
end

