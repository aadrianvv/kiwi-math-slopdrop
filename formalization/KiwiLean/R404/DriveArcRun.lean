import KiwiLean.R404.DriveArcLaw
import KiwiLean.R404.QuadRunHeight

/-! A point shared by two exterior labels on the edge of a tile domain
is a genuine lattice corner. -/
namespace KiwiLean.R404.Triangular.Drive
open KiwiLean.R398.Arm KiwiLean.R398.Arm.Transform.Stop
open Peel Cardy Set MeasureTheory Filter Real
open scoped Topology Classical
noncomputable section
open Metric QuadLimit Boundary
namespace Rhombus
open Square

namespace ArcRead

theorem junction {V W : Set Site} (a : Arc.Wall V W)
    {z : ℂ} (h : z ∈ Arc.joins V W) : Corner z := by
  obtain ⟨f,s,t⟩ := h
  rw [frontier_tiles] at f
  obtain ⟨x,hx,p⟩ := mem_union.mp f.1
  obtain ⟨y,hy,q⟩ := mem_union.mp s
  obtain ⟨u,hu,r⟩ := mem_union.mp t
  have ne : x ≠ y := fun e => a.out hy (e ▸ hx)
  have nx : x ≠ u := fun e => hu.1 (e ▸ hx)
  have ny : y ≠ u := fun e => hu.2 (e ▸ hy)
  intro i j
  by_cases b : x ≠ i ∧ x ≠ j
  · exact ⟨x,b.1,b.2,p⟩
  by_cases c : y ≠ i ∧ y ≠ j
  · exact ⟨y,c.1,c.2,q⟩
  exact ⟨u,by grind,by grind,r⟩

def col (l h : ℕ → ℤ) (n : ℕ) := column true n (l n) (h n)

#print axioms junction

end ArcRead

end Rhombus

end
end KiwiLean.R404.Triangular.Drive
