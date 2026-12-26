import KiwiLean.R404.Dec26OrdinaryEnclosingRoom
import KiwiLean.R404.Dec26OrdinaryJordanTrace

/-! Source-facing construction: the finite set is literally the sites in
the bounded side of the selected dual contour; the cluster theorem only
supplies a list at the physical cutoff. A parametrized approximation of
the contour gives the geometry, independently of the component field. -/
noncomputable section
namespace KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment.Seam.IntegerBags
open Set Filter MeasureTheory
open scoped Topology

def EnclosingHexList.of_selected_curves {Ω A B : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (F : ℕ → Ω → Config) (a b : ℝ × ℝ) (col : Bool)
    (U : ℕ → Set Plane) (op : ∀ n, IsOpen (U n))
    (fv : ∀ n, (scaled (mesh n) ⁻¹' U n).Finite)
    (inside : ∀ᶠ n in atTop, axialAt (mesh n) ⁻¹' (Ioo a.1 b.1 ×ˢ Ioo a.2 b.2) ⊆ scaled (mesh n) ⁻¹' U n)
    (γ : ℕ → A → Plane) (boundary : B → Plane) (edges : ∀ n, frontier (U n) ⊆ range (γ n))
    (wall : range boundary ⊆ frontier (nativeAxes ⁻¹' (Ioo a.1 b.1 ×ˢ Ioo a.2 b.2)))
    (close : ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∃ f : A → B, ∀ t, dist (γ n t) (boundary (f t)) < ε)
    (list : FullTileList μ F mesh mesh_pos (fun n => scaled (mesh n) ⁻¹' U n) fv col (1/8)) :
    EnclosingHexList μ F a b col where
  sites := fun n => scaled (mesh n) ⁻¹' U n
  finite := fv
  encloses := inside
  boundary := dual_near_limit_trace mesh mesh_pos mesh_inf U op _
    (directed_of_parameter_correspondence γ boundary U _ edges wall close)
  list := list

#print axioms EnclosingHexList.of_selected_curves
end KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment.Seam.IntegerBags
end
