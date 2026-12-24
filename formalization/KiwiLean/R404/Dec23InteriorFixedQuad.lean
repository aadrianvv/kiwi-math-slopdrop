import KiwiLean.R404.TriangularShortcutFixedQuad
import KiwiLean.R404.Dec23FixedQuadFromAccessibleArc

/-! R404 actual pair-test reduction with only the accessible INTERIOR subarc chart.
No arbitrary global endpoint straightening is assumed. The local mathematical
steps are the unchanged physical shortcut and probability arguments. -/
noncomputable section
open Set Filter Function Metric
open scoped BoundedContinuousFunction Topology
namespace KiwiLean.R404.Triangular

theorem EquilateralShortcutLimit.exists_fixed_quad_crossed_by_late_open_tiles_interior
    (straighten : GPSArc.InteriorArcCharts PhysicalPlane)
    {R : ℕ → ℝ} {x y : ℕ → Site} {w : ∀ m, latticeWalkGraph.Walk (x m) (y m)}
    {J : ℕ → ℕ} {a : ℕ → ℝ} {N : ℕ → ℕ} {B γ : ℝ}
    (L : EquilateralShortcutLimit R x y w J a N B γ)
    (ω : ℕ → Config) (hR : ∀ m, 0 < R m) (hγ : 0 < γ)
    {A D : Set PhysicalPlane} (hA : IsClosed A) (hD : IsClosed D)
    (hGap : ∀ u ∈ A, ∀ v ∈ D, 6*γ < dist u v)
    (hx : ∀ m, scaledEquilateral (R m) (x m) ∈ A)
    (hy : ∀ m, scaledEquilateral (R m) (y m) ∈ D)
    (hOpen : ∀ m z, z ∈ (w m).support → z ∈ openSites (ω m)) :
    ∃ Q : ShortcutQuad PhysicalPlane,
      Q.firstSide ⊆ shortcutTargetEnlargement A (5*γ) ∧ Q.lastSide ⊆ shortcutTargetEnlargement D (5*γ) ∧
      ∀ᶠ m in atTop, Q.crossedBy (openEquilateralTiles (R (L.subsequence m)) (ω (L.subsequence m))) := by
  obtain ⟨G,hGU,hGV⟩ := L.exists_arc_between_enlarged_targets hγ hA hD hGap hx hy
  obtain ⟨Q,hQU,hQV,hCross⟩ := exists_fixed_quad_from_interior_chart straighten L.uniform L.bound G
    (isOpen_shortcutTargetEnlargement A (5*γ)) (isOpen_shortcutTargetEnlargement D (5*γ)) hGU hGV
  refine ⟨Q,hQU,hQV,?_⟩
  filter_upwards [hCross] with m ⟨s,t,hst,_⟩
  let k := L.subsequence m
  let F := markedBoundedPath (equilateralPathVertices (R k) (w k)) (w k).length (J k) a N
  exact ⟨F,s,t,F.continuous,hst,fun u _ =>
    markedBoundedPath_mem_openEquilateralTiles (hR k) (w k) (hOpen k) (J k) a N u⟩

#print axioms EquilateralShortcutLimit.exists_fixed_quad_crossed_by_late_open_tiles_interior
end KiwiLean.R404.Triangular
