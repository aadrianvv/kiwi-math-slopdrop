import KiwiLean.R404.TriangularShortcutUnitComparison
import KiwiLean.R404.Dec23InteriorFixedQuad

/-! R404 actual pair-test reduction with only the accessible INTERIOR subarc chart.
No arbitrary global endpoint straightening is assumed. The local mathematical
steps are the unchanged physical shortcut and probability arguments. -/
noncomputable section
open Set Filter Function SimpleGraph MeasureTheory ProbabilityTheory
open scoped ENNReal BoundedContinuousFunction Topology symmDiff
namespace KiwiLean.R404.Triangular

theorem exists_equilateral_quad_good_events_of_unit_interior
    (straighten : GPSArc.InteriorArcCharts PhysicalPlane)
    (p : ℝ → Set.Icc (0 : ℝ) 1) {W Wguard γ q C β ε : ℝ}
    (hW : 0 < W) (hWguard : W < Wguard) (hγ : 0 < γ) (hq : 0 < q) (hq₁ : q ≤ 1)
    (hC : 0 ≤ C) (hβ : 0 < β) (hε : 0 < ε) (raw : ShortcutUnitPublishedInputs p q C β)
    {A D : Set PhysicalPlane} (hA : IsClosed A) (hD : IsClosed D)
    (hGap : ∀ u ∈ A, ∀ v ∈ D, 6*γ < dist u v) :
    ∃ (bad : ℝ → Set Config) (R₀ : ℝ), 0 < R₀ ∧
      (∀ R ≥ R₀, (siteLaw (p R)).real (bad R) ≤ ε) ∧
      ∀ (R : ℕ → ℝ) (ω : ℕ → Config) (x y : ℕ → Site),
        Tendsto R atTop atTop → (∀ m, R₀ ≤ R m) → (∀ m, ω m ∉ bad (R m)) →
        (∀ m, scaledEquilateral (R m) (x m) ∈ A) → (∀ m, scaledEquilateral (R m) (y m) ∈ D) →
        (∀ m, ∃ w : latticeWalkGraph.Walk (x m) (y m), w.IsPath ∧
          ∀ z ∈ w.support, z ∈ openSites (ω m) ∧ ‖scaledEquilateral (R m) z‖ ≤ W) →
        ∃ (Q : ShortcutQuad PhysicalPlane) (φ : ℕ → ℕ), StrictMono φ ∧
          Q.firstSide ⊆ shortcutTargetEnlargement A (5*γ) ∧ Q.lastSide ⊆ shortcutTargetEnlargement D (5*γ) ∧
          ∀ᶠ m in atTop, Q.crossedBy (openEquilateralTiles (R (φ m)) (ω (φ m))) := by
  obtain ⟨bad,R₀,J,N,hR₀,hBad,_,hGood⟩ := exists_equilateral_compact_good_events_of_unit p hW hWguard hγ
    hq hq₁ hC hβ hε raw
  refine ⟨bad,R₀,hR₀,hBad,?_⟩
  intro R ω x y hR hPos hOk hx hy hPaths
  obtain ⟨v,hv,⟨L⟩⟩ := hGood R ω x y hR hPos hOk hPaths
  obtain ⟨Q,hQU,hQV,hCross⟩ := L.exists_fixed_quad_crossed_by_late_open_tiles_interior straighten ω
    (fun m => hR₀.trans_le (hPos m)) hγ hA hD hGap hx hy (fun m z hz => ((hv m).2 z hz).1)
  exact ⟨Q,L.subsequence,L.strict,hQU,hQV,hCross⟩

#print axioms exists_equilateral_quad_good_events_of_unit_interior
end KiwiLean.R404.Triangular
