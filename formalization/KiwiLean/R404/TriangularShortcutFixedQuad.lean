import KiwiLean.R404.ShortcutFixedQuad
import KiwiLean.R404.TriangularShortcutVoronoiPaths
import KiwiLean.R404.TriangularShortcutGoodCompactness

/-! R404 SHORTCUTS §4: actual discrete success, outside the constructed
small exceptional events, supplies one fixed quad crossed in the
literal union of open equilateral tiles along a subsequence. -/

noncomputable section

open Set Filter Function Metric
open scoped BoundedContinuousFunction Topology

namespace KiwiLean.R404.Triangular

def shortcutTargetEnlargement (A : Set PhysicalPlane) (r : ℝ) : Set PhysicalPlane :=
  {u | ∃ v ∈ A, dist u v < r}

theorem isOpen_shortcutTargetEnlargement (A : Set PhysicalPlane) (r : ℝ) :
    IsOpen (shortcutTargetEnlargement A r) := by
  convert (isOpen_iUnion (fun v => isOpen_iUnion (fun _ : v ∈ A => isOpen_ball (x := v) (ε := r)))) using 1
  ext u
  simp only [shortcutTargetEnlargement,mem_ofPred_eq,mem_iUnion,mem_ball]
  constructor <;> rintro ⟨v,hv,hd⟩ <;> exact ⟨v,hv,hd⟩

theorem EquilateralShortcutLimit.exists_fixed_quad_crossed_by_late_open_tiles
    (straighten : ShortcutArcStraightening PhysicalPlane)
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
  obtain ⟨Q,hQU,hQV,hCross⟩ := exists_fixed_quad_crossed_by_late_approximants straighten L.uniform L.bound G
    (isOpen_shortcutTargetEnlargement A (5*γ)) (isOpen_shortcutTargetEnlargement D (5*γ)) hGU hGV
  refine ⟨Q,hQU,hQV,?_⟩
  filter_upwards [hCross] with m ⟨s,t,hst,_⟩
  let k := L.subsequence m
  let F := markedBoundedPath (equilateralPathVertices (R k) (w k)) (w k).length (J k) a N
  exact ⟨F,s,t,F.continuous,hst,fun u _ =>
    markedBoundedPath_mem_openEquilateralTiles (hR k) (w k) (hOpen k) (J k) a N u⟩

/-- Literal §4 deterministic implication on the constructed uniformly
high-probability events. The quad can depend on the sequence, but no
longer depends on the mesh along the selected subsequence. -/
theorem exists_equilateral_quad_good_events
    (straighten : ShortcutArcStraightening PhysicalPlane)
    (p : ℝ → Set.Icc (0 : ℝ) 1) {W Wguard γ q C β ε : ℝ}
    (hW : 0 < W) (hWguard : W < Wguard) (hγ : 0 < γ) (hq : 0 < q) (hq₁ : q ≤ 1)
    (hC : 0 ≤ C) (hβ : 0 < β) (hε : 0 < ε) (raw : ShortcutPublishedInputs p q C β)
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
  obtain ⟨bad,R₀,J,N,hR₀,hBad,_,hGood⟩ := exists_equilateral_compact_good_events p hW hWguard hγ
    hq hq₁ hC hβ hε raw
  refine ⟨bad,R₀,hR₀,hBad,?_⟩
  intro R ω x y hR hPos hOk hx hy hPaths
  obtain ⟨v,hv,⟨L⟩⟩ := hGood R ω x y hR hPos hOk hPaths
  obtain ⟨Q,hQU,hQV,hCross⟩ := L.exists_fixed_quad_crossed_by_late_open_tiles straighten ω
    (fun m => hR₀.trans_le (hPos m)) hγ hA hD hGap hx hy (fun m z hz => ((hv m).2 z hz).1)
  exact ⟨Q,L.subsequence,L.strict,hQU,hQV,hCross⟩

#print axioms EquilateralShortcutLimit.exists_fixed_quad_crossed_by_late_open_tiles
#print axioms exists_equilateral_quad_good_events

end KiwiLean.R404.Triangular
