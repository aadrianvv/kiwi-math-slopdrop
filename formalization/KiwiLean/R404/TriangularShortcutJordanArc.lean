import KiwiLean.R404.ShortcutArcQuotient
import KiwiLean.R404.ShortcutTrimInterval
import KiwiLean.R404.TriangularShortcutCompactLimit

/-! R404 SHORTCUTS §4: actual trimmed Jordan arcs for the uniform limits
of simplified triangular paths. Their endpoint margins are relative
to the original two targets, even when the actual endpoint sites vary. -/

noncomputable section

open Set Filter Function TopologicalSpace
open scoped BoundedContinuousFunction Topology

namespace KiwiLean.R404

structure ShortcutTrimmedArc {X : Type*} [MetricSpace X]
    (g : ShortcutTime →ᵇ X) (γ : ℝ) where
  start : ShortcutTime
  stop : ShortcutTime
  proper : start < stop
  arc : C(unitInterval, X)
  injective : Injective arc
  parameter : C(Icc start stop, unitInterval)
  nondecreasing : Monotone parameter
  surjective : Surjective parameter
  first_parameter : parameter ⟨start,le_rfl,proper.le⟩ = 0
  last_parameter : parameter ⟨stop,proper.le,le_rfl⟩ = 1
  factor : ∀ t, arc (parameter t) = g t.val
  first_margin : dist (arc 0) (g shortcutStart) = 3*γ
  last_margin : dist (arc 1) (g shortcutEnd) = 3*γ

theorem exists_shortcutTrimmedArc {X : Type*} [MetricSpace X] [SeparableSpace X]
    (g : ShortcutTime →ᵇ X) {γ : ℝ} (hγ : 0 < γ)
    (hSep : 6*γ < dist (g shortcutStart) (g shortcutEnd))
    (hNo : ∀ {s t u : ShortcutTime}, g s = g t → 2*γ < dist (g s) (g shortcutStart) →
      2*γ < dist (g s) (g shortcutEnd) → s ≤ u → u ≤ t → g u = g s) :
    Nonempty (ShortcutTrimmedArc g γ) := by
  obtain ⟨s,t,hst,hs,ht,hne,hFar⟩ := exists_shortcutTrimInterval g hγ hSep
  let T := Icc s t
  let : Fact (s ≤ t) := ⟨hst.le⟩
  let : CompactSpace T := isCompact_iff_compactSpace.mp isClosed_Icc.isCompact
  let : ConnectedSpace T := isConnected_iff_connectedSpace.mp (isConnected_shortcutTime_Icc hst.le)
  let f (u : T) := g u.val
  have hc : Continuous f := g.continuous.comp continuous_subtype_val
  obtain ⟨A⟩ := exists_shortcutArcParam f hc hne (fun {x y u} h hxu huy =>
    hNo h (hFar _ x.property).1 (hFar _ x.property).2 hxu huy)
  have he₀ := A.eval (⊥ : T)
  have he₁ := A.eval (⊤ : T)
  rw [A.initial] at he₀
  rw [A.terminal] at he₁
  refine ⟨⟨s,t,hst,A.arc,A.injective,A.parameter,A.monotone,A.surjective,A.initial,A.terminal,A.eval,?_,?_⟩⟩
  · rw [he₀]
    exact hs
  · rw [he₁]
    exact ht

namespace Triangular

/-- The actual target interfaces: both endpoints of the resulting Jordan
arc lie strictly in the corresponding open enlargements. -/
theorem EquilateralShortcutLimit.exists_arc_between_enlarged_targets
    {R : ℕ → ℝ} {x y : ℕ → Site} {w : ∀ m, latticeWalkGraph.Walk (x m) (y m)}
    {J : ℕ → ℕ} {a : ℕ → ℝ} {N : ℕ → ℕ} {B γ : ℝ}
    (L : EquilateralShortcutLimit R x y w J a N B γ) (hγ : 0 < γ)
    {A D : Set PhysicalPlane} (hA : IsClosed A) (hD : IsClosed D)
    (hGap : ∀ u ∈ A, ∀ v ∈ D, 6*γ < dist u v)
    (hx : ∀ m, scaledEquilateral (R m) (x m) ∈ A)
    (hy : ∀ m, scaledEquilateral (R m) (y m) ∈ D) :
    ∃ G : ShortcutTrimmedArc L.limit γ,
      (∃ u ∈ A, dist (G.arc 0) u < 5*γ) ∧ (∃ v ∈ D, dist (G.arc 1) v < 5*γ) := by
  have hx' := hA.mem_of_tendsto L.initial (Eventually.of_forall (fun m => hx (L.subsequence m)))
  have hy' := hD.mem_of_tendsto L.terminal (Eventually.of_forall (fun m => hy (L.subsequence m)))
  obtain ⟨G⟩ := exists_shortcutTrimmedArc L.limit hγ (hGap _ hx' _ hy') L.constant_return
  refine ⟨G,⟨_,hx',?_⟩,⟨_,hy',?_⟩⟩
  · rw [G.first_margin]
    linarith only [hγ]
  · rw [G.last_margin]
    linarith only [hγ]

end Triangular

#print axioms exists_shortcutTrimmedArc
#print axioms Triangular.EquilateralShortcutLimit.exists_arc_between_enlarged_targets

end KiwiLean.R404
