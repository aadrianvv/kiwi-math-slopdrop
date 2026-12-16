import KiwiLean.R404.TriangularShortcutVoronoiConverse
import Mathlib.Topology.MetricSpace.Thickening

/-! R404 SHORTCUTS §5: the two published quad-topology properties are
typed separately from Bernoulli and path geometry. Their open-hitting
direction gives actual lattice connections for every sufficiently late
mesh whenever the limit crosses a quad whose end sides lie in target
interiors. -/

noncomputable section

open Set Filter Function Metric
open scoped Topology

namespace KiwiLean.R404

theorem ShortcutQuad.isCompact_firstSide {X : Type*} [TopologicalSpace X] (Q : ShortcutQuad X) :
    IsCompact Q.firstSide := by
  have H : Q.firstSide =
      Q.chart.symm '' (({Q.left} : Set ℝ) ×ˢ Icc (-Q.halfWidth) Q.halfWidth) := by
    ext x
    constructor
    · intro hx
      exact ⟨Q.chart x,⟨hx.1,abs_le.mp hx.2⟩,Q.chart.symm_apply_apply x⟩
    · rintro ⟨y,hy,rfl⟩
      change (Q.chart (Q.chart.symm y)).1 = Q.left ∧ |(Q.chart (Q.chart.symm y)).2| ≤ Q.halfWidth
      rw [Q.chart.apply_symm_apply]
      exact ⟨hy.1,abs_le.mpr hy.2⟩
  rw [H]
  exact (isCompact_singleton.prod isCompact_Icc).image Q.chart.symm.continuous

theorem ShortcutQuad.isCompact_lastSide {X : Type*} [TopologicalSpace X] (Q : ShortcutQuad X) :
    IsCompact Q.lastSide := by
  have H : Q.lastSide =
      Q.chart.symm '' (({Q.right} : Set ℝ) ×ˢ Icc (-Q.halfWidth) Q.halfWidth) := by
    ext x
    constructor
    · intro hx
      exact ⟨Q.chart x,⟨hx.1,abs_le.mp hx.2⟩,Q.chart.symm_apply_apply x⟩
    · rintro ⟨y,hy,rfl⟩
      change (Q.chart (Q.chart.symm y)).1 = Q.right ∧ |(Q.chart (Q.chart.symm y)).2| ≤ Q.halfWidth
      rw [Q.chart.apply_symm_apply]
      exact ⟨hy.1,abs_le.mpr hy.2⟩
  rw [H]
  exact (isCompact_singleton.prod isCompact_Icc).image Q.chart.symm.continuous

namespace Triangular

/-- The subbasic features of the Schramm–Smirnov quad topology used
in SHORTCUTS. No assertion here is a connection event limit. -/
structure ShortcutQuadTopology (State : Type*) [TopologicalSpace State] where
  crossed : State → Set (ShortcutQuad PhysicalPlane)
  fixedClosed : ∀ Q, IsClosed {k | Q ∈ crossed k}
  openHits : ∀ U V : Set PhysicalPlane, IsOpen U → IsOpen V →
    IsOpen {k | ∃ Q ∈ crossed k, Q.firstSide ⊆ U ∧ Q.lastSide ⊆ V}

def ShortcutQuadTopology.hits {State : Type*} [TopologicalSpace State] (D : ShortcutQuadTopology State)
    (U V : Set PhysicalPlane) (k : State) : Prop :=
  ∃ Q ∈ D.crossed k, Q.firstSide ⊆ U ∧ Q.lastSide ⊆ V

def ShortcutQuadTopology.realizes {State : Type*} [TopologicalSpace State] (D : ShortcutQuadTopology State)
    (k : State) (R : ℝ) (ω : Config) : Prop :=
  ∀ Q, Q ∈ D.crossed k ↔ Q.crossedBy (openEquilateralTiles R ω)

def shortcutConnection (R : ℝ) (A B : Set PhysicalPlane) (ω : Config) : Prop :=
  ∃ x y : Site, scaledEquilateral R x ∈ A ∧ scaledEquilateral R y ∈ B ∧ Walk (openSites ω) x y

def boundedShortcutConnection (R W : ℝ) (A B : Set PhysicalPlane) (ω : Config) : Prop :=
  ∃ x y : Site, scaledEquilateral R x ∈ A ∧ scaledEquilateral R y ∈ B ∧
    ∃ w : latticeWalkGraph.Walk x y, w.IsPath ∧
      ∀ z ∈ w.support, z ∈ openSites ω ∧ ‖scaledEquilateral R z‖ ≤ W

private theorem closedBall_subset_target_of_near_side
    {S A : Set PhysicalPlane} {d r : ℝ} (h : cthickening d S ⊆ interior A)
    (hr : r ≤ d/2) {u : PhysicalPlane} (hu : u ∈ thickening (d/2) S) :
    closedBall u r ⊆ A := by
  intro v hv
  obtain ⟨z,hz,huz⟩ := mem_thickening_iff.mp hu
  have H := dist_triangle v u z
  exact interior_subset (h (mem_cthickening_of_dist_le v z d S hz (by
    linarith only [H,huz,mem_closedBall.mp hv,hr])))

/-- Positive margins at the ends of the quad yield true site-center
endpoints, rather than only an open tile touching one of the targets. -/
theorem ShortcutQuadTopology.eventually_connection_of_limit_hit
    {State : Type*} [TopologicalSpace State] (D : ShortcutQuadTopology State)
    {R : ℕ → ℝ} (hR : Tendsto R atTop atTop) {ω : ℕ → Config}
    {F : ℕ → State} {k : State} (hF : Tendsto F atTop (𝓝 k))
    (hModel : ∀ n, D.realizes (F n) (R n) (ω n))
    {A B : Set PhysicalPlane} (hHit : D.hits (interior A) (interior B) k) :
    ∀ᶠ n in atTop, shortcutConnection (R n) A B (ω n) := by
  obtain ⟨Q,hQ,hA,hB⟩ := hHit
  obtain ⟨d,hd,hD⟩ := Q.isCompact_firstSide.exists_cthickening_subset_open isOpen_interior hA
  obtain ⟨e,he,hE⟩ := Q.isCompact_lastSide.exists_cthickening_subset_open isOpen_interior hB
  have hHit' : D.hits (thickening (d/2) Q.firstSide) (thickening (e/2) Q.lastSide) k :=
    ⟨Q,hQ,self_subset_thickening (half_pos hd) _,self_subset_thickening (half_pos he) _⟩
  have hLate : ∀ᶠ n in atTop, D.hits (thickening (d/2) Q.firstSide) (thickening (e/2) Q.lastSide) (F n) :=
    hF ((D.openHits _ _ isOpen_thickening isOpen_thickening).mem_nhds hHit')
  have hInv : Tendsto (fun n => (R n)⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero.comp hR
  have hSmall : ∀ᶠ n in atTop, (R n)⁻¹ < min (d/2) (e/2) :=
    hInv (Iio_mem_nhds (lt_min (half_pos hd) (half_pos he)))
  filter_upwards [hLate,hSmall,hR.eventually (eventually_gt_atTop (0 : ℝ))] with n
    ⟨L,hL,hLA,hLB⟩ hδ hPos
  have hn : 0 ≤ (R n)⁻¹ := inv_nonneg.mpr hPos.le
  have hδa : (2/3 : ℝ)*(R n)⁻¹ ≤ d/2 := by
    linarith only [hn,hδ.trans_le (min_le_left _ _)]
  have hδb : (2/3 : ℝ)*(R n)⁻¹ ≤ e/2 := by
    linarith only [hn,hδ.trans_le (min_le_right _ _)]
  exact ShortcutQuad.crossedBy_openEquilateralTiles_yields_walk hPos ((hModel n L).mp hL)
    (fun u hu => closedBall_subset_target_of_near_side hD hδa (hLA hu))
    (fun u hu => closedBall_subset_target_of_near_side hE hδb (hLB hu))

end Triangular

#print axioms ShortcutQuad.isCompact_firstSide
#print axioms Triangular.ShortcutQuadTopology.eventually_connection_of_limit_hit

end KiwiLean.R404
