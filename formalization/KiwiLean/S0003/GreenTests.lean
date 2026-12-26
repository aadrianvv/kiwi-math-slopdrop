import KiwiLean.S0003.NewtonTargets
import KiwiLean.S0003.ExtraGroups

/-! The finite-dimensional vacancy tests from separated Green
representations. The branch for an extra site only needs a
one-sided increment. The fixed offset branch uses the first
variation of Newtonian capacity. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.S0003.Green
open Set Filter Real MeasureTheory Arrangement Polar Rayleigh
open scoped Topology

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    {α Ω ι : Type*} [LinearOrder α] [MeasurableSpace Ω] {d : ℕ}
    {E : ι → Experiment α Ω} {P : ι → Measure Ω}
    {A : ι → α → Set Ω} {D : ι → α → Chart d}
    {T : Finset (Label d) → ι → α → Finset α}
    {c ζ V g κ J a x : ℝ} {r : ι → ℝ} {l : Filter ι}

variable {G : ι → Mesh α} {distScale : ι → α → α → ℝ}

theorem tests (hd : 3 ≤ d) (zp : 0 ≤ ζ) (vp : 0 < V) (gp : 0 < g) (kp : 0 < κ)
    (hj : 1 < J * ((d-2 : ℕ) : ℝ)) (hr : Tendsto r l (𝓝[>] 0))
    [∀ i, IsProbabilityMeasure (P i)]
    (scale : ∀ᶠ i in l, (E i).cap = exp (-corrected d a (r i) x ζ))
    {K : Set (Chart d)} (hc : IsCompact K) (jac : ∀ L ∈ K, 0 < jacobian L)
    (charts : ∀ᶠ i in l, ∀ j ∈ (E i).grid.sites, D i j ∈ K)
    (meas : ∀ᶠ i in l, ∀ j, MeasurableSet (A i j))
    (sub : ∀ S, ∀ᶠ i in l, ∀ j ∈ (E i).grid.sites, T S i j ⊆ (G i).earlier j)
    (chart : ∃ a : ℝ, 0 < a ∧ ∀ S, ∀ᶠ i in l, ∀ x ∈ (E i).grid.sites,
    ∃ u : α → Label d, InjOn u (↑((G i).earlier x \ T S i x) : Set α) ∧
      (∀ j ∈ (G i).earlier x \ T S i x, u j ∉ S) ∧
      ∀ j ∈ (G i).earlier x \ T S i x, a * (∑ k, |(u j k : ℝ)|) ≤ distScale i x j)
    (first : Newton.FirstOrder d ζ)
    (targets : NewtonTargets F E P A D T c ζ V g κ J a x r l)
    (extra : ExtraTargets F E P A G distScale d ζ V g κ J a x r l) :
    VacancyTests E P G A D T c l := by
  have large : Tendsto (fun i => level d a (r i) x) l atTop :=
    tendsto_atTop_add_const_right l x (center_large (by omega : 0 < d) hr a)
  have off : LocalOffsets E P G A T distScale l :=
    ⟨chart,extra_groups hd vp gp kp hj hr scale extra⟩
  have data := newton_targets hd zp kp hr hc charts first targets
  exact off.tests hd zp large scale hc jac charts meas sub
    (approx_groups hd vp gp kp hj hr data)

#print axioms tests
end KiwiLean.S0003.Green
