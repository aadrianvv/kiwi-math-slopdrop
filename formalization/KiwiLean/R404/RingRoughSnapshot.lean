import KiwiLean.R404.RingRoughComponentLimit

/-! # A common ordinary probability criterion for the negative snapshot

All tests use fair independent sites. The limit inputs are raw joint
probabilities. The spatial panels are required only for the empty
component tuple. For a nonempty tuple only the centred four-arm
probability is used in addition to the joint component probability.
There are no conditional probabilities, angular profiles, or comparison
inequalities in the hypothesis. -/

noncomputable section
namespace KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment
open Set MeasureTheory Filter GPSMarks GPSLocal Snapshot Bridge Fill
open KiwiLean.R398.Arm KiwiLean.R398.Arm.Transform.Stop.Peel
open PivotalAngle.Amplitude
open scoped Topology Classical

def snapshotNet (k n : ℕ) : Set ℂ := if k = 0 then panelNet n else {0}

def OrdinarySnapshotPrices (e : ℝ) : Prop :=
  ∀ S : Finset Index, ∃ᶠ γ in 𝓝[>] (0:ℝ), ∀ (B : Finset Site) (k : ℕ),
    ∀ t u : ℚ, 0 < t → t < u → u < 1 → ∀ᵐ y : Tuple k, Function.Injective y →
      ∃ ρ : ℝ, 0 < ρ ∧ 4*ρ ≤ e ∧ (Pairwise fun a b => 7*ρ < γ*dist (y a) (y b)) ∧
        ∃ᶠ n in atTop, ∃ᶠ i in atTop, ∃ᶠ j in atTop,
          JointPanelLimits ρ (panelStep i) (panelStep j) (panelStep n) (snapshotNet k n) ∧
          ∃ p ∈ Icc (t:ℝ) (u:ℝ), ∃ L,
            Tendsto (jointCount e γ ρ (panelStep i) (panelStep j) S B y p) atTop (𝓝 L)

theorem angular_from_ordinary {e : ℝ} (input : OrdinarySnapshotPrices e) :
    ∃ ρ : ℝ, 0 < ρ ∧ 4*ρ ≤ e ∧ CountableJointPrices ρ := by
  obtain ⟨_,good⟩ := (input ∅).exists
  obtain ⟨y,read⟩ := (good ∅ 0 (1/3) (2/3) (by norm_num) (by norm_num) (by norm_num)).exists
  obtain ⟨ρ,rp,low,_,test⟩ := read (fun a => Fin.elim0 a)
  refine ⟨ρ,rp,low,test.mono fun n ok => ok.mono fun i okI => okI.mono ?_⟩
  intro j probe
  simpa [snapshotNet] using probe.1

theorem rings_from_ordinary (charts : DomainCharts) {e : ℝ} (input : OrdinarySnapshotPrices e) :
    RingTests e := by
  intro S
  refine ((input S).and_eventually self_mem_nhdsWithin).mono ?_
  rintro γ ⟨read,gp⟩ B k t u tp tu u1
  filter_upwards [read B k t u tp tu u1] with y observe
  intro inj
  obtain ⟨ρ,rp,small,apart,tests⟩ := observe inj
  obtain ⟨n,ready⟩ := tests.exists
  have zero : 0 ∈ snapshotNet k n := by
    by_cases empty : k = 0
    · rw [snapshotNet,ite_eq_left empty]
      exact (panel_net_exists n).choose_spec.1
    simp [snapshotNet,empty]
  have tiny := panel_step_small.eventually
    ((eventually_lt_nhds (half_pos rp)).filter_mono nhdsWithin_le_nhds)
  refine ⟨ρ,rp,small,apart,?_⟩
  intro ε ep bad
  apply ready
  filter_upwards [panel_step_small.eventually bad] with i fail
  intro inner
  apply fail
  intro wrong
  apply inner
  filter_upwards [panel_step_small.eventually wrong,tiny] with j miss narrow
  rintro ⟨panels,p,mid,count⟩
  have origin := panels (fun _ => {0}) (fun _ => singleton_subset_iff.mpr zero) true
  have price := ring_count_limit charts (show 0 < γ from gp) rp (panel_step_pos j)
    (by linarith only [narrow]) (panel_step_pos n) apart origin count
  exact miss (component_compare ep (by exact_mod_cast tp) (by exact_mod_cast u1) mid price)

theorem snapshot_of_ordinary_prices (charts : DomainCharts)
    (input : ∃ᶠ e in 𝓝[>] (0:ℝ), OrdinarySnapshotPrices e) :
    ∃ v, Tendsto (nearState (-1)) atTop (𝓝 v) := by
  obtain ⟨e,good,small⟩ := (input.and_eventually
    ((eventually_lt_nhds (show (0:ℝ) < 1/10000 by norm_num)).filter_mono nhdsWithin_le_nhds)).exists
  obtain ⟨ρ,rp,low,price⟩ := angular_from_ordinary good
  have rs : ρ ≤ 1/10000 := by linarith only [rp,low,small]
  exact snapshot_of_ring_tests charts rp rs
    (stable_of_positive_rings charts rp rs (positive_of_countable charts rp price))
    (input.mono fun _ obs => rings_from_ordinary charts obs)

#print axioms angular_from_ordinary
#print axioms rings_from_ordinary
#print axioms snapshot_of_ordinary_prices
end KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment
