import KiwiLean.R404.RingRoughChartPanel

/-! Separating geometry from probability in the comparison. The only
probabilistic hypothesis concerns fixed finite unions of open balls in
the physical plane, under the exact four-arm annulus conditioning. -/

noncomputable section
namespace KiwiLean.R404.Triangular.PivotalAngle.Amplitude
open Set Filter MeasureTheory Metric Real KiwiLean.R398.Arm KiwiLean.R398.Arm.Transform.Stop
open KiwiLean.R398.Arm.Transform.Stop.Cardy KiwiLean.R398.Arm.Transform.Stop.Peel
open scoped Topology

theorem positive_of_fixed {ρ δ η τ ε d w : ℝ} (ep : 0 < ε)
    (rep : PanelReplicas τ d w (ε/2))
    (fixed : ∃ᶠ r in 𝓝[>] (0:ℝ), FixedPanelPrices ρ δ η (ε/2/2^(5/4:ℝ)) r) :
    positiveMatch ρ τ ε d w δ η := by
  obtain ⟨B,h,hp,select⟩ := rep
  obtain ⟨r,test,rp,low⟩ := (fixed.and_eventually ((show ∀ᶠ r in 𝓝[>] (0:ℝ), 0 < r from self_mem_nhdsWithin).and
    ((eventually_lt_nhds (half_pos hp)).filter_mono nhdsWithin_le_nhds))).exists
  have move := moving_panel_prices B (show 0 < r from rp) (show 2*r ≤ h by linarith only [low]) test
  filter_upwards [select,move,eventually_gt_atTop (0:ℝ)] with N go price np
  intro Q win active
  filter_upwards [go Q win active,price,eventually_gt_atTop (0:ℝ)] with M replica pay mp
  obtain ⟨P,winP,angles,V,U,dom,rng,D,E,z,t,rfl,rfl,sc,bc,bd,far,here⟩ := replica
  refine ⟨_,winP,angles,V,U,dom,rng,D,E,z,t,rfl,rfl,?_⟩
  simp only [deep_price_panel]
  constructor
  · rw [abs_sub_comm] at sc
    exact panel_scale mp winP.2.1 winP.2.2 (panel_price_bounds ..) ep sc
      ((pay _ _).1 bc far)
  exact panel_scale np win.2.1 win.2.2 (panel_price_bounds ..) ep sc
    ((pay _ _).2 bd here)

def FixedPhysicalTransfer (ρ : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ᶠ δ in 𝓝[>] (0:ℝ), ∃ᶠ η in 𝓝[>] (0:ℝ),
    ∃ᶠ r in 𝓝[>] (0:ℝ), FixedPanelPrices ρ δ η ε r

def PhysicalReplication : Prop :=
  ∃ᶠ τ in 𝓝[>] (0:ℝ), ∀ ε : ℝ, 0 < ε → ∃ α : ℝ, 0 < α ∧
    ∀ d w : ℝ, 0 < d → 8*d ≤ w → w ≤ α → PanelReplicas τ d w ε

theorem positive_of_physical {ρ : ℝ} (rep : PhysicalReplication) (tests : FixedPhysicalTransfer ρ) :
    PositiveRingTransfer ρ := by
  refine rep.mono ?_
  intro τ build ε ep
  obtain ⟨α,ap,geo⟩ := build (ε/2) (half_pos ep)
  refine ⟨α,ap,?_⟩
  intro d w dp dw sm
  refine (tests (ε/2/2^(5/4:ℝ)) (by positivity)).mono ?_
  intro δ close
  exact close.mono fun _ price => positive_of_fixed ep (geo d w dp dw sm) price

theorem sharp_of_fixed_physical (charts : DomainCharts) {ρ : ℝ} (rp : 0 < ρ)
    (rs : ρ ≤ 1/10000) (rep : PhysicalReplication) (tests : FixedPhysicalTransfer ρ) :
    ∃ c : ℝ, 0 < c ∧ Clock.Sharp (fun R => Clock.weight (Clock.diskExit R)) c :=
  sharp_of_positive_rings charts rp rs (positive_of_physical rep tests)

#print axioms positive_of_fixed
#print axioms sharp_of_fixed_physical
end KiwiLean.R404.Triangular.PivotalAngle.Amplitude
