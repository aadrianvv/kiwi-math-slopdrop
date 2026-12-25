import KiwiLean.R404.RingRoughJointNet

/-! # Countably many unconditioned, fixed physical observations

At each integer resolution choose a finite net, once for all boards,
paint sizes and conditioning scales. No convergence of limiting
constants as a function of the test is needed. -/

noncomputable section
namespace KiwiLean.R404.Triangular.PivotalAngle.Amplitude
open Set Filter MeasureTheory Metric Real KiwiLean.R398.Arm KiwiLean.R398.Arm.Transform.Stop
open KiwiLean.R398.Arm.Transform.Stop.Cardy KiwiLean.R398.Arm.Transform.Stop.Peel
open scoped Topology

def panelStep (n : ℕ) := ((n:ℝ)+1)⁻¹

theorem panel_step_pos (n : ℕ) : 0 < panelStep n := by unfold panelStep; positivity

theorem panel_step_small : Tendsto panelStep atTop (𝓝[>] (0:ℝ)) :=
  (tendsto_inv_atTop_nhdsGT_zero (𝕜:=ℝ)).comp
    (tendsto_atTop_add_const_right _ (1:ℝ) tendsto_natCast_atTop_atTop)

theorem panel_net_exists (n : ℕ) : ∃ A : Set ℂ, 0 ∈ A ∧ A.Finite ∧
    closedBall (0:ℂ) n ⊆ ⋃ x ∈ A, ball x (panelStep n) := by
  obtain ⟨A,_,fin,cover⟩ :=
    (isCompact_closedBall (0:ℂ) n).finite_cover_balls (panel_step_pos n)
  refine ⟨insert 0 A,mem_insert ..,fin.insert _,?_⟩
  intro z hz
  obtain ⟨x,hx,near⟩ := mem_iUnion₂.mp (cover hz)
  exact mem_iUnion₂.mpr ⟨x,mem_insert_of_mem _ hx,near⟩

def panelNet (n : ℕ) := (panel_net_exists n).choose

def CountableJointPrices (ρ : ℝ) : Prop :=
  ∃ᶠ n in atTop, ∃ᶠ i in atTop, ∃ᶠ j in atTop,
    JointPanelLimits ρ (panelStep i) (panelStep j) (panelStep n) (panelNet n)

theorem countable_positive {ρ τ ε d w : ℝ} (charts : DomainCharts)
    (rp : 0 < ρ) (input : CountableJointPrices ρ) (ep : 0 < ε)
    (rep : PanelReplicas τ d w (ε/2)) :
    ∃ᶠ δ in 𝓝[>] (0:ℝ), ∃ᶠ η in 𝓝[>] (0:ℝ), positiveMatch ρ τ ε d w δ η := by
  obtain ⟨B,h,hp,select⟩ := rep
  have large := (tendsto_natCast_atTop_atTop (R:=ℝ)).eventually (eventually_ge_atTop B)
  have fine := panel_step_small.eventually
    ((eventually_lt_nhds (half_pos hp)).filter_mono nhdsWithin_le_nhds)
  obtain ⟨n,ready,big,low⟩ := (input.and_eventually (large.and fine)).exists
  obtain ⟨zero,fin,full⟩ := (panel_net_exists n).choose_spec
  have cover : closedBall (0:ℂ) B ⊆ ⋃ x ∈ panelNet n, ball x (panelStep n) :=
    (closedBall_subset_closedBall big).trans full
  have tiny := panel_step_small.eventually
    ((eventually_lt_nhds (half_pos rp)).filter_mono nhdsWithin_le_nhds)
  intro bad
  apply ready
  filter_upwards [panel_step_small.eventually bad] with i fail
  intro inner
  apply fail
  intro wrong
  apply inner
  filter_upwards [panel_step_small.eventually wrong,tiny] with j miss small
  intro data
  apply miss
  have move := joint_net_prices charts (panel_step_pos i) (panel_step_pos j)
    (show 2*panelStep j < ρ by linarith only [small])
    (show 0 < ε/2/2^(5/4:ℝ) by positivity) (panel_step_pos n)
    (show 2*panelStep n ≤ h by linarith only [low]) zero fin cover data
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

theorem positive_of_countable (charts : DomainCharts) {ρ : ℝ} (rp : 0 < ρ)
    (input : CountableJointPrices ρ) : PositiveRingTransfer ρ := by
  refine (physical_replication charts).mono ?_
  intro τ build ε ep
  obtain ⟨α,ap,geo⟩ := build (ε/2) (half_pos ep)
  exact ⟨α,ap,fun _ _ dp dw sm => countable_positive charts rp input ep (geo _ _ dp dw sm)⟩

theorem sharp_of_countable_panels (charts : DomainCharts) {ρ : ℝ} (rp : 0 < ρ)
    (rs : ρ ≤ 1/10000) (input : CountableJointPrices ρ) :
    ∃ c : ℝ, 0 < c ∧ Clock.Sharp (fun R => Clock.weight (Clock.diskExit R)) c :=
  sharp_of_positive_rings charts rp rs (positive_of_countable charts rp input)

#print axioms countable_positive
#print axioms sharp_of_countable_panels
end KiwiLean.R404.Triangular.PivotalAngle.Amplitude
