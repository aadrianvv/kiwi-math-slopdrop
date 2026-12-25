import KiwiLean.R404.RingRoughJointPrice

/-! A single finite collection of disk centres suffices for all moving
charts at a prescribed tolerance, before choosing the square or inner
annulus radius. -/

noncomputable section
namespace KiwiLean.R404.Triangular.PivotalAngle.Amplitude
open Set Filter MeasureTheory Metric Real KiwiLean.R398.Arm KiwiLean.R398.Arm.Transform.Stop
open KiwiLean.R398.Arm.Transform.Stop.Cardy KiwiLean.R398.Arm.Transform.Stop.Peel
open scoped Topology

theorem joint_net_prices (charts : DomainCharts) {ρ δ η ε r h B : ℝ} (dp : 0 < δ)
    (ip : 0 < η) (thin : 2*η < ρ) (ep : 0 < ε) (rp : 0 < r) (low : 2*r ≤ h)
    {A : Set ℂ} (zero : 0 ∈ A) (fin : A.Finite) (cover : closedBall (0:ℂ) B ⊆ ⋃ x ∈ A, ball x r)
    (input : JointPanelLimits ρ δ η r A) :
    ∀ᶠ N : ℝ in atTop, ∀ᶠ M : ℝ in atTop, ∀ S T : PathPanel,
      (inBox B M T → panelRoom h M N T S →
        panelPrice ρ (δ/2) η M true T ≤ panelPrice ρ δ η N true S + ε) ∧
      (inBox B N S → panelRoom h N M S T →
        panelPrice ρ δ η N false S ≤ panelPrice ρ (δ/2) η M false T + ε) := by
  let := fin.fintype
  let Q := fun (J : Fin 3 → Set A) (N : ℝ) =>
    physicalPanel r N (fun i => Subtype.val '' J i)
  choose l price using fun (J : Fin 3 → Set A) (b : Bool) =>
    panel_limit charts ip thin rp zero input (fun i => Subtype.val '' J i)
      (fun _ _ hx => by obtain ⟨x,_,rfl⟩ := hx; exact x.property) b
  have good : ∀ᶠ N : ℝ in atTop, ∀ J b, |panelPrice ρ δ η N b (Q J N) - l J b| < ε/2 := by
    refine Filter.eventually_all.mpr fun J => Filter.eventually_all.mpr fun b => ?_
    simpa only [Real.dist_eq] using Metric.tendsto_nhds.mp (price J b) _ (half_pos ep)
  filter_upwards [good] with N here
  filter_upwards [good,eventually_gt_atTop (0:ℝ)] with M far mp
  intro S T
  constructor
  · intro bound room
    obtain ⟨J,a,b⟩ := physical_panel_squeeze low cover bound room
    refine (panel_price_mono _ _ _ _ _ a).trans ?_
    have half := (panel_half ρ η dp mp (Q J M)).1
    have mono : panelPrice ρ δ η N true (Q J N) ≤ panelPrice ρ δ η N true S :=
      panel_price_mono _ _ _ _ _ b
    change panelPrice ρ (δ/2) η M true (Q J M) ≤ _
    linarith only [half,mono,(abs_lt.mp (far J true)).2,(abs_lt.mp (here J true)).1]
  intro bound room
  obtain ⟨J,a,b⟩ := physical_panel_squeeze low cover bound room
  refine (panel_price_mono _ _ _ _ _ a).trans ?_
  have half := (panel_half ρ η dp mp (Q J M)).2
  have mono : panelPrice ρ (δ/2) η M false (Q J M) ≤ panelPrice ρ (δ/2) η M false T :=
    panel_price_mono _ _ _ _ _ b
  change panelPrice ρ δ η N false (Q J N) ≤ _
  linarith only [half,mono,(abs_lt.mp (far J false)).1,(abs_lt.mp (here J false)).2]

#print axioms joint_net_prices
end KiwiLean.R404.Triangular.PivotalAngle.Amplitude
