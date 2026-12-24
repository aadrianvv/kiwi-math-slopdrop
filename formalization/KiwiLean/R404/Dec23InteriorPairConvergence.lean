import KiwiLean.R404.Dec23RecordWideBoxProbability
import KiwiLean.R404.TriangularShortcutGoodRadii
import KiwiLean.R404.Dec23InteriorQuadMismatch

/-! R404 actual pair-test reduction with only the accessible INTERIOR subarc chart.
No arbitrary global endpoint straightening is assumed. The local mathematical
steps are the unchanged physical shortcut and probability arguments. -/
noncomputable section
open Set Filter Function Metric MeasureTheory ProbabilityTheory
open scoped ENNReal Topology symmDiff
namespace KiwiLean.R404.Triangular

theorem ShortcutQuadCoupling.tendsto_pair_disagreement_interior
    {X State : Type*} [MeasurableSpace X] [TopologicalSpace State] [MeasurableSpace State] [OpensMeasurableSpace State]
    {μ : Measure X} [IsFiniteMeasure μ] {D : ShortcutQuadTopology State}
    {R : ℕ → ℝ} {p : ℝ → Set.Icc (0 : ℝ) 1}
    (K : ShortcutQuadCoupling μ D R p) (hR₀ : ∀ n, 0 < R n) (hR : Tendsto R atTop atTop)
    (straighten : GPSArc.InteriorArcCharts PhysicalPlane)
    {q C β : ℝ} (hq : 0 < q) (hq₁ : q ≤ 1) (hC : 0 ≤ C) (hβ : 0 < β)
    (raw : ShortcutUnitPublishedInputs p q C β) (z w : PhysicalPlane) {r : ℝ}
    (hr : 0 < r) (hzw : 2*r < dist z w) {ν : Measure State} [IsFiniteMeasure ν]
    (hLaw : MeasurePreserving K.limit μ ν)
    (hGood : ShortcutRightGood (fun a => ν.real (D.limitPair z w a)) r) :
    Tendsto (fun n => μ.real (K.connectionEvent (closedBall z r) (closedBall w r) n ∆
      (K.limit ⁻¹' D.limitPair z w r))) atTop (𝓝 0) := by
  let A := closedBall z r
  let B := closedBall w r
  let L := K.limit ⁻¹' D.limitPair z w r
  let f (t : ℝ) := ν.real (D.limitPair z w t)
  have hMono : Monotone f := fun _ _ h => measureReal_mono (fun _ hp =>
    D.hits_mono (ball_subset_ball h) (ball_subset_ball h) hp)
  have hL : K.limitEvent (interior A) (interior B) = L := by
    change K.limitEvent (interior (closedBall z r)) (interior (closedBall w r)) = L
    rw [interior_closedBall z hr.ne',interior_closedBall w hr.ne']
    rfl
  refine Metric.tendsto_nhds.2 (fun ε hε => ?_)
  have hε₅ : 0 < ε/5 := by positivity
  obtain ⟨t,ht,hSmall⟩ := hGood.exists_smaller_positive_change hMono
    hε₅ (show 0 < (dist z w-2*r)/2 by linarith only [hzw])
  let γ := t/5
  have hγ : 0 < γ := by dsimp [γ]; exact div_pos ht.1 (by norm_num)
  have hT : 5*γ = t := by dsimp [γ]; ring
  have hGap (u : PhysicalPlane) (hu : u ∈ A) (v : PhysicalPlane) (hv : v ∈ B) :
      6*γ < dist u v := by
    change dist u z ≤ r at hu
    change dist v w ≤ r at hv
    have H := dist_triangle z u w
    have H' := dist_triangle u v w
    rw [dist_comm z u] at H
    have hts : t < (dist z w-2*r)/2 := ht.2
    dsimp [γ]
    linarith only [H,H',hu,hv,hts,ht.1]
  let W₀ := max ‖z‖ ‖w‖ + r
  have hW₀ : 0 ≤ W₀ := by dsimp [W₀]; positivity
  have hWA : A ⊆ closedBall 0 W₀ := by
    intro u hu
    change dist u 0 ≤ W₀
    exact (dist_triangle u z 0).trans (by
      rw [dist_zero_right]
      linarith only [mem_closedBall.mp hu,le_max_left ‖z‖ ‖w‖])
  have hWB : B ⊆ closedBall 0 W₀ := by
    intro u hu
    change dist u 0 ≤ W₀
    exact (dist_triangle u w 0).trans (by
      rw [dist_zero_right]
      linarith only [mem_closedBall.mp hu,le_max_right ‖z‖ ‖w‖])
  obtain ⟨W,hW,hBox⟩ := RecordWideBox.eventual_shortcutConnection_bounded_window p hW₀ hWA hWB hε₅
  have hOut : ∀ᶠ n in atTop, μ.real (K.connectionEvent A B n \ K.boundedConnectionEvent W A B n) ≤ ε/5 := by
    filter_upwards [hR.eventually hBox] with n hn
    let T := {ω | shortcutConnection (R n) A B ω ∧ ¬boundedShortcutConnection (R n) W A B ω}
    have hM : MeasurableSet T :=
      (measurableSet_shortcutConnection (R n) A B).diff (measurableSet_boundedShortcutConnection (hR₀ n) W A B)
    change μ.real (K.config n ⁻¹' T) ≤ ε/5
    rw [← map_measureReal_apply (K.law n).measurable hM,(K.law n).map_eq]
    exact hn
  let LP := K.limitEvent (shortcutTargetEnlargement A (5*γ)) (shortcutTargetEnlargement B (5*γ))
  let L' := K.limit ⁻¹' D.limitPair z w (r+t)
  have hIncl : LP ⊆ L' := by
    intro x h
    change K.limit x ∈ D.limitPair z w (r+t)
    rw [← hT]
    exact D.hits_mono (shortcutTargetEnlargement_closedBall_subset z r (5*γ))
      (shortcutTargetEnlargement_closedBall_subset w r (5*γ)) h
  have hLL' : L ⊆ L' := preimage_mono (fun _ h => D.hits_mono (ball_subset_ball (by linarith only [ht.1]))
    (ball_subset_ball (by linarith only [ht.1])) h)
  have hLm : MeasurableSet L := (D.isOpen_limitPair z w r).measurableSet.preimage hLaw.measurable
  have hMass (a : ℝ) : μ.real (K.limit ⁻¹' D.limitPair z w a) = f a := by
    rw [← map_measureReal_apply hLaw.measurable (D.isOpen_limitPair z w a).measurableSet,hLaw.map_eq]
  have hLP : μ.real (LP \ L) < ε/5 := by
    have H : μ.real (LP \ L) ≤ μ.real L' - μ.real L := by
      rw [← measureReal_sdiff hLL' hLm]
      exact measureReal_mono (sdiff_subset_sdiff_left hIncl)
    change μ.real (LP \ L) ≤ μ.real (K.limit ⁻¹' D.limitPair z w (r+t)) -
      μ.real (K.limit ⁻¹' D.limitPair z w r) at H
    rw [hMass,hMass] at H
    linarith only [H,hSmall]
  have hErr := K.eventually_disagreement_le_of_unit_interior hR₀ hR straighten hW
    (show W < W+1 by linarith) hγ hq hq₁ hC hβ hε₅ raw isClosed_closedBall isClosed_closedBall hGap hOut hε₅
  rw [hL] at hErr
  filter_upwards [hErr] with n hn
  rw [Real.dist_eq,sub_zero,abs_of_nonneg measureReal_nonneg]
  exact hn.trans_lt (by linarith only [hLP,hε])

#print axioms ShortcutQuadCoupling.tendsto_pair_disagreement_interior
end KiwiLean.R404.Triangular
