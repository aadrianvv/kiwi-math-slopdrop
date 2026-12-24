import KiwiLean.R404.Dec24GPSNativeEventIdentities
import KiwiLean.R404.TriangularShortcutQuadSequences
import KiwiLean.R404.TriangularShortcutPairConvergence
import KiwiLean.R404.TriangularPrimitiveMacroLimit

/-! R404 §3 primitive tests: unrestricted disk pairs and first-exit
annuli are precisely the actual site-center events compared to the
continuum. Only the conjunction with no outer exit is required for
the macroscopic numerator, so a separate convergence theorem for
paths forced to stay in an imposed window is unnecessary. -/

noncomputable section

open Set Filter Function MeasureTheory ProbabilityTheory Metric
open scoped ENNReal Topology symmDiff

namespace KiwiLean.R404.Triangular

theorem measurableSet_fullPlaneDiskPairTest (R r : ℝ) (z w : PhysicalPlane) :
    MeasurableSet (fullPlaneDiskPairTest R r z w) :=
  measurableSet_shortcutConnection R _ _

theorem ShortcutQuadCoupling.tendsto_locatedDiskArm_mismatch
    {X State : Type*} [MeasurableSpace X] [TopologicalSpace State] [MeasurableSpace State] [OpensMeasurableSpace State]
    {μ : Measure X} [IsFiniteMeasure μ] {D : ShortcutQuadTopology State}
    {R : ℕ → ℝ} {p : ℝ → Set.Icc (0 : ℝ) 1}
    (K : ShortcutQuadCoupling μ D R p) (hR₀ : ∀ n, 0 < R n) (hR : Tendsto R atTop atTop)
    (straighten : ShortcutArcStraightening PhysicalPlane)
    {q C β : ℝ} (hq : 0 < q) (hq₁ : q ≤ 1) (hC : 0 ≤ C) (hβ : 0 < β)
    (raw : ShortcutUnitPublishedInputs p q C β) (z : PhysicalPlane) {r b : ℝ}
    (hr : 0 < r) (hrb : r < b) {ν : Measure State} [IsFiniteMeasure ν]
    (hLaw : MeasurePreserving K.limit μ ν)
    (hGood : ShortcutDiagonalGood (fun t => ν.real (D.limitAnnulus z t.1 t.2)) r b) :
    Tendsto (fun n => (K.decisionLaw n).real (couplingMismatch (locatedDiskArm (R n) z r b)
      (D.limitAnnulus z r b))) atTop (𝓝 0) := by
  refine (K.tendsto_annulus_disagreement hR₀ hR straighten hq hq₁ hC hβ raw z hr hrb hLaw hGood).congr
    (fun n => ?_)
  have H : K.connectionEvent (closedBall z r) (shortcutClosedExterior z b) n =
      K.config n ⁻¹' locatedDiskArm (R n) z r b := by
    ext x
    exact mem_locatedDiskArm_iff_shortcutConnection.symm
  rw [H]
  have HM : MeasurableSet (locatedDiskArm (R n) z r b) := measurableSet_openBetween _ _
  exact (K.decisionLaw_mismatch n HM (D.isOpen_limitAnnulus z r b).measurableSet).symm

theorem ShortcutQuadCoupling.tendsto_fullPlaneDiskPair_mismatch
    {X State : Type*} [MeasurableSpace X] [TopologicalSpace State] [MeasurableSpace State] [OpensMeasurableSpace State]
    {μ : Measure X} [IsFiniteMeasure μ] {D : ShortcutQuadTopology State}
    {R : ℕ → ℝ} {p : ℝ → Set.Icc (0 : ℝ) 1}
    (K : ShortcutQuadCoupling μ D R p) (hR₀ : ∀ n, 0 < R n) (hR : Tendsto R atTop atTop)
    (straighten : ShortcutArcStraightening PhysicalPlane)
    {q C β : ℝ} (hq : 0 < q) (hq₁ : q ≤ 1) (hC : 0 ≤ C) (hβ : 0 < β)
    (raw : ShortcutUnitPublishedInputs p q C β) (z w : PhysicalPlane) {r : ℝ}
    (hr : 0 < r) (hzw : 2*r < dist z w) {ν : Measure State} [IsFiniteMeasure ν]
    (hLaw : MeasurePreserving K.limit μ ν)
    (hGood : ShortcutRightGood (fun a => ν.real (D.limitPair z w a)) r) :
    Tendsto (fun n => (K.decisionLaw n).real (couplingMismatch (fullPlaneDiskPairTest (R n) r z w)
      (D.limitPair z w r))) atTop (𝓝 0) := by
  refine (K.tendsto_pair_disagreement hR₀ hR straighten hq hq₁ hC hβ raw z w hr hzw hLaw hGood).congr
    (fun n => ?_)
  exact (K.decisionLaw_mismatch n (measurableSet_fullPlaneDiskPairTest _ _ _ _)
    (D.isOpen_limitPair z w r).measurableSet).symm

#print axioms joint_arms_proxy_eq_unrestricted_boolean
#print axioms ShortcutQuadCoupling.tendsto_locatedDiskArm_mismatch
#print axioms ShortcutQuadCoupling.tendsto_fullPlaneDiskPair_mismatch

end KiwiLean.R404.Triangular

