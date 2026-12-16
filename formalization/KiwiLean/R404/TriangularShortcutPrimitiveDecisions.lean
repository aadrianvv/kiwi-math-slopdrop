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

def fullPlaneDiskPairTest (R r : ℝ) (z w : PhysicalPlane) : Set Config :=
  {ω | shortcutConnection R (closedBall z r) (closedBall w r) ω}

theorem measurableSet_fullPlaneDiskPairTest (R r : ℝ) (z w : PhysicalPlane) :
    MeasurableSet (fullPlaneDiskPairTest R r z w) :=
  measurableSet_shortcutConnection R _ _

theorem mem_fullPlaneDiskPairTest_iff {R r : ℝ} {z w : PhysicalPlane} {ω : Config} :
    ω ∈ fullPlaneDiskPairTest R r z w ↔ OpenBetween ω (locatedDisk R z r) (locatedDisk R w r) :=
  ⟨fun ⟨x,y,hx,hy,hxy⟩ => ⟨x,hx,y,hy,hxy⟩,fun ⟨x,hx,y,hy,hxy⟩ => ⟨x,y,hx,hy,hxy⟩⟩

theorem mem_locatedDiskArm_iff_shortcutConnection {R r b : ℝ} {z : PhysicalPlane} {ω : Config} :
    ω ∈ locatedDiskArm R z r b ↔ shortcutConnection R (closedBall z r) (shortcutClosedExterior z b) ω :=
  ⟨fun ⟨x,hx,y,hy,hxy⟩ => ⟨x,y,hx,hy,hxy⟩,fun ⟨x,y,hx,hy,hxy⟩ => ⟨x,hx,y,hy,hxy⟩⟩

theorem joint_arms_proxy_eq_unrestricted_boolean {ι : Type*}
    (R Kcut ν b δ : ℝ) (z : ι → PhysicalPlane) (o : ι) (hz0 : z o = 0) (hνδ : ν ≤ δ) :
    jointLocatedDiskArms R ν b z ∩ euclideanProxyEvent R δ Kcut z o =
      (⋂ i, locatedDiskArm R (z i) ν b) ∩
        ((⋂ i : {i // i ≠ o}, fullPlaneDiskPairTest R δ (z o) (z i.val)) ∩
          (locatedDiskArm R 0 δ Kcut)ᶜ) := by
  ext ω
  change (ω ∈ jointLocatedDiskArms R ν b z ∧
    ((∀ i, OpenBetween ω (locatedDisk R (z o) δ) (locatedDisk R (z i) δ)) ∧
      ¬OpenBetween ω (locatedDisk R (z o) δ) (locatedExterior R 0 Kcut))) ↔ _
  rw [Set.mem_inter_iff,Set.mem_inter_iff]
  change ((ω ∈ jointLocatedDiskArms R ν b z) ∧ _) ↔
    ((ω ∈ jointLocatedDiskArms R ν b z) ∧ (ω ∈ (⋂ i : {i // i ≠ o}, fullPlaneDiskPairTest R δ (z o) (z i.val)) ∧
      ¬OpenBetween ω (locatedDisk R 0 δ) (locatedExterior R 0 Kcut)))
  constructor
  · rintro ⟨hArms,hPairs,hNo⟩
    refine ⟨hArms,mem_iInter.mpr (fun i => mem_fullPlaneDiskPairTest_iff.mpr (hPairs i.val)),?_⟩
    simpa only [hz0] using hNo
  · rintro ⟨hArms,hPairs,hNo⟩
    refine ⟨hArms,fun i => ?_,by simpa only [hz0] using hNo⟩
    by_cases h : i = o
    · subst i
      obtain ⟨u,hu,v,hv,hw⟩ := mem_iInter.mp hArms o
      have hu' : u ∈ locatedDisk R (z o) δ :=
        (show dist (scaledEquilateral R u) (z o) ≤ ν from hu).trans hνδ
      exact ⟨u,hu',u,hu',Walk.refl hw.1⟩
    · exact mem_fullPlaneDiskPairTest_iff.mp (mem_iInter.mp hPairs ⟨i,h⟩)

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
