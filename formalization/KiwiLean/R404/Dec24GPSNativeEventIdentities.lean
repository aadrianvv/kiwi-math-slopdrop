import KiwiLean.R404.TriangularShortcutGoodRadii
import KiwiLean.R404.TriangularMultipointArmCoupling

/-! Literal finite event identities; no assumptions about limits of random states. -/
noncomputable section
open Set Filter Function MeasureTheory ProbabilityTheory Metric
open scoped ENNReal Topology symmDiff
namespace KiwiLean.R404.Triangular
def fullPlaneDiskPairTest (R r : ℝ) (z w : PhysicalPlane) : Set Config :=
  {ω | shortcutConnection R (closedBall z r) (closedBall w r) ω}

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

#print axioms joint_arms_proxy_eq_unrestricted_boolean
end KiwiLean.R404.Triangular
end
