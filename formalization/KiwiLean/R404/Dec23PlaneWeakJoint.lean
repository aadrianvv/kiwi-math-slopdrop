import KiwiLean.R404.TriangularShortcutWeakJoint
import KiwiLean.R404.Dec23PlaneDiskLaw

/-! Weak convergence in the actual ordinary quad-state topology at a
fixed signed tilt gives the JOINT law of the unbounded-plane
star-of-pairs and microscopic normalizing annulus tests. No product
independence between the ordinary pair bits is assumed. -/

noncomputable section
open Set Filter MeasureTheory ProbabilityTheory Metric
open scoped ENNReal Topology
namespace KiwiLean.R404.Triangular.PlaneFusion

theorem star_with_arms_boolean {ι : Type*} (R a b δ : ℝ) (z : ι → PhysicalPlane) (o : ι)
    (haδ : a ≤ δ) : jointLocatedDiskArms R a b z ∩ radialLinks R δ z o =
      (⋂ i, locatedDiskArm R (z i) a b) ∩
        (⋂ i : {i // i ≠ o}, fullPlaneDiskPairTest R δ (z o) (z i.val)) := by
  ext ω
  change (ω ∈ jointLocatedDiskArms R a b z ∧ ∀ i,
    OpenBetween ω (locatedDisk R (z o) δ) (locatedDisk R (z i) δ)) ↔
    (ω ∈ jointLocatedDiskArms R a b z ∧
      ω ∈ (⋂ i : {i // i ≠ o}, fullPlaneDiskPairTest R δ (z o) (z i.val)))
  constructor
  · rintro ⟨hArms,hPairs⟩
    exact ⟨hArms,mem_iInter.mpr (fun i => mem_fullPlaneDiskPairTest_iff.mpr (hPairs i.val))⟩
  rintro ⟨hArms,hPairs⟩
  refine ⟨hArms,fun i => ?_⟩
  by_cases h : i = o
  · subst i
    obtain ⟨u,hu,v,hv,hw⟩ := mem_iInter.mp hArms o
    have hu' : u ∈ locatedDisk R (z o) δ :=
      (show dist (scaledEquilateral R u) (z o) ≤ a from hu).trans haδ
    exact ⟨u,hu',u,hu',Walk.refl hw.1⟩
  exact mem_fullPlaneDiskPairTest_iff.mp (mem_iInter.mp hPairs ⟨i,h⟩)

theorem weak_plane_joint {ι : Type*} [Fintype ι] {S : Type*}
    [PseudoMetricSpace S] [MeasurableSpace S] [OpensMeasurableSpace S]
    {D : ShortcutQuadTopology S} (E : ShortcutCompactQuadStateEncoding D) (ν : ProbabilityMeasure S)
    {R : ℕ → ℝ} (hR₀ : ∀ n, 0 < R n) (hR : Tendsto R atTop atTop)
    {p : ℝ → Set.Icc (0 : ℝ) 1}
    (hWeak : Tendsto (fun n => E.probabilityLaw (R n) (hR₀ n) (p (R n))) atTop (𝓝 ν))
    (straighten : ShortcutArcStraightening PhysicalPlane)
    {q C β : ℝ} (hq : 0 < q) (hq₁ : q ≤ 1) (hC : 0 ≤ C) (hβ : 0 < β)
    (raw : ShortcutUnitPublishedInputs p q C β)
    (z : ι → PhysicalPlane) (o : ι)
    {a b δ : ℝ} (ha : 0 < a) (haδ : a ≤ δ) (hab : a < b)
    (hSep : ∀ i : {i // i ≠ o}, 2*δ < dist (z o) (z i.val))
    (hArmGood : ∀ i, ShortcutDiagonalGood (fun t => (ν : Measure S).real
      (D.limitAnnulus (z i) t.1 t.2)) a b)
    (hPairGood : ∀ i : {i // i ≠ o}, ShortcutRightGood
      (fun r => (ν : Measure S).real (D.limitPair (z o) (z i.val) r)) δ)
    :
    Tendsto (fun n => (siteLaw (p (R n))).real (jointLocatedDiskArms (R n) a b z))
      atTop (𝓝 ((ν : Measure S).real (⋂ i, D.limitAnnulus (z i) a b))) ∧
    Tendsto (fun n => (siteLaw (p (R n))).real
      (jointLocatedDiskArms (R n) a b z ∩ radialLinks (R n) δ z o)) atTop
      (𝓝 ((ν : Measure S).real ((⋂ i, D.limitAnnulus (z i) a b) ∩
        (⋂ i : {i // i ≠ o}, D.limitPair (z o) (z i.val) δ)))) := by
  classical
  let μ (n : ℕ) := siteLaw (p (R n))
  let F (n : ℕ) := E.encode (R n)
  have hLaw (n : ℕ) : MeasurePreserving (F n) (μ n)
      (E.probabilityLaw (R n) (hR₀ n) (p (R n)) : Measure S) :=
    E.measurePreserving_probabilityLaw (R n) (hR₀ n) (p (R n))
  let A (i : ι) (n : ℕ) := locatedDiskArm (R n) (z i) a b
  let LA (i : ι) := D.limitAnnulus (z i) a b
  let P (i : {i // i ≠ o}) (n : ℕ) := fullPlaneDiskPairTest (R n) δ (z o) (z i.val)
  let LP (i : {i // i ≠ o}) := D.limitPair (z o) (z i.val) δ
  have hA (i : ι) : WeaklyCalibratedBit μ (ν : Measure S) F (A i) (LA i) :=
    weaklyCalibratedBit_locatedDiskArm E hR straighten hq hq₁ hC hβ raw (ν : Measure S)
      (z i) ha hab (hArmGood i)
  have hδ : 0 < δ := ha.trans_le haδ
  have hP (i : {i // i ≠ o}) : WeaklyCalibratedBit μ (ν : Measure S) F (P i) (LP i) :=
    weaklyCalibratedBit_fullPlaneDiskPair E hR straighten hq hq₁ hC hβ raw (ν : Measure S)
      (z o) (z i.val) hδ (hSep i) (hPairGood i)
  have jmA (n : ℕ) : MeasurableSet (⋂ i, A i n) :=
    MeasurableSet.iInter (fun i => (hA i).discrete_measurable n)
  have jmLA : MeasurableSet (⋂ i, LA i) :=
    MeasurableSet.iInter (fun i => (hA i).limit_measurable)
  refine ⟨?_, ?_⟩
  · change Tendsto (fun n => (μ n).real (⋂ i, A i n)) atTop (𝓝 ((ν : Measure S).real (⋂ i, LA i)))
    apply tendsto_measureReal_of_weaklyCalibratedBits μ hWeak F hLaw A LA hA
      _ _ jmA jmLA
    intro n x y H
    simp only [mem_iInter, H]
  · let I := ι ⊕ {i // i ≠ o}
    let tests : I → ℕ → Set Config := Sum.elim A P
    let limits : I → Set S := Sum.elim LA LP
    have hc (i : I) : WeaklyCalibratedBit μ (ν : Measure S) F (tests i) (limits i) := by
      rcases i with i | i
      · exact hA i
      · exact hP i
    let J (n : ℕ) := (⋂ i, A i n) ∩ (⋂ i, P i n)
    let LJ := (⋂ i, LA i) ∩ (⋂ i, LP i)
    have hJ (n : ℕ) : MeasurableSet (J n) := (jmA n).inter
      (MeasurableSet.iInter (fun i => (hP i).discrete_measurable n))
    have hLJ : MeasurableSet LJ := jmLA.inter
      (MeasurableSet.iInter (fun i => (hP i).limit_measurable))
    have H := tendsto_measureReal_of_weaklyCalibratedBits μ hWeak F hLaw tests limits hc J LJ hJ hLJ
      (fun n x y h => by
        have h₁ (i : ι) : x ∈ A i n ↔ y ∈ LA i := h (.inl i)
        have h₂ (i : {i // i ≠ o}) : x ∈ P i n ↔ y ∈ LP i := h (.inr i)
        simp only [J, LJ, mem_inter_iff, mem_iInter, h₁, h₂])
    refine H.congr (fun n => ?_)
    rw [star_with_arms_boolean _ _ _ _ z o haδ]

#print axioms star_with_arms_boolean
#print axioms weak_plane_joint
end KiwiLean.R404.Triangular.PlaneFusion
