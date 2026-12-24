import KiwiLean.R404.TriangularShortcutWeakCalibration

/-! R404: weak convergence of the encoded state laws alone yields the
actual joint macroscopic numerator and denominator tests, including the
complemented outer annulus. -/

noncomputable section

open Set Filter MeasureTheory ProbabilityTheory Metric
open scoped ENNReal Topology

namespace KiwiLean.R404.Triangular

/-- Law of the actual encoded lattice at positive mesh denominator. -/
def ShortcutCompactQuadStateEncoding.probabilityLaw {S : Type*}
    [TopologicalSpace S] [MeasurableSpace S] {D : ShortcutQuadTopology S}
    (E : ShortcutCompactQuadStateEncoding D) (R : ℝ) (hR : 0 < R) (p : Set.Icc (0 : ℝ) 1) :
    ProbabilityMeasure S :=
  ⟨(siteLaw p).map (E.encode R),
    (Measure.isProbabilityMeasure_map_iff (E.measurable R hR).aemeasurable).mpr inferInstance⟩

theorem ShortcutCompactQuadStateEncoding.measurePreserving_probabilityLaw {S : Type*}
    [TopologicalSpace S] [MeasurableSpace S] {D : ShortcutQuadTopology S}
    (E : ShortcutCompactQuadStateEncoding D) (R : ℝ) (hR : 0 < R) (p : Set.Icc (0 : ℝ) 1) :
    MeasurePreserving (E.encode R) (siteLaw p) (E.probabilityLaw R hR p : Measure S) :=
  ⟨E.measurable R hR, rfl⟩

theorem tendsto_weak_shortcut_joint {ι : Type*} [Fintype ι] {S : Type*}
    [PseudoMetricSpace S] [MeasurableSpace S] [OpensMeasurableSpace S]
    {D : ShortcutQuadTopology S} (E : ShortcutCompactQuadStateEncoding D) (ν : ProbabilityMeasure S)
    {R : ℕ → ℝ} (hR₀ : ∀ n, 0 < R n) (hR : Tendsto R atTop atTop)
    {p : ℝ → Set.Icc (0 : ℝ) 1}
    (hWeak : Tendsto (fun n => E.probabilityLaw (R n) (hR₀ n) (p (R n))) atTop (𝓝 ν))
    (straighten : ShortcutArcStraightening PhysicalPlane)
    {q C β : ℝ} (hq : 0 < q) (hq₁ : q ≤ 1) (hC : 0 ≤ C) (hβ : 0 < β)
    (raw : ShortcutUnitPublishedInputs p q C β)
    (z : ι → PhysicalPlane) (o : ι) (hz0 : z o = 0)
    {a b δ Kcut : ℝ} (ha : 0 < a) (haδ : a ≤ δ) (hab : a < b) (hδK : δ < Kcut)
    (hSep : ∀ i : {i // i ≠ o}, 2*δ < dist (z o) (z i.val))
    (hArmGood : ∀ i, ShortcutDiagonalGood (fun t => (ν : Measure S).real
      (D.limitAnnulus (z i) t.1 t.2)) a b)
    (hPairGood : ∀ i : {i // i ≠ o}, ShortcutRightGood
      (fun r => (ν : Measure S).real (D.limitPair (z o) (z i.val) r)) δ)
    (hExitGood : ShortcutDiagonalGood (fun t => (ν : Measure S).real
      (D.limitAnnulus 0 t.1 t.2)) δ Kcut) :
    Tendsto (fun n => (siteLaw (p (R n))).real (jointLocatedDiskArms (R n) a b z))
      atTop (𝓝 ((ν : Measure S).real (⋂ i, D.limitAnnulus (z i) a b))) ∧
    Tendsto (fun n => (siteLaw (p (R n))).real
      (jointLocatedDiskArms (R n) a b z ∩ euclideanProxyEvent (R n) δ Kcut z o)) atTop
      (𝓝 ((ν : Measure S).real ((⋂ i, D.limitAnnulus (z i) a b) ∩
        ((⋂ i : {i // i ≠ o}, D.limitPair (z o) (z i.val) δ) ∩ (D.limitAnnulus 0 δ Kcut)ᶜ)))) := by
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
  let Cexit (n : ℕ) := locatedDiskArm (R n) 0 δ Kcut
  let LCexit := D.limitAnnulus 0 δ Kcut
  have hA (i : ι) : WeaklyCalibratedBit μ (ν : Measure S) F (A i) (LA i) :=
    weaklyCalibratedBit_locatedDiskArm E hR straighten hq hq₁ hC hβ raw (ν : Measure S)
      (z i) ha hab (hArmGood i)
  have hδ : 0 < δ := ha.trans_le haδ
  have hP (i : {i // i ≠ o}) : WeaklyCalibratedBit μ (ν : Measure S) F (P i) (LP i) :=
    weaklyCalibratedBit_fullPlaneDiskPair E hR straighten hq hq₁ hC hβ raw (ν : Measure S)
      (z o) (z i.val) hδ (hSep i) (hPairGood i)
  have hExit : WeaklyCalibratedBit μ (ν : Measure S) F Cexit LCexit :=
    weaklyCalibratedBit_locatedDiskArm E hR straighten hq hq₁ hC hβ raw (ν : Measure S)
      0 hδ hδK hExitGood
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
  · let I := ι ⊕ ({i // i ≠ o} ⊕ Unit)
    let tests : I → ℕ → Set Config
      | .inl i => A i
      | .inr (.inl i) => P i
      | .inr (.inr _) => Cexit
    let limits : I → Set S
      | .inl i => LA i
      | .inr (.inl i) => LP i
      | .inr (.inr _) => LCexit
    have hc (i : I) : WeaklyCalibratedBit μ (ν : Measure S) F (tests i) (limits i) := by
      rcases i with i | i
      · exact hA i
      rcases i with i | i
      · exact hP i
      · exact hExit
    let J (n : ℕ) := (⋂ i, A i n) ∩ ((⋂ i, P i n) ∩ (Cexit n)ᶜ)
    let LJ := (⋂ i, LA i) ∩ ((⋂ i, LP i) ∩ LCexitᶜ)
    have hJ (n : ℕ) : MeasurableSet (J n) := (jmA n).inter
      ((MeasurableSet.iInter (fun i => (hP i).discrete_measurable n)).inter
        (hExit.discrete_measurable n).compl)
    have hLJ : MeasurableSet LJ := jmLA.inter
      ((MeasurableSet.iInter (fun i => (hP i).limit_measurable)).inter hExit.limit_measurable.compl)
    have H := tendsto_measureReal_of_weaklyCalibratedBits μ hWeak F hLaw tests limits hc J LJ hJ hLJ
      (fun n x y h => by
        have h₁ (i : ι) : x ∈ A i n ↔ y ∈ LA i := h (.inl i)
        have h₂ (i : {i // i ≠ o}) : x ∈ P i n ↔ y ∈ LP i := h (.inr (.inl i))
        have h₃ : x ∈ Cexit n ↔ y ∈ LCexit := h (.inr (.inr ()))
        simp only [J, LJ, mem_inter_iff, mem_iInter, mem_compl_iff, h₁, h₂, h₃])
    refine H.congr (fun n => ?_)
    rw [joint_arms_proxy_eq_unrestricted_boolean _ _ _ _ _ z o hz0 haδ]

#print axioms ShortcutCompactQuadStateEncoding.measurePreserving_probabilityLaw
#print axioms tendsto_weak_shortcut_joint

end KiwiLean.R404.Triangular
