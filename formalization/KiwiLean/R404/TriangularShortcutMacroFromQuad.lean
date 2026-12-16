import KiwiLean.R404.TriangularShortcutPrimitiveDecisions

/-! R404 §3: simultaneous primitive macroscopic decisions at good
radii. The only probabilistic inputs here concern ordinary
finite-scale estimates and the common GPS/Skorokhod quad law.
The result is the actual two-limit hypothesis used by Eq. (6). -/

noncomputable section

open Set Filter Function MeasureTheory ProbabilityTheory Metric
open scoped ENNReal Topology symmDiff BigOperators

namespace KiwiLean.R404.Triangular

universe u

structure ShortcutMacroQuadInputs {ι σ : Type*} {State : Type u}
    [TopologicalSpace State] [MeasurableSpace State]
    (D : ShortcutQuadTopology State) (ν : Measure State)
    {z : ι → PhysicalPlane} {o : ι} {lam : ℝ} (f : σ → NearCriticalMultipointPath z o lam) where
  straighten : ShortcutArcStraightening PhysicalPlane
  ordinary : ∀ j, ∃ q C β : ℝ, 0 < q ∧ q ≤ 1 ∧ 0 ≤ C ∧ 0 < β ∧
    ShortcutUnitPublishedInputs (f j).p q C β
  cofinal : ∀ j, ShortcutQuadCofinalCouplings D ν (f j).p
  annulusLower : ∀ (j : σ) (i : ι) (a b : ℝ), 0 < a → a < b → b ≤ 1 →
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ R in atTop, c ≤ (siteLaw ((f j).p R)).real (locatedDiskArm R (z i) a b)

theorem ShortcutMacroQuadInputs.goodMultipointDiskRadii_of_good_tests
    {ι σ : Type*} [Fintype ι] [Nontrivial ι] [Nonempty σ] {State : Type u}
    [TopologicalSpace State] [MeasurableSpace State] [OpensMeasurableSpace State]
    {D : ShortcutQuadTopology State} {ν : Measure State} [IsFiniteMeasure ν]
    {z : ι → PhysicalPlane} {o : ι} {lam : ℝ} {f : σ → NearCriticalMultipointPath z o lam}
    (raw : ShortcutMacroQuadInputs D ν f)
    {Kcut b δ a b₀ : ℝ} (ha : 0 < a) (haδ : a ≤ δ) (hδb : δ < b)
    (hb : b < b₀) (hb₁ : b ≤ 1) (hCut : δ < Kcut) (hz0 : z o = 0)
    (hSep : Pairwise (fun i j => 4*b₀ < dist (z i) (z j)))
    (hArmGood : ∀ i, ShortcutDiagonalGood (fun t => ν.real (D.limitAnnulus (z i) t.1 t.2)) a b)
    (hPairGood : ∀ i : {i // i ≠ o}, ShortcutRightGood
      (fun r => ν.real (D.limitPair (z o) (z i.val) r)) δ)
    (hExitGood : ShortcutDiagonalGood (fun t => ν.real (D.limitAnnulus 0 t.1 t.2)) δ Kcut) :
    GoodMultipointDiskRadii f Kcut b δ a := by
  classical
  let LA := ⋂ i, D.limitAnnulus (z i) a b
  let LP := ⋂ i : {i // i ≠ o}, D.limitPair (z o) (z i.val) δ
  let LE := D.limitAnnulus 0 δ Kcut
  have haB : a < b := haδ.trans_lt hδb
  have hδ : 0 < δ := ha.trans_le haδ
  have hLA : MeasurableSet LA := MeasurableSet.iInter (fun i => (D.isOpen_limitAnnulus (z i) a b).measurableSet)
  have hLP : MeasurableSet LP := MeasurableSet.iInter (fun i => (D.isOpen_limitPair (z o) (z i.val) δ).measurableSet)
  have hLE : MeasurableSet LE := (D.isOpen_limitAnnulus 0 δ Kcut).measurableSet
  have hSeq (j : σ) (R : ℕ → ℝ) (hR₀ : ∀ n, 0 < R n) (hR : Tendsto R atTop atTop) :
      Tendsto (fun n => (siteLaw ((f j).p (R n))).real (jointLocatedDiskArms (R n) a b z)) atTop (𝓝 (ν.real LA)) ∧
      Tendsto (fun n => (siteLaw ((f j).p (R n))).real
        (jointLocatedDiskArms (R n) a b z ∩ euclideanProxyEvent (R n) δ Kcut z o)) atTop
        (𝓝 (ν.real (LA ∩ (LP ∩ LEᶜ)))) := by
    obtain ⟨S⟩ := raw.cofinal j R hR₀ hR
    let : MeasurableSpace S.Sample := S.sampleMS
    let : IsProbabilityMeasure S.measure := S.probability
    let K := S.coupling
    let κ := K.decisionLaw
    let _ (n : ℕ) : IsFiniteMeasure (κ n) := K.decisionLaw_finite n
    obtain ⟨q,C,β,hq,hq₁,hC,hβ,H⟩ := raw.ordinary j
    have HArm (i : ι) := K.tendsto_locatedDiskArm_mismatch hR₀ hR raw.straighten hq hq₁ hC hβ H
      (z i) ha haB S.commonLaw (hArmGood i)
    have HPair (i : {i // i ≠ o}) := K.tendsto_fullPlaneDiskPair_mismatch hR₀ hR raw.straighten hq hq₁ hC hβ H
      (z o) (z i.val) hδ (show 2*δ < dist (z o) (z i.val) by
        have h := hSep (Ne.symm i.property)
        linarith only [h,hδb,hb,hδ]) S.commonLaw (hPairGood i)
    have HExit := K.tendsto_locatedDiskArm_mismatch hR₀ hR raw.straighten hq hq₁ hC hβ H 0 hδ hCut S.commonLaw hExitGood
    have HExit' : Tendsto (fun n => (κ n).real (couplingMismatch (locatedDiskArm (R n) 0 δ Kcut)ᶜ LEᶜ))
        atTop (𝓝 0) := by simpa only [couplingMismatch_compl] using HExit
    have HA := tendsto_couplingMismatch_iInter κ HArm
    have HP := tendsto_couplingMismatch_iInter κ HPair
    have HN := tendsto_couplingMismatch_inter κ HA (tendsto_couplingMismatch_inter κ HP HExit')
    have MArm (n : ℕ) : MeasurableSet (⋂ i, locatedDiskArm (R n) (z i) a b) :=
      MeasurableSet.iInter (fun _ => measurableSet_openBetween _ _)
    have MNum (n : ℕ) : MeasurableSet ((⋂ i, locatedDiskArm (R n) (z i) a b) ∩
        ((⋂ i : {i // i ≠ o}, fullPlaneDiskPairTest (R n) δ (z o) (z i.val)) ∩
          (locatedDiskArm (R n) 0 δ Kcut)ᶜ)) :=
      (MArm n).inter ((MeasurableSet.iInter (fun _ => measurableSet_fullPlaneDiskPairTest _ _ _ _)).inter
        (measurableSet_openBetween _ _).compl)
    have hArm := tendsto_measureReal_of_couplingMismatch κ K.decisionLaw_fst (K.decisionLaw_snd S.commonLaw)
      (Eventually.of_forall MArm) hLA HA
    have hNum := tendsto_measureReal_of_couplingMismatch κ K.decisionLaw_fst (K.decisionLaw_snd S.commonLaw)
      (Eventually.of_forall MNum) (hLA.inter (hLP.inter hLE.compl)) HN
    exact ⟨hArm,hNum.congr (fun n => by rw [joint_arms_proxy_eq_unrestricted_boolean _ _ _ _ _ z o hz0 haδ])⟩
  have hA (j : σ) : Tendsto (fun R : ℝ => (siteLaw ((f j).p R)).real (jointLocatedDiskArms R a b z))
      atTop (𝓝 (ν.real LA)) :=
    shortcut_tendsto_atTop_of_positive_sequences (fun R hp hR => (hSeq j R hp hR).1)
  have hN (j : σ) : Tendsto (fun R : ℝ => (siteLaw ((f j).p R)).real
      (jointLocatedDiskArms R a b z ∩ euclideanProxyEvent R δ Kcut z o))
      atTop (𝓝 (ν.real (LA ∩ (LP ∩ LEᶜ)))) :=
    shortcut_tendsto_atTop_of_positive_sequences (fun R hp hR => (hSeq j R hp hR).2)
  let j : σ := Classical.choice inferInstance
  have hOne (i : ι) := raw.annulusLower j i a b ha haB hb₁
  choose c hc hLower using hOne
  have hProd : 0 < ∏ i, c i := Finset.prod_pos (fun i _ => hc i)
  have ht : ∀ᶠ R : ℝ in atTop, (∏ i, c i) ≤ (siteLaw ((f j).p R)).real (jointLocatedDiskArms R a b z) := by
    have hAll := eventually_all.2 hLower
    have hGeom := eventual_multipoint_arm_geometry (f j) (half_pos (ha.trans haB))
      (half_lt_self (ha.trans haB)) hb hSep
    filter_upwards [hAll,hGeom] with R hn ⟨hR,_,hDis,_⟩
    rw [measureReal_joint_locatedDiskArms_eq_prod _ hR z haB hDis]
    exact Finset.prod_le_prod₀ (fun i _ => (hc i).le) (fun i _ => hn i)
  have hPos : 0 < ν.real LA := hProd.trans_le (ge_of_tendsto (hA j) ht)
  exact ⟨_,_,hPos,fun j => ⟨hN j,hA j⟩⟩

#print axioms ShortcutMacroQuadInputs.goodMultipointDiskRadii_of_good_tests

end KiwiLean.R404.Triangular
