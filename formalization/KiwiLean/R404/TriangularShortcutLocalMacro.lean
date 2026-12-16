import KiwiLean.R404.TriangularShortcutFixedGoodCutoff

/-! R404 §3: the annulus probability needs a positive lower bound
only below one arbitrary positive fixed outer scale. Cofinal radius
selection respects this cutoff; the scale can depend on the limiting
parameter of the family. The macroscopic clock and excursion proofs
are unchanged. -/

noncomputable section

open Set Filter Function MeasureTheory ProbabilityTheory Metric
open scoped ENNReal NNReal Topology symmDiff BigOperators

namespace KiwiLean.R404.Triangular

universe u

structure ShortcutLocalMacroQuadInputs {ι σ : Type*} {State : Type u}
    [TopologicalSpace State] [MeasurableSpace State]
    (D : ShortcutQuadTopology State) (ν : Measure State)
    {z : ι → PhysicalPlane} {o : ι} {lam : ℝ} (f : σ → NearCriticalMultipointPath z o lam) where
  straighten : ShortcutArcStraightening PhysicalPlane
  ordinary : ∀ j, ∃ q C β : ℝ, 0 < q ∧ q ≤ 1 ∧ 0 ≤ C ∧ 0 < β ∧
    ShortcutUnitPublishedInputs (f j).p q C β
  cofinal : ∀ j, ShortcutQuadCofinalCouplings D ν (f j).p
  maxArmRadius : ℝ
  maxArmRadius_pos : 0 < maxArmRadius
  annulusLower : ∀ (j : σ) (i : ι) (a b : ℝ), 0 < a → a < b → b < maxArmRadius →
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ R in atTop, c ≤ (siteLaw ((f j).p R)).real (locatedDiskArm R (z i) a b)

theorem ShortcutLocalMacroQuadInputs.goodMultipointDiskRadii_of_good_tests
    {ι σ : Type*} [Fintype ι] [Nontrivial ι] [Nonempty σ] {State : Type u}
    [TopologicalSpace State] [MeasurableSpace State] [OpensMeasurableSpace State]
    {D : ShortcutQuadTopology State} {ν : Measure State} [IsFiniteMeasure ν]
    {z : ι → PhysicalPlane} {o : ι} {lam : ℝ} {f : σ → NearCriticalMultipointPath z o lam}
    (raw : ShortcutLocalMacroQuadInputs D ν f)
    {Kcut b δ a b₀ : ℝ} (ha : 0 < a) (haδ : a ≤ δ) (hδb : δ < b)
    (hb : b < b₀) (hbPort : b < raw.maxArmRadius) (hCut : δ < Kcut) (hz0 : z o = 0)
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
  have hOne (i : ι) := raw.annulusLower j i a b ha haB hbPort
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


private theorem exists_shortcut_good_radius {P : ℝ → Prop}
    (hP : ∀ᵐ r ∂(volume : Measure ℝ), P r) {a b : ℝ} (h : a < b) :
    ∃ r ∈ Ioo a b, P r := by
  by_contra! hNo
  have H := hP.mono (fun x hx hxI => hNo x hxI hx)
  have H₀ : (volume : Measure ℝ) (Ioo a b) = 0 := measure_eq_zero_iff_ae_notMem.2 H
  rw [Real.volume_Ioo,ENNReal.ofReal_eq_zero] at H₀
  exact (not_le_of_gt (sub_pos.mpr h)) H₀

theorem ShortcutLocalMacroQuadInputs.macroDiskLimits_of_good_cutoff
    {ι σ : Type*} [Fintype ι] [Nontrivial ι] [Nonempty σ] {State : Type u}
    [TopologicalSpace State] [MeasurableSpace State] [OpensMeasurableSpace State]
    {D : ShortcutQuadTopology State} {ν : Measure State} [IsFiniteMeasure ν]
    {z : ι → PhysicalPlane} {o : ι} {lam : ℝ} {f : σ → NearCriticalMultipointPath z o lam}
    (raw : ShortcutLocalMacroQuadInputs D ν f)
    {Kcut b₀ : ℝ} (hb₀ : 0 < b₀) (hCut : 0 < Kcut) (hz0 : z o = 0)
    (hSep : Pairwise (fun i j => 4*b₀ < dist (z i) (z j)))
    (hCutGood : ∀ᵐ δ ∂(volume : Measure ℝ),
      ShortcutDiagonalGood (fun t => ν.real (D.limitAnnulus 0 t.1 t.2)) δ Kcut) :
    MultipointMacroDiskLimits f Kcut := by
  have hAllB : ∀ᵐ b ∂(volume : Measure ℝ), ∀ i, ∀ᵐ r ∂(volume : Measure ℝ),
      ShortcutDiagonalGood (fun t => ν.real (D.limitAnnulus (z i) t.1 t.2)) r b :=
    ae_all_iff.2 (fun i => D.ae_good_annulus_radii (z i) ν)
  have hAllPair : ∀ᵐ δ ∂(volume : Measure ℝ), ∀ i : {i // i ≠ o},
      ShortcutRightGood (fun r => ν.real (D.limitPair (z o) (z i.val) r)) δ :=
    ae_all_iff.2 (fun i => D.ae_good_pair_radii (z o) (z i.val) ν)
  intro B hB
  obtain ⟨b,hb,hbG⟩ := exists_shortcut_good_radius hAllB
    (lt_min hB (lt_min hb₀ raw.maxArmRadius_pos))
  have hb₀' : b < b₀ := hb.2.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have hbPort : b < raw.maxArmRadius := hb.2.trans_le ((min_le_right _ _).trans (min_le_right _ _))
  refine ⟨b,⟨hb.1,hb.2.trans_le (min_le_left _ _)⟩,fun E hE => ?_⟩
  obtain ⟨δ,hδ,⟨hδPair,hδCut⟩⟩ := exists_shortcut_good_radius (hAllPair.and hCutGood)
    (lt_min hE (lt_min hb.1 hCut))
  have hδb : δ < b := hδ.2.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have hδK : δ < Kcut := hδ.2.trans_le ((min_le_right _ _).trans (min_le_right _ _))
  refine ⟨δ,⟨hδ.1,hδ.2.trans_le (min_le_left _ _)⟩,fun N hN => ?_⟩
  have haGood : ∀ᵐ r ∂(volume : Measure ℝ), ∀ i,
      ShortcutDiagonalGood (fun t => ν.real (D.limitAnnulus (z i) t.1 t.2)) r b := ae_all_iff.2 hbG
  obtain ⟨a,ha,haG⟩ := exists_shortcut_good_radius haGood (lt_min hN hδ.1)
  exact ⟨a,⟨ha.1,ha.2.trans_le (min_le_left _ _)⟩,
    raw.goodMultipointDiskRadii_of_good_tests ha.1 (ha.2.trans_le (min_le_right _ _)).le hδb hb₀'
      hbPort hδK hz0 hSep haG hδPair hδCut⟩

theorem ShortcutLocalMacroQuadInputs.ae_multipoint_macro_disk_limits
    {ι σ : Type*} [Fintype ι] [Nontrivial ι] [Nonempty σ] {State : Type u}
    [TopologicalSpace State] [MeasurableSpace State] [OpensMeasurableSpace State]
    {D : ShortcutQuadTopology State} {ν : Measure State} [IsFiniteMeasure ν]
    {z : ι → PhysicalPlane} {o : ι} {lam : ℝ} {f : σ → NearCriticalMultipointPath z o lam}
    (raw : ShortcutLocalMacroQuadInputs D ν f) {b₀ : ℝ} (hb₀ : 0 < b₀) (hz0 : z o = 0)
    (hSep : Pairwise (fun i j => 4*b₀ < dist (z i) (z j))) :
    ∀ᵐ Kcut ∂(volume : Measure ℝ), 0 < Kcut → MultipointMacroDiskLimits f Kcut :=
  (D.ae_good_annulus_radii 0 ν).mono (fun _ h hK => raw.macroDiskLimits_of_good_cutoff hb₀ hK hz0 hSep h)

theorem nearCritical_multipoint_cutoff_eq6_of_pivotal_and_local_quad
    {ι σ : Type*} [Fintype ι] [Nontrivial ι] [Nonempty σ] {State : Type u}
    [TopologicalSpace State] [MeasurableSpace State] [OpensMeasurableSpace State]
    {D : ShortcutQuadTopology State} {ν : Measure State} [IsFiniteMeasure ν]
    {z : ι → PhysicalPlane} {o : ι} {lam : ℝ} (f : σ → NearCriticalMultipointPath z o lam)
    {b₀ c η K : ℝ} {q Karm : ℝ≥0}
    (hb₀ : 0 < b₀) (hc : 0 < c) (hη : 0 < η) (hK₀ : 0 ≤ K) (hz0 : z o = 0)
    (hSep : Pairwise fun i j => 4*b₀ < dist (z i) (z j))
    (hq : 0 < q) (hq₁ : q < 1) (hK : 1 ≤ Karm)
    (disk : KiwiLean.R398.Arm.DiskPrefactor c η) (growth : CenteredArmPivotalGrowth f b₀ K)
    (ordinary : MultipointOrdinaryInputs f b₀ q Karm)
    (quad : ShortcutLocalMacroQuadInputs D ν f) :
    ∀ᵐ Kcut ∂(volume : Measure ℝ), (∀ i, dist (z i) 0 + b₀ < Kcut) →
      ∃ L : ℝ, ∀ j, Tendsto (fun R : ℝ =>
        R^(armExponent * (Fintype.card ι : ℝ)) * (siteLaw ((f j).p R)).real
          (euclideanJointCutoff R Kcut ((f j).points R))) atTop (𝓝 L) := by
  filter_upwards [quad.ae_multipoint_macro_disk_limits hb₀ hz0 hSep] with Kcut hKcut
  intro hFar
  have H := hFar o
  rw [hz0,dist_self,zero_add] at H
  exact nearCritical_multipoint_cutoff_eq6_of_pivotal f hb₀ hc hη hK₀ hz0 hSep hFar hq hq₁ hK disk growth ordinary
    (hKcut (hb₀.trans H))


#print axioms ShortcutLocalMacroQuadInputs.macroDiskLimits_of_good_cutoff
#print axioms nearCritical_multipoint_cutoff_eq6_of_pivotal_and_local_quad

end KiwiLean.R404.Triangular
