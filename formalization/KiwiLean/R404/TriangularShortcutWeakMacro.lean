import KiwiLean.R404.TriangularShortcutWeakJoint
import KiwiLean.R404.TriangularShortcutFixedGoodCutoff
import KiwiLean.R404.TriangularGPSStateLimitAdapter
import KiwiLean.R404.TriangularMultipointArmPower

/-! R404 §3: the common macroscopic tests and Eq. (6) from the
literal weak state law. No Skorokhod representation, discrete
configuration coupling, pivotal-sum premise, or macro-test
convergence hypothesis is needed. -/

noncomputable section

open Set Filter Function MeasureTheory ProbabilityTheory Metric
open scoped ENNReal NNReal Topology symmDiff BigOperators

namespace KiwiLean.R404.Triangular

universe u

/-- External GPS consequence in its own clock: weak convergence on
the actual quad space along arbitrary positive diverging sequences.
Time evaluation in the published process uses continuity at prescribed
time. No additional coupled process is requested in this interface. -/
def GPSWeakStateLimitInput {State : Type u} [PseudoMetricSpace State]
    [MeasurableSpace State] [OpensMeasurableSpace State]
    {D : ShortcutQuadTopology State} (E : ShortcutCompactQuadStateEncoding D)
    (law : ℝ → ProbabilityMeasure State) (fourArm : ℝ → ℝ) : Prop :=
  ∀ (p : ℝ → Set.Icc (0 : ℝ) 1) (t : ℝ),
    (∀ᶠ R in atTop, (p R : ℝ) ∈ Ioo (0 : ℝ) 1) →
    Tendsto (gpsPhysicalTime fourArm p) atTop (𝓝 t) →
    ∀ (R : ℕ → ℝ) (hR₀ : ∀ n, 0 < R n), Tendsto R atTop atTop →
      Tendsto (fun n => E.probabilityLaw (R n) (hR₀ n) (p (R n))) atTop (𝓝 (law t))

structure ShortcutWeakMacroInputs {ι σ : Type*} {State : Type u}
    [PseudoMetricSpace State] [MeasurableSpace State] [OpensMeasurableSpace State]
    (D : ShortcutQuadTopology State) (ν : ProbabilityMeasure State)
    {z : ι → PhysicalPlane} {o : ι} {lam : ℝ} (f : σ → NearCriticalMultipointPath z o lam) where
  encoding : ShortcutCompactQuadStateEncoding D
  straighten : ShortcutArcStraightening PhysicalPlane
  ordinary : ∀ j, ∃ q C β : ℝ, 0 < q ∧ q ≤ 1 ∧ 0 ≤ C ∧ 0 < β ∧
    ShortcutUnitPublishedInputs (f j).p q C β
  cofinal : ∀ j (R : ℕ → ℝ) (hR₀ : ∀ n, 0 < R n), Tendsto R atTop atTop →
    Tendsto (fun n => encoding.probabilityLaw (R n) (hR₀ n) ((f j).p (R n))) atTop (𝓝 ν)
  maxArmRadius : ℝ
  maxArmRadius_pos : 0 < maxArmRadius
  annulusLower : ∀ (j : σ) (i : ι) (a b : ℝ), 0 < a → a < b → b < maxArmRadius →
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ R in atTop, c ≤ (siteLaw ((f j).p R)).real (locatedDiskArm R (z i) a b)

theorem ShortcutWeakMacroInputs.nonemptyOfGPSWeakStateLimit {ι σ : Type*} {State : Type u}
    [PseudoMetricSpace State] [MeasurableSpace State] [OpensMeasurableSpace State]
    {D : ShortcutQuadTopology State} (E : ShortcutCompactQuadStateEncoding D)
    (law : ℝ → ProbabilityMeasure State) (fourArm : ℝ → ℝ)
    (gps : GPSWeakStateLimitInput E law fourArm) {z : ι → PhysicalPlane} {o : ι} {lam c₄ : ℝ}
    (f : σ → NearCriticalMultipointPath z o lam)
    (hFour : Tendsto (fun R : ℝ => fourArm R*R^(5/4 : ℝ)) atTop (𝓝 c₄))
    (straighten : ShortcutArcStraightening PhysicalPlane)
    (ordinary : ∀ j, ∃ q C β : ℝ, 0 < q ∧ q ≤ 1 ∧ 0 ≤ C ∧ 0 < β ∧
      ShortcutUnitPublishedInputs (f j).p q C β)
    (armLower : ∃ bMax > (0 : ℝ), ∀ (j : σ) (i : ι) (a b : ℝ), 0 < a → a < b → b < bMax →
      ∃ c : ℝ, 0 < c ∧ ∀ᶠ R in atTop, c ≤ (siteLaw ((f j).p R)).real (locatedDiskArm R (z i) a b)) :
    Nonempty (ShortcutWeakMacroInputs D (law (2*c₄*lam)) f) := by
  obtain ⟨bMax, hbMax, hLower⟩ := armLower
  exact ⟨⟨E, straighten, ordinary, fun j => gps (f j).p _ (f j).eventually_probability_interior
    ((f j).tendsto_gpsPhysicalTime hFour), bMax, hbMax, hLower⟩⟩

theorem ShortcutWeakMacroInputs.goodMultipointDiskRadii_of_good_tests
    {ι σ : Type*} [Fintype ι] [Nontrivial ι] [Nonempty σ] {State : Type u}
    [PseudoMetricSpace State] [MeasurableSpace State] [OpensMeasurableSpace State]
    {D : ShortcutQuadTopology State} {ν : ProbabilityMeasure State}
    {z : ι → PhysicalPlane} {o : ι} {lam : ℝ} {f : σ → NearCriticalMultipointPath z o lam}
    (raw : ShortcutWeakMacroInputs D ν f)
    {Kcut b δ a b₀ : ℝ} (ha : 0 < a) (haδ : a ≤ δ) (hδb : δ < b)
    (hb : b < b₀) (hbPort : b < raw.maxArmRadius) (hCut : δ < Kcut) (hz0 : z o = 0)
    (hSep : Pairwise (fun i j => 4*b₀ < dist (z i) (z j)))
    (hArmGood : ∀ i, ShortcutDiagonalGood (fun t => (ν : Measure State).real (D.limitAnnulus (z i) t.1 t.2)) a b)
    (hPairGood : ∀ i : {i // i ≠ o}, ShortcutRightGood
      (fun r => (ν : Measure State).real (D.limitPair (z o) (z i.val) r)) δ)
    (hExitGood : ShortcutDiagonalGood (fun t => (ν : Measure State).real (D.limitAnnulus 0 t.1 t.2)) δ Kcut) :
    GoodMultipointDiskRadii f Kcut b δ a := by
  classical
  let LA := ⋂ i, D.limitAnnulus (z i) a b
  let LP := ⋂ i : {i // i ≠ o}, D.limitPair (z o) (z i.val) δ
  let LE := D.limitAnnulus 0 δ Kcut
  have haB : a < b := haδ.trans_lt hδb
  have hδ : 0 < δ := ha.trans_le haδ
  have hSeq (j : σ) (R : ℕ → ℝ) (hR₀ : ∀ n, 0 < R n) (hR : Tendsto R atTop atTop) :
      Tendsto (fun n => (siteLaw ((f j).p (R n))).real (jointLocatedDiskArms (R n) a b z)) atTop (𝓝 ((ν : Measure State).real LA)) ∧
      Tendsto (fun n => (siteLaw ((f j).p (R n))).real
        (jointLocatedDiskArms (R n) a b z ∩ euclideanProxyEvent (R n) δ Kcut z o)) atTop
        (𝓝 ((ν : Measure State).real (LA ∩ (LP ∩ LEᶜ)))) := by
    obtain ⟨q,C,β,hq,hq₁,hC,hβ,H⟩ := raw.ordinary j
    exact tendsto_weak_shortcut_joint raw.encoding ν hR₀ hR (raw.cofinal j R hR₀ hR)
      raw.straighten hq hq₁ hC hβ H z o hz0 ha haδ haB hCut
      (fun i => by have h := hSep (Ne.symm i.property); linarith only [h,hδb,hb,hδ])
      hArmGood hPairGood hExitGood
  have hA (j : σ) : Tendsto (fun R : ℝ => (siteLaw ((f j).p R)).real (jointLocatedDiskArms R a b z))
      atTop (𝓝 ((ν : Measure State).real LA)) :=
    shortcut_tendsto_atTop_of_positive_sequences (fun R hp hR => (hSeq j R hp hR).1)
  have hN (j : σ) : Tendsto (fun R : ℝ => (siteLaw ((f j).p R)).real
      (jointLocatedDiskArms R a b z ∩ euclideanProxyEvent R δ Kcut z o))
      atTop (𝓝 ((ν : Measure State).real (LA ∩ (LP ∩ LEᶜ)))) :=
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
  have hPos : 0 < (ν : Measure State).real LA := hProd.trans_le (ge_of_tendsto (hA j) ht)
  exact ⟨_,_,hPos,fun j => ⟨hN j,hA j⟩⟩


private theorem exists_shortcut_good_radius {P : ℝ → Prop}
    (hP : ∀ᵐ r ∂(volume : Measure ℝ), P r) {a b : ℝ} (h : a < b) :
    ∃ r ∈ Ioo a b, P r := by
  by_contra! hNo
  have H := hP.mono (fun x hx hxI => hNo x hxI hx)
  have H₀ : (volume : Measure ℝ) (Ioo a b) = 0 := measure_eq_zero_iff_ae_notMem.2 H
  rw [Real.volume_Ioo,ENNReal.ofReal_eq_zero] at H₀
  exact (not_le_of_gt (sub_pos.mpr h)) H₀

theorem ShortcutWeakMacroInputs.macroDiskLimits_of_good_cutoff
    {ι σ : Type*} [Fintype ι] [Nontrivial ι] [Nonempty σ] {State : Type u}
    [PseudoMetricSpace State] [MeasurableSpace State] [OpensMeasurableSpace State]
    {D : ShortcutQuadTopology State} {ν : ProbabilityMeasure State}
    {z : ι → PhysicalPlane} {o : ι} {lam : ℝ} {f : σ → NearCriticalMultipointPath z o lam}
    (raw : ShortcutWeakMacroInputs D ν f)
    {Kcut b₀ : ℝ} (hb₀ : 0 < b₀) (hCut : 0 < Kcut) (hz0 : z o = 0)
    (hSep : Pairwise (fun i j => 4*b₀ < dist (z i) (z j)))
    (hCutGood : ∀ᵐ δ ∂(volume : Measure ℝ),
      ShortcutDiagonalGood (fun t => (ν : Measure State).real (D.limitAnnulus 0 t.1 t.2)) δ Kcut) :
    MultipointMacroDiskLimits f Kcut := by
  have hAllB : ∀ᵐ b ∂(volume : Measure ℝ), ∀ i, ∀ᵐ r ∂(volume : Measure ℝ),
      ShortcutDiagonalGood (fun t => (ν : Measure State).real (D.limitAnnulus (z i) t.1 t.2)) r b :=
    ae_all_iff.2 (fun i => D.ae_good_annulus_radii (z i) (ν : Measure State))
  have hAllPair : ∀ᵐ δ ∂(volume : Measure ℝ), ∀ i : {i // i ≠ o},
      ShortcutRightGood (fun r => (ν : Measure State).real (D.limitPair (z o) (z i.val) r)) δ :=
    ae_all_iff.2 (fun i => D.ae_good_pair_radii (z o) (z i.val) (ν : Measure State))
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
      ShortcutDiagonalGood (fun t => (ν : Measure State).real (D.limitAnnulus (z i) t.1 t.2)) r b := ae_all_iff.2 hbG
  obtain ⟨a,ha,haG⟩ := exists_shortcut_good_radius haGood (lt_min hN hδ.1)
  exact ⟨a,⟨ha.1,ha.2.trans_le (min_le_left _ _)⟩,
    raw.goodMultipointDiskRadii_of_good_tests ha.1 (ha.2.trans_le (min_le_right _ _)).le hδb hb₀'
      hbPort hδK hz0 hSep haG hδPair hδCut⟩

theorem ShortcutWeakMacroInputs.ae_multipoint_macro_disk_limits
    {ι σ : Type*} [Fintype ι] [Nontrivial ι] [Nonempty σ] {State : Type u}
    [PseudoMetricSpace State] [MeasurableSpace State] [OpensMeasurableSpace State]
    {D : ShortcutQuadTopology State} {ν : ProbabilityMeasure State}
    {z : ι → PhysicalPlane} {o : ι} {lam : ℝ} {f : σ → NearCriticalMultipointPath z o lam}
    (raw : ShortcutWeakMacroInputs D ν f) {b₀ : ℝ} (hb₀ : 0 < b₀) (hz0 : z o = 0)
    (hSep : Pairwise (fun i j => 4*b₀ < dist (z i) (z j))) :
    ∀ᵐ Kcut ∂(volume : Measure ℝ), 0 < Kcut → MultipointMacroDiskLimits f Kcut :=
  (D.ae_good_annulus_radii 0 (ν : Measure State)).mono (fun _ h hK => raw.macroDiskLimits_of_good_cutoff hb₀ hK hz0 hSep h)

theorem nearCritical_multipoint_cutoff_eq6_at_goodOuterCutoff_of_armPower_and_weakQuad
    {ι σ : Type*} [Fintype ι] [Nontrivial ι] [Nonempty σ] {State : Type u}
    [PseudoMetricSpace State] [MeasurableSpace State] [OpensMeasurableSpace State]
    {D : ShortcutQuadTopology State} {ν : ProbabilityMeasure State}
    {z : ι → PhysicalPlane} {o : ι} {lam : ℝ} (f : σ → NearCriticalMultipointPath z o lam)
    {Kcut b₀ c η K : ℝ} {q Karm : ℝ≥0}
    (hCut : D.goodOuterCutoff (ν : Measure State) Kcut)
    (hb₀ : 0 < b₀) (hc : 0 < c) (hη : 0 < η) (hK₀ : 0 ≤ K) (hz0 : z o = 0)
    (hSep : Pairwise fun i j => 4*b₀ < dist (z i) (z j)) (hFar : ∀ i, dist (z i) 0 + b₀ < Kcut)
    (hq : 0 < q) (hq₁ : q < 1) (hK : 1 ≤ Karm)
    (disk : KiwiLean.R398.Arm.DiskPrefactor c η) (arms : MultipointArmPowerInputs f b₀ K)
    (ordinary : MultipointOrdinaryInputs f b₀ q Karm)
    (quad : ShortcutWeakMacroInputs D ν f) :
    ∃ L : ℝ, ∀ j, Tendsto (fun R : ℝ =>
      R^(armExponent * (Fintype.card ι : ℝ)) * (siteLaw ((f j).p R)).real
        (euclideanJointCutoff R Kcut ((f j).points R))) atTop (𝓝 L) := by
  have H := hFar o
  rw [hz0,dist_self,zero_add] at H
  exact nearCritical_multipoint_cutoff_eq6_of_armPower f hb₀ hc hη hK₀ hz0 hSep hFar hq hq₁ hK disk arms ordinary
    (quad.macroDiskLimits_of_good_cutoff hb₀ (hb₀.trans H) hz0 hSep hCut)

#print axioms ShortcutWeakMacroInputs.nonemptyOfGPSWeakStateLimit
#print axioms ShortcutWeakMacroInputs.macroDiskLimits_of_good_cutoff
#print axioms nearCritical_multipoint_cutoff_eq6_at_goodOuterCutoff_of_armPower_and_weakQuad

end KiwiLean.R404.Triangular
