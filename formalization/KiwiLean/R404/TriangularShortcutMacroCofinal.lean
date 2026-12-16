import KiwiLean.R404.TriangularShortcutMacroFromQuad
import KiwiLean.R404.TriangularMultipointPivotalLimit

/-! R404 PROOF §3: choose the order of good parameters required by the
manuscript (cutoff, microscopic neighborhoods, pair radii, then very
small source disks). The actual Eq. (6) endpoint no longer assumes
a macroscopic connectivity convergence statement. -/

noncomputable section

open Set Filter Function MeasureTheory ProbabilityTheory Metric
open scoped ENNReal NNReal Topology

namespace KiwiLean.R404.Triangular

universe u

private theorem exists_shortcut_good_radius {P : ℝ → Prop}
    (hP : ∀ᵐ r ∂(volume : Measure ℝ), P r) {a b : ℝ} (h : a < b) :
    ∃ r ∈ Ioo a b, P r := by
  by_contra! hNo
  have H := hP.mono (fun x hx hxI => hNo x hxI hx)
  have H₀ : (volume : Measure ℝ) (Ioo a b) = 0 := measure_eq_zero_iff_ae_notMem.2 H
  rw [Real.volume_Ioo,ENNReal.ofReal_eq_zero] at H₀
  exact (not_le_of_gt (sub_pos.mpr h)) H₀

theorem ShortcutMacroQuadInputs.macroDiskLimits_of_good_cutoff
    {ι σ : Type*} [Fintype ι] [Nontrivial ι] [Nonempty σ] {State : Type u}
    [TopologicalSpace State] [MeasurableSpace State] [OpensMeasurableSpace State]
    {D : ShortcutQuadTopology State} {ν : Measure State} [IsFiniteMeasure ν]
    {z : ι → PhysicalPlane} {o : ι} {lam : ℝ} {f : σ → NearCriticalMultipointPath z o lam}
    (raw : ShortcutMacroQuadInputs D ν f)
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
    (lt_min hB (lt_min hb₀ (show 0 < (1 : ℝ) by norm_num)))
  have hb₀' : b < b₀ := hb.2.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have hb₁ : b ≤ 1 := (hb.2.trans_le ((min_le_right _ _).trans (min_le_right _ _))).le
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
      hb₁ hδK hz0 hSep haG hδPair hδCut⟩

theorem ShortcutMacroQuadInputs.ae_multipoint_macro_disk_limits
    {ι σ : Type*} [Fintype ι] [Nontrivial ι] [Nonempty σ] {State : Type u}
    [TopologicalSpace State] [MeasurableSpace State] [OpensMeasurableSpace State]
    {D : ShortcutQuadTopology State} {ν : Measure State} [IsFiniteMeasure ν]
    {z : ι → PhysicalPlane} {o : ι} {lam : ℝ} {f : σ → NearCriticalMultipointPath z o lam}
    (raw : ShortcutMacroQuadInputs D ν f) {b₀ : ℝ} (hb₀ : 0 < b₀) (hz0 : z o = 0)
    (hSep : Pairwise (fun i j => 4*b₀ < dist (z i) (z j))) :
    ∀ᵐ Kcut ∂(volume : Measure ℝ), 0 < Kcut → MultipointMacroDiskLimits f Kcut :=
  (D.ae_good_annulus_radii 0 ν).mono (fun _ h hK => raw.macroDiskLimits_of_good_cutoff hb₀ hK hz0 hSep h)

theorem nearCritical_multipoint_cutoff_eq6_of_pivotal_and_quad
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
    (quad : ShortcutMacroQuadInputs D ν f) :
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

#print axioms ShortcutMacroQuadInputs.macroDiskLimits_of_good_cutoff
#print axioms nearCritical_multipoint_cutoff_eq6_of_pivotal_and_quad

end KiwiLean.R404.Triangular
