import KiwiLean.R404.TriangularGPSStateLimitAdapter

/-! R404 PROOF §3: choose the full-measure family of outer cutoffs
only from the common continuum law, before choosing any finite collection
of spatial marks or a microscopic parameter sequence. This is the
quantifier order needed to integrate the literal Eq. (6) limits. -/

noncomputable section

open Set Filter Function MeasureTheory ProbabilityTheory Metric
open scoped ENNReal NNReal Topology

namespace KiwiLean.R404.Triangular

universe u

def ShortcutQuadTopology.goodOuterCutoff {State : Type u}
    [TopologicalSpace State] [MeasurableSpace State]
    (D : ShortcutQuadTopology State) (ν : Measure State) (Kcut : ℝ) : Prop :=
  ∀ᵐ δ ∂(volume : Measure ℝ),
    ShortcutDiagonalGood (fun t => ν.real (D.limitAnnulus 0 t.1 t.2)) δ Kcut

theorem ShortcutQuadTopology.ae_goodOuterCutoff {State : Type u}
    [TopologicalSpace State] [MeasurableSpace State] [OpensMeasurableSpace State]
    (D : ShortcutQuadTopology State) (ν : Measure State) [IsFiniteMeasure ν] :
    ∀ᵐ Kcut ∂(volume : Measure ℝ), D.goodOuterCutoff ν Kcut :=
  D.ae_good_annulus_radii 0 ν

/-- Fixed good cutoff version. The good-cutoff hypothesis contains no
marks, no path family, and no lattice rounding choices. -/
theorem nearCritical_multipoint_cutoff_eq6_at_goodOuterCutoff
    {ι σ : Type*} [Fintype ι] [Nontrivial ι] [Nonempty σ] {State : Type u}
    [TopologicalSpace State] [MeasurableSpace State] [OpensMeasurableSpace State]
    {D : ShortcutQuadTopology State} {ν : Measure State} [IsFiniteMeasure ν]
    {z : ι → PhysicalPlane} {o : ι} {lam : ℝ} (f : σ → NearCriticalMultipointPath z o lam)
    {Kcut b₀ c η K : ℝ} {q Karm : ℝ≥0}
    (hCut : D.goodOuterCutoff ν Kcut)
    (hb₀ : 0 < b₀) (hc : 0 < c) (hη : 0 < η) (hK₀ : 0 ≤ K) (hz0 : z o = 0)
    (hSep : Pairwise fun i j => 4*b₀ < dist (z i) (z j)) (hFar : ∀ i, dist (z i) 0 + b₀ < Kcut)
    (hq : 0 < q) (hq₁ : q < 1) (hK : 1 ≤ Karm)
    (disk : KiwiLean.R398.Arm.DiskPrefactor c η) (growth : CenteredArmPivotalGrowth f b₀ K)
    (ordinary : MultipointOrdinaryInputs f b₀ q Karm)
    (quad : ShortcutMacroQuadInputs D ν f) :
    ∃ L : ℝ, ∀ j, Tendsto (fun R : ℝ =>
      R^(armExponent * (Fintype.card ι : ℝ)) * (siteLaw ((f j).p R)).real
        (euclideanJointCutoff R Kcut ((f j).points R))) atTop (𝓝 L) := by
  have H := hFar o
  rw [hz0,dist_self,zero_add] at H
  exact nearCritical_multipoint_cutoff_eq6_of_pivotal f hb₀ hc hη hK₀ hz0 hSep hFar hq hq₁ hK disk growth ordinary
    (quad.macroDiskLimits_of_good_cutoff hb₀ (hb₀.trans H) hz0 hSep hCut)

#print axioms ShortcutQuadTopology.ae_goodOuterCutoff
#print axioms nearCritical_multipoint_cutoff_eq6_at_goodOuterCutoff

end KiwiLean.R404.Triangular
