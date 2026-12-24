import KiwiLean.R404.TriangularMultipointArmPower
import KiwiLean.R404.TriangularShortcutMacroCofinal

/-! # The joint microscopic and macro-quad handoff for R404 (6)

The finite pivotal growth and the macroscopic disk-connectivity
limit are derived in the same endpoint. Actual near-critical
arm/ordinary coupling bounds and the compatible quad inputs are
still explicit. -/

namespace KiwiLean.R404.Triangular

open Set Filter MeasureTheory ProbabilityTheory Metric
open scoped ENNReal NNReal Topology
noncomputable section

universe u

theorem nearCritical_multipoint_cutoff_eq6_of_armPower_and_quad
    {ι σ : Type*} [Fintype ι] [Nontrivial ι] [Nonempty σ] {State : Type u}
    [TopologicalSpace State] [MeasurableSpace State] [OpensMeasurableSpace State]
    {D : ShortcutQuadTopology State} {ν : Measure State} [IsFiniteMeasure ν]
    {z : ι → PhysicalPlane} {o : ι} {lam : ℝ} (f : σ → NearCriticalMultipointPath z o lam)
    {b₀ c η K : ℝ} {q Karm : ℝ≥0}
    (hb₀ : 0<b₀) (hc : 0<c) (hη : 0<η) (hK₀ : 0≤K) (hz0 : z o=0)
    (hSep : Pairwise fun i j => 4*b₀<dist (z i) (z j))
    (hq : 0<q) (hq₁ : q<1) (hK : 1≤Karm)
    (disk : KiwiLean.R398.Arm.DiskPrefactor c η) (arms : MultipointArmPowerInputs f b₀ K)
    (ordinary : MultipointOrdinaryInputs f b₀ q Karm)
    (quad : ShortcutMacroQuadInputs D ν f) :
    ∀ᵐ Kcut ∂(volume : Measure ℝ), (∀ i, dist (z i) 0+b₀<Kcut) →
      ∃ L : ℝ, ∀ j, Tendsto (fun R : ℝ =>
        R^(armExponent * (Fintype.card ι : ℝ)) * (siteLaw ((f j).p R)).real
          (euclideanJointCutoff R Kcut ((f j).points R))) atTop (𝓝 L) :=
  nearCritical_multipoint_cutoff_eq6_of_pivotal_and_quad f hb₀ hc hη
    (Pivotal.pivotalSumConstant_nonneg hK₀) hz0 hSep hq hq₁ hK disk
    (centeredArmPivotalGrowth_of_armPower arms) ordinary quad

#print axioms nearCritical_multipoint_cutoff_eq6_of_armPower_and_quad

end
end KiwiLean.R404.Triangular

