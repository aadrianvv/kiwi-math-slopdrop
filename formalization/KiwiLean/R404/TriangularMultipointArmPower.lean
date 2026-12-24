import KiwiLean.R404.TriangularPivotalUpper
import KiwiLean.R404.TriangularMultipointPivotalLimit

/-! # The finite microscopic handoff to the actual multipoint limit

The Russo pivotal growth premise of the multipoint limit is
discharged solely by the displayed near-critical arm inputs.
The macro disk convergence and ordinary coupling inputs are not
changed or asserted here. -/

namespace KiwiLean.R404.Triangular

open Set Filter MeasureTheory ProbabilityTheory
open KiwiLean.R398.Arm
open scoped ENNReal NNReal Topology
noncomputable section

def MultipointArmPowerInputs {ι σ : Type*} {z : ι → PhysicalPlane} {o : ι} {lam : ℝ}
    (f : σ → NearCriticalMultipointPath z o lam) (b₀ K : ℝ) : Prop :=
  ∀ j b, 0<b → b<2*b₀ → ∀ᶠ R in atTop,
    ∀ q : Set.Icc (0:ℝ) 1,
      (q:ℝ)∈Ioo (min (critical:ℝ) ((f j).p R:ℝ)) (max (critical:ℝ) ((f j).p R:ℝ)) →
      Pivotal.ArmPower q (b*R) K

theorem centeredArmPivotalGrowth_of_armPower {ι σ : Type*} {z : ι → PhysicalPlane}
    {o : ι} {lam : ℝ} {f : σ → NearCriticalMultipointPath z o lam} {b₀ K : ℝ}
    (arms : MultipointArmPowerInputs f b₀ K) :
    CenteredArmPivotalGrowth f b₀ (Pivotal.pivotalSumConstant K) := by
  intro j b hb hb₀
  filter_upwards [arms j b hb hb₀,eventually_ge_atTop (65536/b)] with R h Rge
  intro q hq
  have large := (div_le_iff₀ hb).mp Rge
  exact (h q hq).pivotal_sum (by nlinarith only [large])

theorem nearCritical_multipoint_cutoff_eq6_of_armPower {ι σ : Type*}
    [Fintype ι] [Nontrivial ι] [Nonempty σ]
    {z : ι → PhysicalPlane} {o : ι} {lam : ℝ} (f : σ → NearCriticalMultipointPath z o lam)
    {Kcut b₀ c η K : ℝ} {q Karm : ℝ≥0}
    (hb₀ : 0<b₀) (hc : 0<c) (hη : 0<η) (hK₀ : 0≤K)
    (hz0 : z o=0) (hSep : Pairwise fun i j => 4*b₀<dist (z i) (z j))
    (hFar : ∀ i, dist (z i) 0+b₀<Kcut)
    (hq : 0<q) (hq₁ : q<1) (hK : 1≤Karm)
    (disk : DiskPrefactor c η) (arms : MultipointArmPowerInputs f b₀ K)
    (ordinary : MultipointOrdinaryInputs f b₀ q Karm)
    (macroLimits : MultipointMacroDiskLimits f Kcut) :
    ∃ L : ℝ, ∀ j, Tendsto (fun R : ℝ =>
      R^(armExponent * (Fintype.card ι : ℝ)) * (siteLaw ((f j).p R)).real
        (euclideanJointCutoff R Kcut ((f j).points R))) atTop (𝓝 L) :=
  nearCritical_multipoint_cutoff_eq6_of_pivotal f hb₀ hc hη
    (Pivotal.pivotalSumConstant_nonneg hK₀) hz0 hSep hFar hq hq₁ hK disk
    (centeredArmPivotalGrowth_of_armPower arms) ordinary macroLimits

#print axioms centeredArmPivotalGrowth_of_armPower
#print axioms nearCritical_multipoint_cutoff_eq6_of_armPower

end
end KiwiLean.R404.Triangular

