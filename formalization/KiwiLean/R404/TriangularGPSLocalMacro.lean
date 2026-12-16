import KiwiLean.R404.TriangularShortcutLocalMacro
import KiwiLean.R404.TriangularGPSStateLimitAdapter
import KiwiLean.R404.TriangularMultipointArmPower

/-! R404 §3 Eq. (6) from a common GPS state law, an arbitrary positive
range of ordinary annulus lower bounds, and the explicit microscopic
arm estimates (rather than a pivotal-sum premise). -/

noncomputable section

open Set Filter Function MeasureTheory ProbabilityTheory Metric
open scoped ENNReal NNReal Topology

namespace KiwiLean.R404.Triangular

universe u

theorem ShortcutLocalMacroQuadInputs.nonemptyOfGPSStateLimit {ι σ : Type*} {State : Type u}
    [TopologicalSpace State] [MeasurableSpace State] [OpensMeasurableSpace State] [MeasurableEq State]
    {D : ShortcutQuadTopology State} (E : ShortcutQuadStateEncoding D)
    (law : ℝ → Measure State) (fourArm : ℝ → ℝ)
    (gps : GPSStateLimitInput E law fourArm) {z : ι → PhysicalPlane} {o : ι} {lam c₄ : ℝ}
    (f : σ → NearCriticalMultipointPath z o lam)
    (hFour : Tendsto (fun R : ℝ => fourArm R*R^(5/4 : ℝ)) atTop (𝓝 c₄))
    (straighten : ShortcutArcStraightening PhysicalPlane)
    (ordinary : ∀ j, ∃ q C β : ℝ, 0 < q ∧ q ≤ 1 ∧ 0 ≤ C ∧ 0 < β ∧
      ShortcutUnitPublishedInputs (f j).p q C β)
    (armLower : ∃ bMax > (0 : ℝ), ∀ (j : σ) (i : ι) (a b : ℝ), 0 < a → a < b → b < bMax →
      ∃ c : ℝ, 0 < c ∧ ∀ᶠ R in atTop, c ≤ (siteLaw ((f j).p R)).real (locatedDiskArm R (z i) a b)) :
    Nonempty (ShortcutLocalMacroQuadInputs D (law (2*c₄*lam)) f) := by
  obtain ⟨bMax, hbMax, hLower⟩ := armLower
  exact ⟨⟨straighten, ordinary, fun j => (gps (f j).p _ (f j).eventually_probability_interior
    ((f j).tendsto_gpsPhysicalTime hFour)).to_cofinal, bMax, hbMax, hLower⟩⟩

theorem nearCritical_multipoint_cutoff_eq6_at_goodOuterCutoff_of_armPower_and_localQuad
    {ι σ : Type*} [Fintype ι] [Nontrivial ι] [Nonempty σ] {State : Type u}
    [TopologicalSpace State] [MeasurableSpace State] [OpensMeasurableSpace State]
    {D : ShortcutQuadTopology State} {ν : Measure State} [IsFiniteMeasure ν]
    {z : ι → PhysicalPlane} {o : ι} {lam : ℝ} (f : σ → NearCriticalMultipointPath z o lam)
    {Kcut b₀ c η K : ℝ} {q Karm : ℝ≥0}
    (hCut : D.goodOuterCutoff ν Kcut)
    (hb₀ : 0 < b₀) (hc : 0 < c) (hη : 0 < η) (hK₀ : 0 ≤ K) (hz0 : z o = 0)
    (hSep : Pairwise fun i j => 4*b₀ < dist (z i) (z j)) (hFar : ∀ i, dist (z i) 0 + b₀ < Kcut)
    (hq : 0 < q) (hq₁ : q < 1) (hK : 1 ≤ Karm)
    (disk : KiwiLean.R398.Arm.DiskPrefactor c η) (arms : MultipointArmPowerInputs f b₀ K)
    (ordinary : MultipointOrdinaryInputs f b₀ q Karm)
    (quad : ShortcutLocalMacroQuadInputs D ν f) :
    ∃ L : ℝ, ∀ j, Tendsto (fun R : ℝ =>
      R^(armExponent * (Fintype.card ι : ℝ)) * (siteLaw ((f j).p R)).real
        (euclideanJointCutoff R Kcut ((f j).points R))) atTop (𝓝 L) := by
  have H := hFar o
  rw [hz0,dist_self,zero_add] at H
  exact nearCritical_multipoint_cutoff_eq6_of_armPower f hb₀ hc hη hK₀ hz0 hSep hFar hq hq₁ hK disk arms ordinary
    (quad.macroDiskLimits_of_good_cutoff hb₀ (hb₀.trans H) hz0 hSep hCut)

#print axioms ShortcutLocalMacroQuadInputs.nonemptyOfGPSStateLimit
#print axioms nearCritical_multipoint_cutoff_eq6_at_goodOuterCutoff_of_armPower_and_localQuad

end KiwiLean.R404.Triangular
