import KiwiLean.R404.TriangularEuclideanArmRusso
import KiwiLean.R404.TriangularRelocatedArmStability
import KiwiLean.R404.TriangularMultipointCutoffLimit

/-! R404 actual (4) and (6) from the geometric pivotal growth bound
on the literal finite first-exit test. Derive the parameter window
bound from the varying near-critical family, and do not assume any
relocated or conditional microscopic probability estimates. -/

noncomputable section

open Set Relation Function MeasureTheory ProbabilityTheory Filter
open scoped ENNReal NNReal Classical ProbabilityTheory BigOperators Topology

namespace KiwiLean.R404.Triangular

open KiwiLean.R398.Arm

def CenteredArmPivotalGrowth {ι σ : Type*} {z : ι → PhysicalPlane} {o : ι} {lam : ℝ}
    (f : σ → NearCriticalMultipointPath z o lam) (b₀ K : ℝ) : Prop :=
  ∀ j b, 0 < b → b < 2*b₀ → ∀ᶠ R in atTop,
    letI : Fintype (euclideanRussoDisk (b * R)) := (finite_euclideanDisk (b * R + 1)).fintype
    ∀ q : Set.Icc (0 : ℝ) 1,
      (q : ℝ) ∈ Set.Ioo (min (critical : ℝ) ((f j).p R : ℝ)) (max (critical : ℝ) ((f j).p R : ℝ)) →
      (∑ i : euclideanRussoDisk (b * R), (colorsOnLaw (euclideanRussoDisk (b * R)) q).real
        (pivotal (euclideanRussoEvent (b * R)) i)) ≤ K * (b * R) ^ (3/4 - armExponent)

theorem NearCriticalMultipointPath.parameter_window_eventually {ι : Type*} {z : ι → PhysicalPlane}
    {o : ι} {lam : ℝ} (f : NearCriticalMultipointPath z o lam) :
    ∀ᶠ R in atTop, |(f.p R : ℝ)-(critical : ℝ)| ≤ (|lam|+1)*R^(-(3/4 : ℝ)) := by
  have ht := (Metric.tendsto_nhds.mp f.parameter_limit) 1 zero_lt_one
  filter_upwards [ht,f.parameter_eq,eventually_gt_atTop (0 : ℝ)] with R hDist hP hR
  have hLam : |f.parameter R| ≤ |lam|+1 := by
    have H := abs_add_le (f.parameter R-lam) lam
    rw [sub_add_cancel] at H
    rw [Real.dist_eq] at hDist
    linarith only [H,hDist]
  have hCrit : (critical : ℝ) = 1/2 := rfl
  rw [hP,hCrit,show 1/2 + f.parameter R * R^(-(3/4 : ℝ)) - 1/2 =
    f.parameter R*R^(-(3/4 : ℝ)) by ring,abs_mul,abs_of_nonneg (Real.rpow_nonneg hR.le _)]
  exact mul_le_mul_of_nonneg_right hLam (Real.rpow_nonneg hR.le _)

theorem centeredMicroscopicArmBound_of_pivotal {ι σ : Type*} {z : ι → PhysicalPlane} {o : ι} {lam : ℝ}
    {f : σ → NearCriticalMultipointPath z o lam} {b₀ c η K : ℝ}
    (disk : DiskPrefactor c η) (hη : 0 < η) (hK : 0 ≤ K) (growth : CenteredArmPivotalGrowth f b₀ K) :
    CenteredMicroscopicArmBound f b₀ c ((|lam|+1)*K+1) := by
  intro j b hb hb₀
  obtain ⟨C,_,hC⟩ := microscopicArm_from_pivotal_geometry disk hb hK (f j).p
    (f j).parameter_window_eventually (growth j b hb hb₀)
  have ht : Tendsto (fun R : ℝ => b*R) atTop atTop :=
    (tendsto_const_mul_atTop_of_pos hb).mpr tendsto_id
  have hDecay : Tendsto (fun R : ℝ => C*(b*R)^(-η)) atTop (𝓝 0) := by
    simpa only [mul_zero,Function.comp_apply] using ((tendsto_rpow_neg_atTop hη).comp ht).const_mul C
  have hε := Real.rpow_pos_of_pos hb (3/4 : ℝ)
  filter_upwards [hC,hDecay.eventually (eventually_lt_nhds hε)] with R hC hTiny
  have hTiny' : C*(b*R)^(-η) < b^(3/4 : ℝ) := hTiny
  linarith only [hC,hTiny']

theorem locatedMicroscopicArmBound_of_pivotal {ι σ : Type*} {z : ι → PhysicalPlane} {o : ι} {lam : ℝ}
    {f : σ → NearCriticalMultipointPath z o lam} {b₀ c η K : ℝ}
    (disk : DiskPrefactor c η) (hc : 0 < c) (hη : 0 < η) (hK : 0 ≤ K)
    (growth : CenteredArmPivotalGrowth f b₀ K) :
    LocatedMicroscopicArmBound f b₀ c ((4*((|lam|+1)*K+1)+c)/c) := by
  exact locatedMicroscopicArmBound_of_centered hc (by positivity)
    (centeredMicroscopicArmBound_of_pivotal disk hη hK growth)

/-- Actual equation (6), now with no separate microscopic probability
assumption: only the absolute critical prefactor and finite
pivotal-geometry growth are used on the microscopic side. -/
theorem nearCritical_multipoint_cutoff_eq6_of_pivotal {ι σ : Type*} [Fintype ι] [Nontrivial ι] [Nonempty σ]
    {z : ι → PhysicalPlane} {o : ι} {lam : ℝ} (f : σ → NearCriticalMultipointPath z o lam)
    {Kcut b₀ c η K : ℝ} {q Karm : ℝ≥0}
    (hb₀ : 0 < b₀) (hc : 0 < c) (hη : 0 < η) (hK₀ : 0 ≤ K)
    (hz0 : z o = 0) (hSep : Pairwise fun i j => 4*b₀ < dist (z i) (z j))
    (hFar : ∀ i, dist (z i) 0 + b₀ < Kcut)
    (hq : 0 < q) (hq₁ : q < 1) (hK : 1 ≤ Karm)
    (disk : DiskPrefactor c η) (growth : CenteredArmPivotalGrowth f b₀ K)
    (ordinary : MultipointOrdinaryInputs f b₀ q Karm)
    (macroLimits : MultipointMacroDiskLimits f Kcut) :
    ∃ L : ℝ, ∀ j, Tendsto (fun R : ℝ =>
      R^(armExponent * (Fintype.card ι : ℝ)) * (siteLaw ((f j).p R)).real
        (euclideanJointCutoff R Kcut ((f j).points R))) atTop (𝓝 L) :=
  nearCritical_multipoint_cutoff_eq6 f hb₀ hc (by positivity) hz0 hSep hFar hq hq₁ hK
    (locatedMicroscopicArmBound_of_pivotal disk hc hη hK₀ growth) ordinary macroLimits

#print axioms locatedMicroscopicArmBound_of_pivotal
#print axioms nearCritical_multipoint_cutoff_eq6_of_pivotal

end KiwiLean.R404.Triangular
