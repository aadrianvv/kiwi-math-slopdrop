import KiwiLean.R404.CriticalDiskPurity
import KiwiLean.R404.TriangularMultipointPivotalLimit

/-!
# Critical marked sources and the near-critical Russo transfer

At criticality a rescaled source may converge with any vanishing
position error. The limiting mass is the unconditioned R398 constant
times the inverse 5/48-power of the physical radius. For varying site
parameters, only the explicitly stated pivotal and macroscopic inputs
of the R404 reduction remain.
-/

namespace KiwiLean.R404.Triangular

open KiwiLean.R398.Arm Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal ProbabilityTheory Topology
noncomputable section

private theorem varyingRadius {c η b : ℝ} (disk : DiskPrefactor c η)
    (hη : 0 < η) (hb : 0 < b) {w : ℝ → ℝ} (hw : Tendsto w atTop (𝓝 b)) :
    Tendsto (fun R : ℝ => R^armExponent * euclideanArmProb critical (w R * R))
      atTop (𝓝 (c*b^(-armExponent))) := by
  have large : Tendsto (fun R => w R * R) atTop atTop := by
    refine tendsto_atTop_mono' _ ?_
      ((tendsto_const_mul_atTop_of_pos (half_pos hb)).mpr tendsto_id)
    filter_upwards [hw.eventually (eventually_gt_nhds (half_lt_self hb)),
      eventually_gt_atTop (0 : ℝ)] with R h hR
    exact mul_le_mul_of_nonneg_right h.le hR.le
  have lim := ((disk.limit hη).comp large).mul
    (hw.rpow_const (p := -armExponent) (Or.inl hb.ne'))
  refine lim.congr' ?_
  filter_upwards [hw.eventually (eventually_gt_nhds hb),
    eventually_gt_atTop (0 : ℝ)] with R h hR
  change (w R*R)^armExponent * diskProb (w R*R) * (w R)^(-armExponent) = _
  rw [criticalArmProb_eq,Real.mul_rpow h.le hR.le,Real.rpow_neg h.le]
  have hw' : 0 < (w R)^armExponent := Real.rpow_pos_of_pos h _
  field_simp

/-- Literal critical version of (4), allowing any o(R)
displacement in lattice units, not just bounded rounding error. -/
theorem criticalLocatedArm :
    ∃ c η : ℝ, 0 < c ∧ 0 < η ∧ DiskPrefactor c η ∧
      ∀ {b : ℝ}, 0 < b → ∀ {x : ℝ → Site} {z : PhysicalPlane},
        Tendsto (fun R => scaledEquilateral R (x R)) atTop (𝓝 z) →
        Tendsto (fun R : ℝ => R^armExponent *
          (siteLaw critical).real (locatedPointArm R (x R) z b))
          atTop (𝓝 (c*b^(-armExponent))) := by
  obtain ⟨c,η,hc,hη,_,disk⟩ := criticalDiskPurity
  refine ⟨c,η,hc,hη,disk,?_⟩
  intro b hb x z hx
  let e (R : ℝ) := dist (scaledEquilateral R (x R)) z
  have he : Tendsto e atTop (𝓝 0) := by
    simpa [e] using hx.dist (tendsto_const_nhds (x := z))
  have low : Tendsto (fun R => b + e R) atTop (𝓝 b) := by
    simpa only [add_zero] using he.const_add b
  have up : Tendsto (fun R => b - e R) atTop (𝓝 b) := by
    simpa only [sub_zero] using he.const_sub b
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (varyingRadius disk hη hb low) (varyingRadius disk hη hb up)
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with R hR
    exact mul_le_mul_of_nonneg_left
      (locatedPointArm_prob_sandwich (b := b) hR critical (x R) z le_rfl).1
      (Real.rpow_nonneg hR.le _)
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with R hR
  exact mul_le_mul_of_nonneg_left
    (locatedPointArm_prob_sandwich (b := b) hR critical (x R) z le_rfl).2
    (Real.rpow_nonneg hR.le _)

/-- The near-critical microscopic estimate with no critical scaling
hypothesis. The finite first-exit pivotal sum is still an input. -/
theorem microscopicArm_from_pivotal {ι σ : Type*} {z : ι → PhysicalPlane}
    {o : ι} {lam : ℝ} {f : σ → NearCriticalMultipointPath z o lam} {b₀ K : ℝ}
    (hK : 0 ≤ K) (growth : CenteredArmPivotalGrowth f b₀ K) :
    ∃ c η : ℝ, 0 < c ∧ 0 < η ∧ DiskPrefactor c η ∧
      CenteredMicroscopicArmBound f b₀ c ((|lam|+1)*K+1) ∧
      LocatedMicroscopicArmBound f b₀ c ((4*((|lam|+1)*K+1)+c)/c) := by
  obtain ⟨c,η,hc,hη,_,disk⟩ := criticalDiskPurity
  exact ⟨c,η,hc,hη,disk,centeredMicroscopicArmBound_of_pivotal disk hη hK growth,
    locatedMicroscopicArmBound_of_pivotal disk hc hη hK growth⟩

/-- Equation (6) from the geometric bounds and the macroscopic
joint-test limit. No normalization or microscopic input is assumed. -/
theorem multipoint_eq6_of_pivotal {ι σ : Type*} [Fintype ι] [Nontrivial ι] [Nonempty σ]
    {z : ι → PhysicalPlane} {o : ι} {lam : ℝ} (f : σ → NearCriticalMultipointPath z o lam)
    {Kcut b₀ K : ℝ} {q Karm : ℝ≥0}
    (hb₀ : 0 < b₀) (hK₀ : 0 ≤ K)
    (hz0 : z o = 0) (hSep : Pairwise fun i j => 4*b₀ < dist (z i) (z j))
    (hFar : ∀ i, dist (z i) 0 + b₀ < Kcut)
    (hq : 0 < q) (hq₁ : q < 1) (hK : 1 ≤ Karm)
    (growth : CenteredArmPivotalGrowth f b₀ K)
    (ordinary : MultipointOrdinaryInputs f b₀ q Karm)
    (macroLimits : MultipointMacroDiskLimits f Kcut) :
    ∃ L : ℝ, ∀ j, Tendsto (fun R : ℝ =>
      R^(armExponent * (Fintype.card ι : ℝ)) * (siteLaw ((f j).p R)).real
        (euclideanJointCutoff R Kcut ((f j).points R))) atTop (𝓝 L) := by
  obtain ⟨c,η,hc,hη,_,disk⟩ := criticalDiskPurity
  exact nearCritical_multipoint_cutoff_eq6_of_pivotal f hb₀ hc hη hK₀ hz0 hSep hFar
    hq hq₁ hK disk growth ordinary macroLimits

end
end KiwiLean.R404.Triangular
