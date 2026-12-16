import KiwiLean.R404.CriticalMicroscopicArm
import KiwiLean.R404.TriangularMultiToGrowth

/-!
# Microscopic normalization with only three- and four-arm inputs

Absolute critical normalization comes from sharpOneArm. Ordinary
coupling and macro tests are needed below only for equation (6).
-/

namespace KiwiLean.R404.Triangular

open KiwiLean.R398.Arm Filter MeasureTheory Set
open scoped ENNReal NNReal Topology
noncomputable section

/-- Uniform microscopic radius and positive constants in (4),
with the same critical constant for all the rounded marks. -/
theorem microscopicArm_from_multi {ι σ : Type*} {z : ι → PhysicalPlane}
    {o : ι} {lam : ℝ} {f : σ → NearCriticalMultipointPath z o lam} {b₀ K : ℝ}
    (hb₀ : 0 < b₀) (hK : 1 ≤ K) (multi : MultipointMultiPower f b₀ K) :
    ∃ d ∈ Ioc (0:ℝ) b₀, ∃ c η A C : ℝ, 0 < c ∧ 0 < η ∧ 0 < A ∧ 0 < C ∧
      DiskPrefactor c η ∧ CenteredMicroscopicArmBound f d c A ∧
      LocatedMicroscopicArmBound f d c C := by
  obtain ⟨c,η,hc,hη,_,disk⟩ := criticalDiskPurity
  obtain ⟨M,D,env⟩ := Pivotal.criticalEnvelope_of_disk hc hη disk
  obtain ⟨d,hd,ready⟩ := multi.ready hb₀ hK M D
  have arm := ready.armPower env hK
  have grow := centeredArmPivotalGrowth_of_armPower arm
  have nn := Pivotal.pivotalSumConstant_nonneg
    ((zero_le_one.trans hK).trans (Pivotal.completeCoeff_ge M D K))
  have cen := centeredMicroscopicArmBound_of_pivotal disk hη nn grow
  have loc := locatedMicroscopicArmBound_of_pivotal disk hc hη nn grow
  exact ⟨d,hd,c,η,_,_,hc,hη,by positivity,by positivity,disk,cen,loc⟩

/-- Equation (6). The multi-arm tests replace all the pivotal and
critical normalization assumptions; ordinary and macro inputs remain. -/
theorem multipoint_eq6_of_multi {ι σ : Type*} [Fintype ι] [Nontrivial ι] [Nonempty σ]
    {z : ι → PhysicalPlane} {o : ι} {lam : ℝ} (f : σ → NearCriticalMultipointPath z o lam)
    {Kcut b₀ K : ℝ} {q Karm : ℝ≥0}
    (hb₀ : 0 < b₀) (hK₀ : 1 ≤ K)
    (hz0 : z o = 0) (hSep : Pairwise fun i j => 4*b₀ < dist (z i) (z j))
    (hFar : ∀ i, dist (z i) 0 + b₀ < Kcut)
    (hq : 0 < q) (hq₁ : q < 1) (hK : 1 ≤ Karm)
    (multi : MultipointMultiPower f b₀ K)
    (ordinary : MultipointOrdinaryInputs f b₀ q Karm)
    (macroLimits : MultipointMacroDiskLimits f Kcut) :
    ∃ L : ℝ, ∀ j, Tendsto (fun R : ℝ =>
      R^(armExponent * (Fintype.card ι : ℝ)) * (siteLaw ((f j).p R)).real
        (euclideanJointCutoff R Kcut ((f j).points R))) atTop (𝓝 L) := by
  obtain ⟨d,hd,c,η,A,C,hc,_,_,hC,_,_,loc⟩ := microscopicArm_from_multi hb₀ hK₀ multi
  exact nearCritical_multipoint_cutoff_eq6 f hd.1 hc hC.le hz0
    (fun i j ne => lt_of_le_of_lt (by linarith only [hd.2]) (hSep ne))
    (fun i => lt_of_le_of_lt (by linarith only [hd.2]) (hFar i)) hq hq₁ hK loc
    (ordinary.restrict hd.2) macroLimits

end
end KiwiLean.R404.Triangular
