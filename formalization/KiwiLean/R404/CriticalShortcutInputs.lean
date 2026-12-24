import KiwiLean.R404.Dec23TwoSignSixWindow
import KiwiLean.R404.TriangularShortcutSixLocalExt
import KiwiLean.R404.Dec24MultipointNormalizedBias
import KiwiLean.R404.Dec24NolinStripSource
import KiwiLean.R404.Dec24OrdinaryRectBlocking

/-! # Shortcut bounds from the critical four- and six-arm estimates

The six-arm event here has four open and two closed witnesses. The
two-sided estimate for that precise event avoids a separate comparison
for every cyclic word at near-critical parameters. -/

namespace KiwiLean.R404.Triangular.OrdinaryArms
open Set Filter MeasureTheory Clock ArmMenger KiwiLean.R398.Arm
open scoped Topology

private theorem strips_block {p : ℝ → Bias} {c q g η ε Λ : ℝ}
    (prior : PublishedStrips ε q g η) (lp : 0 < Λ)
    (sharp : Sharp (fun R => Clock.weight (diskExit R)) c)
    (scale : ∀ᶠ R : ℝ in atTop, |(p R:ℝ)-1/2| ≤ Λ*R^(-(3/4:ℝ))) :
    ∃ b : ℝ, 0 < b ∧ b ≤ 1 ∧ ∀ a ∈ Ioc (0:ℝ) 1, ∀ᶠ R : ℝ in atTop, ∀ z : Site,
      b ≤ (siteLaw (p R)).real (closedShortcutCircuit z (4*wideIntervalStep R a)) := by
  have limit : Tendsto (fun R : ℝ => Λ*R^(-(3/4:ℝ))) atTop (𝓝 0) := by
    simpa only [mul_zero] using (tendsto_rpow_neg_atTop (by norm_num : (0:ℝ)<3/4)).const_mul Λ
  have prod : ∀ᶠ R : ℝ in atTop, (p R:ℝ) ≠ 1/2 →
      g ≤ |(p R:ℝ)-1/2| * (nolinLength ε (p R):ℝ)^2*axialFour (nolinLength ε (p R)) := by
    filter_upwards [scale,limit.eventually_lt_const prior.near] with R bd small diff
    exact prior.product _ diff (bd.trans_lt small)
  obtain ⟨d,dp,len⟩ := characteristic_window sharp lp prior.positive_g scale prod
  apply blocking_from_strips p (half_pos dp) prior.positive_q
  apply strips_from_relaxed dp
  filter_upwards [len] with R length n nn nh
  exact prior.rsw _ false _ nn (length.imp id (fun h => nh.trans h))

theorem critical_shortcuts {ι σ : Type*} {z : ι → PhysicalPlane} {o : ι} {lam : ℝ}
    (f : σ → NearCriticalMultipointPath z o lam)
    {c q g η ε a A : ℝ} (strips : PublishedStrips ε q g η)
    (sharp : Sharp (fun R => Clock.weight (diskExit R)) c)
    (paper : CriticalPaperLimits centerDisk) (ap : 0 < a)
    (one : ∀ᶠ u : ℝ in atTop, a ≤ u^armExponent * diskProb u ∧ u^armExponent * diskProb u ≤ A) :
    ∀ j, ∃ b W β : ℝ, 0 < b ∧ b ≤ 1 ∧ 0 ≤ W ∧ 0 < β ∧
      ShortcutUnitPublishedInputs (f j).p b W β := by
  obtain ⟨K,K1,six⟩ := true_two_sided_six_from_critical_papers paper ap one
  obtain ⟨d,dp,d1,est⟩ := six (|lam|+1) (by positivity)
  have bound : MultipointShortcutSixPower f := by
    apply MultipointShortcutSixPower.of_local_window
    intro j
    refine ⟨d,K,1/2,dp,d1,zero_le_one.trans K1,by norm_num,?_⟩
    rw [show (2:ℝ)+1/2=5/2 by norm_num]
    filter_upwards [est,bounded_parameter (f j)] with R H near
    exact H ((f j).p R) near
  exact bound.shortcutUnitOrdinary (fun j => strips_block strips (by positivity) sharp
    (bounded_parameter (f j)))

#print axioms critical_shortcuts
end KiwiLean.R404.Triangular.OrdinaryArms
