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
    (sharp : PowerOrder (fun R => Clock.weight (diskExit R)) c)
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

private theorem critical_shortcuts_of_six {ι σ : Type*} {z : ι → PhysicalPlane} {o : ι} {lam : ℝ}
    (f : σ → NearCriticalMultipointPath z o lam)
    {c q g η ε : ℝ} (strips : PublishedStrips ε q g η)
    (sharp : PowerOrder (fun R => Clock.weight (diskExit R)) c)
    (bound6 :
    ∃K≥1,∀Λ:ℝ,0≤Λ→∃d:ℝ,0<d ∧ d≤1 ∧ ∀ᶠ R:ℝ in atTop,∀p:Icc (0:ℝ) 1,
    |(p:ℝ)-(critical:ℝ)|≤Λ*R^(-(3/4:ℝ))→∀(z:Site)(s t:ℕ),0<s→s<t→(t:ℝ)≤d*R→
      (siteLaw p).real {w|AnnularShortcutSixArms w z s t}≤K*((s:ℝ)/t)^(33/16:ℝ)) :
    ∀ j, ∃ b W β : ℝ, 0 < b ∧ b ≤ 1 ∧ 0 ≤ W ∧ 0 < β ∧
      ShortcutUnitPublishedInputs (f j).p b W β := by
  obtain ⟨K,K1,six⟩ := bound6
  obtain ⟨d,dp,d1,est⟩ := six (|lam|+1) (by positivity)
  have bound : MultipointShortcutSixPower f := by
    apply MultipointShortcutSixPower.of_local_window
    intro j
    refine ⟨d,K,1/16,dp,d1,zero_le_one.trans K1,by norm_num,?_⟩
    rw [show (2:ℝ)+1/16=33/16 by norm_num]
    filter_upwards [est,bounded_parameter (f j)] with R H near
    exact H ((f j).p R) near
  exact bound.shortcutUnitOrdinary (fun j => strips_block strips (by positivity) sharp
    (bounded_parameter (f j)))

theorem critical_shortcuts_from_prices {ι σ : Type*} {z : ι → PhysicalPlane} {o : ι} {lam : ℝ}
    (f : σ → NearCriticalMultipointPath z o lam)
    {c q g η ε a A : ℝ} (strips : PublishedStrips ε q g η)
    (sharp : PowerOrder (fun R => Clock.weight (diskExit R)) c)
    (prices : CriticalPrices) (ap : 0 < a)
    (one : ∀ᶠ u : ℝ in atTop, a ≤ u^armExponent * diskProb u ∧ u^armExponent * diskProb u ≤ A) :
    ∀ j, ∃ b W β : ℝ, 0 < b ∧ b ≤ 1 ∧ 0 ≤ W ∧ 0 < β ∧
      ShortcutUnitPublishedInputs (f j).p b W β := by
  obtain ⟨M,H,env⟩ := Pivotal.critical_envelope_from_two_sided_order ap one
  obtain ⟨b,K,bp,K1,control⟩ := full_phase_window_from_prices prices env
  exact critical_shortcuts_of_six f strips sharp ⟨K,K1,six_power_at_all_biases bp K1 control⟩

theorem critical_shortcuts {ι σ : Type*} {z : ι → PhysicalPlane} {o : ι} {lam : ℝ}
    (f : σ → NearCriticalMultipointPath z o lam)
    {c q g η ε a A : ℝ} (strips : PublishedStrips ε q g η)
    (sharp : PowerOrder (fun R => Clock.weight (diskExit R)) c)
    (paper : CriticalPaperLimits centerDisk) (ap : 0 < a)
    (one : ∀ᶠ u : ℝ in atTop, a ≤ u^armExponent * diskProb u ∧ u^armExponent * diskProb u ≤ A) :
    ∀ j, ∃ b W β : ℝ, 0 < b ∧ b ≤ 1 ∧ 0 ≤ W ∧ 0 < β ∧
      ShortcutUnitPublishedInputs (f j).p b W β := by
  exact critical_shortcuts_of_six f strips sharp (true_two_sided_six_from_critical_papers paper ap one)

#print axioms critical_shortcuts_from_prices
#print axioms critical_shortcuts
end KiwiLean.R404.Triangular.OrdinaryArms
