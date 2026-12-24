import KiwiLean.R404.Dec23TwoSignSixWindow
/-! Genuine physical four- and six-arm suppliers for both signs under
critical arm powers only. The literal second field is definitionally
the six-arm input LocalSixArmWindow of the GPS cutoff reduction. -/
noncomputable section
namespace KiwiLean.R404.Triangular.ArmMenger
open Set Filter MeasureTheory Real Pivotal PhysicalArm KiwiLean.R398.Arm
open scoped ENNReal Classical Topology

theorem physical_four_six_together {a A:ℝ} (paper:CriticalPaperLimits centerDisk) (ap:0<a)
    (one:∀ᶠ u:ℝ in atTop,a≤u^armExponent*diskProb u ∧ u^armExponent*diskProb u≤A):
    (∀Λ:ℝ,0≤Λ→∃K≥1,UniformFourBoxWindow Λ K) ∧
    ∀Λ:ℝ,0≤Λ→∃ d C β:ℝ,0<d ∧ d≤1 ∧ 0≤C ∧ 0<β ∧ ∀ᶠ R:ℝ in atTop,
    ∀p:Icc (0:ℝ) 1, |(p:ℝ)-(critical:ℝ)|≤Λ*R^(-(3/4:ℝ)) →
    ∀(z:Site)(s t:ℕ),0<s→s<t→(t:ℝ)≤d*R→
      (siteLaw p).real {w|AnnularShortcutSixArms w z s t}≤C*((s:ℝ)/(t:ℝ))^(2+β):=by
  refine ⟨actual_center_disk_four_window paper ap one,?_⟩
  obtain ⟨K,K1,est⟩:=true_two_sided_six_from_critical_papers paper ap one
  intro Λ Λ0
  obtain ⟨d,dp,d1,tests⟩:=est Λ Λ0
  refine ⟨d,K,1/16,dp,d1,zero_le_one.trans K1,by norm_num,?_⟩
  simpa only [show (2:ℝ)+1/16=33/16 by norm_num] using tests

#print axioms physical_four_six_together
end KiwiLean.R404.Triangular.ArmMenger
