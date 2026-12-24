import KiwiLean.R404.Dec23TwoSignArmPhases
import KiwiLean.R404.Dec23AllBiasesFromCriticalPapers
import KiwiLean.R404.TriangularShortcutAnnularTests
/-! Unordered four-open / two-closed arms in literal annular boxes for both
signs and an arbitrary compact physical parameter budget. No assumed
nearcritical arm stability: the six-arm saving has explicit exponent 1/16. -/
noncomputable section
namespace KiwiLean.R404.Triangular.ArmMenger
open Set Filter MeasureTheory Real Pivotal PhysicalArm KiwiLean.R398.Arm
open scoped ENNReal Classical Topology

theorem physical_six_is_shell {w:Config}{z:Site}{s t:ℕ}(sp:0<s):
    AnnularShortcutSixArms w z s t ↔ shellArms 4 w z s t:=by
  have E:{v:Site|s≤latticeDist z v}=(boxAround z (s-1))ᶜ:=by
    ext v
    change s≤latticeDist z v ↔ ¬latticeDist z v≤s-1
    omega
  unfold AnnularShortcutSixArms shellArms
  rw [E]
  rfl

theorem six_power_at_all_biases {b K:ℝ}(bp:0<b)(_K1:1≤K)
    (control:∀Q:ShellQuery,∀p:Icc (0:ℝ) 1,|(p:ℝ)-(critical:ℝ)| *Q.scale≤b→(siteLaw p).real Q.event≤K*anchorWeight Q):
    ∀Λ:ℝ,0≤Λ→∃ d:ℝ,0<d ∧ d≤1 ∧ ∀ᶠ R:ℝ in atTop,
    ∀p:Icc (0:ℝ) 1,|(p:ℝ)-(critical:ℝ)|≤Λ*R^(-(3/4:ℝ))→∀(z:Site)(s t:ℕ),0<s→s<t→(t:ℝ)≤d*R→
      (siteLaw p).real {w|AnnularShortcutSixArms w z s t}≤K*((s:ℝ)/t)^(33/16:ℝ):=by
  intro Λ Λ0
  obtain ⟨d,dp,d1,small⟩:=finite_radius_budget (C:=1) zero_le_one Λ0 (b₀:=1) zero_lt_one bp
  have pay:Λ*d^(3/4:ℝ)≤b:=by simpa only [mul_one] using small
  refine ⟨d,dp,d1,?_⟩
  filter_upwards [eventually_gt_atTop (0:ℝ)] with R Rp
  intro p dose z s t sp st fit
  let Q:ShellQuery:=⟨z,4,s,t,Or.inr rfl,sp,st.le⟩
  have close:|(p:ℝ)-(critical:ℝ)| *Q.scale≤b:=by
    calc _≤(Λ*R^(-(3/4:ℝ)))*(d*R)^(3/4:ℝ):=mul_le_mul dose (Real.rpow_le_rpow (Nat.cast_nonneg _) fit (by norm_num)) (Real.rpow_nonneg (Nat.cast_nonneg _) _) (by positivity)
         _=Λ*d^(3/4:ℝ):=by rw [Real.mul_rpow dp.le Rp.le,Real.rpow_neg Rp.le];field_simp [(Real.rpow_pos_of_pos Rp (3/4:ℝ)).ne']
         _≤_:=pay
  have eq:{w|AnnularShortcutSixArms w z s t}=Q.event:=by ext w;exact physical_six_is_shell sp
  rw [eq]
  simpa only [Q,anchorWeight,phaseExponent,show ¬(4:ℕ)=2 by decide,ite_false] using control Q p close

theorem true_two_sided_six_from_critical_papers {a A:ℝ} (paper:CriticalPaperLimits centerDisk) (ap:0<a)
    (one:∀ᶠ u:ℝ in atTop,a≤u^armExponent*diskProb u ∧ u^armExponent*diskProb u≤A):
    ∃K≥1,∀Λ:ℝ,0≤Λ→∃d:ℝ,0<d ∧ d≤1 ∧ ∀ᶠ R:ℝ in atTop,∀p:Icc (0:ℝ) 1,
    |(p:ℝ)-(critical:ℝ)|≤Λ*R^(-(3/4:ℝ))→∀(z:Site)(s t:ℕ),0<s→s<t→(t:ℝ)≤d*R→
      (siteLaw p).real {w|AnnularShortcutSixArms w z s t}≤K*((s:ℝ)/t)^(33/16:ℝ):=by
  obtain ⟨M,H,env⟩:=critical_envelope_from_two_sided_order ap one
  obtain ⟨b,K,bp,K1,control⟩:=full_phase_window_from_critical_orders centerDisk_masks (critical_orders_from_literature paper) env
  exact ⟨K,K1,six_power_at_all_biases bp K1 control⟩

#print axioms true_two_sided_six_from_critical_papers
end KiwiLean.R404.Triangular.ArmMenger
