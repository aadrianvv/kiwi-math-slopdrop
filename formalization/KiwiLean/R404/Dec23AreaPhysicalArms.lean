import KiwiLean.R404.Dec23LeadingBandSqueeze
import KiwiLean.R404.Dec23VolumeRadius
import KiwiLean.R404.Dec23MeasuredReferenceUnits
import KiwiLean.R404.Dec23FiniteRadiusPowerCore
import KiwiLean.R404.Dec23CriticalMaxArm

/-! The two distinct physical estimates used in cutting away invisible
clusters: ordinary (possibly infinite) arms only up to the compact reference
scale, and *finite* escape out to every radius, uniformly over all p.
This distinction is essential on the supercritical side. -/
noncomputable section
namespace KiwiLean.R404.Triangular.RecordCross
open Set Filter Real MeasureTheory KiwiLean.R398.Arm
open scoped ENNReal Topology

def UniformCardinalityArms (Λ:ℝ):Prop :=
  ∃K:ℝ,0<K ∧ ∀ᶠ n:ℕ in atTop,∀p:Icc (0:ℝ) 1, |leadingArgument n p|≤Λ → ∀x:Site,∀L:ℕ,
    0<L→(L:ℝ)≤volumeRadius n→(siteLaw p).real (fullPlaneArm x L)≤K*(L:ℝ)^(-armExponent)

def UniformFiniteEscape :Prop :=
  ∃C:ℝ,0≤C ∧ ∀p:Icc (0:ℝ) 1,∀s:ℕ,0<s→(siteLaw p).real (terminalShell clusterRadius (s:ℝ))≤C*(s:ℝ)^(-armExponent)

theorem compact_arm_of_joint {Λ a q b K:ℝ} (G:JointFisherGeometry Λ 1 a q b K):UniformCardinalityArms Λ:=by
  refine ⟨K,G.upper_pos,?_⟩
  filter_upwards [volumeRadius_tendsto.eventually G.laws,eventually_gt_atTop (0:ℕ)] with n raw np p budget x L lp size
  have nn:0<(n:ℝ):=by exact_mod_cast np
  have near:|(p:ℝ)-(critical:ℝ)|≤Λ*(volumeRadius n)^(-(3/4:ℝ)):=by
    rw [leadingArgument,abs_mul,abs_of_nonneg (Real.rpow_nonneg nn.le _)] at budget
    dsimp only [volumeRadius]
    rw [←Real.rpow_mul nn.le,show (1/volumeExponent)*(-(3/4:ℝ))= -(36/91:ℝ) by norm_num [volumeExponent],
      Real.rpow_neg nn.le,←div_eq_mul_inv,le_div_iff₀ (Real.rpow_pos_of_pos nn _)]
    exact budget
  exact ((raw p near).2.2 x L lp (by simpa only [one_mul] using size)).2

theorem finite_escape_of_reference_rectangles {carm:ℝ} (hc:0<carm)
    (disk:Tendsto (fun r:ℝ=>r^armExponent*diskProb r) atTop (𝓝 carm)) (rect:ReferenceRectangleInputs):UniformFiniteEscape:=by
  obtain ⟨A,B,c,A0,B0,cp,raw⟩:=rect
  obtain ⟨K,k,Kp,_kp,arm⟩:=critical_box_arms_from_disk_limit hc disk
  let E:=finiteRadiusPowerConstant A B c
  refine ⟨max K E,Kp.le.trans (le_max_left _ _),?_⟩
  intro p s sp
  by_cases pc:(p:ℝ)=1/2
  · have eq:p=critical:=Subtype.ext pc
    subst p
    have sub:terminalShell clusterRadius (s:ℝ) ⊆ {ω|(s:ℝ≥0∞)≤clusterRadius ω}:=by
      intro ω h;change (s:ℝ≥0∞)≤clusterRadius ω;simpa only [ENNReal.ofReal_natCast] using h.1
    exact ((measureReal_mono sub (measure_ne_top _ _)).trans (arm s sp).2).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg (Nat.cast_nonneg _) _))
  · have laws:FiniteRadiusPowerInputs p A B c:=Or.inr ⟨referenceRadius p,referenceRadius_ge_one p pc,raw p pc⟩
    exact (finiteRadius_le_power_of_ordinary_inputs p (by exact_mod_cast sp) A0 B0 cp laws).trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg (Nat.cast_nonneg _) _))

#print axioms compact_arm_of_joint
#print axioms finite_escape_of_reference_rectangles
end KiwiLean.R404.Triangular.RecordCross
end
