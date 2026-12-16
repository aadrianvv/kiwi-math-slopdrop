import KiwiLean.R400.FixedCountAttainment
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Topology.Order.Compact
import Mathlib.Tactic.FieldSimp

/-!
# Exact pseudohyperbolic disk motion and existence of a minimizing center

The disk automorphism is the actual (z−c)/(1−conj(c)z).
For finitely many marked points the center need not be assumed to
attain the infimum: using the first marked point traps every center
as good as the origin in one compact inverse image of a smaller
closed disk. This applies unchanged when two marks coincide.
-/

namespace KiwiLean.R400.FixedPseudohyperbolicCenter

open Complex Set Metric Filter
open scoped Topology ComplexConjugate
open FixedCountAttainment

noncomputable section

def diskMove (c z : ℂ) : ℂ := (z-c)/(1-conj c*z)

theorem diskMove_denom {c z : ℂ} (hc : ‖c‖<1) (hz : ‖z‖<1) :
    1-conj c*z≠0 := by
  intro e
  have n := congrArg norm (sub_eq_zero.mp e)
  rw [norm_one,norm_mul,norm_conj] at n
  have s : ‖c‖*‖z‖<1 := by
    calc
      _ ≤ 1*‖z‖ := mul_le_mul_of_nonneg_right hc.le (norm_nonneg _)
      _ < 1 := by simpa only [one_mul] using hz
  exact s.ne' n

theorem diskMove_norm_lt {c z : ℂ} (hc : ‖c‖<1) (hz : ‖z‖<1) : ‖diskMove c z‖<1 := by
  have shape : ‖1-conj c*z‖^2-‖z-c‖^2=(1-‖c‖^2)*(1-‖z‖^2) := by
    simp only [Complex.sq_norm,normSq_apply,sub_re,sub_im,mul_re,mul_im,conj_re,conj_im,one_re,one_im]
    ring
  have nc : 0<1-‖c‖^2 := by nlinarith [norm_nonneg c,mul_pos (sub_pos.mpr hc) (show 0<1+‖c‖ by positivity)]
  have nz : 0<1-‖z‖^2 := by nlinarith [norm_nonneg z,mul_pos (sub_pos.mpr hz) (show 0<1+‖z‖ by positivity)]
  rw [diskMove,norm_div]
  apply (div_lt_one (norm_pos_iff.mpr (diskMove_denom hc hz))).2
  apply (sq_lt_sq₀ (norm_nonneg _) (norm_nonneg _)).1
  linarith [mul_pos nc nz]

theorem diskMove_analyticAt {c z : ℂ} (hc : ‖c‖<1) (hz : ‖z‖<1) :
    AnalyticAt ℂ (diskMove c) z :=
  (analyticAt_id.sub analyticAt_const).div
    (analyticAt_const.sub (analyticAt_const.mul analyticAt_id)) (diskMove_denom hc hz)

theorem diskMove_center (c : ℂ) : diskMove c c=0 := by simp [diskMove]

theorem diskMove_zero_center (z : ℂ) : diskMove 0 z=z := by simp [diskMove]

theorem diskMove_inverse {c z : ℂ} (hc : ‖c‖<1) (hz : ‖z‖<1) :
    diskMove (-c) (diskMove c z)=z := by
  have dn := diskMove_denom hc hz
  have dm := diskMove_norm_lt hc hz
  have dn' := diskMove_denom (c:=-c) (by simpa only [norm_neg] using hc) dm
  unfold diskMove at dn' ⊢
  apply (div_eq_iff dn').2
  simp only [map_neg,neg_mul,sub_neg_eq_add]
  apply mul_right_cancel₀ dn
  rw [add_mul,div_mul_cancel₀ _ dn,mul_assoc z,add_mul,one_mul,
    mul_assoc (conj c),div_mul_cancel₀ _ dn]
  ring

theorem diskMove_deriv_ne_zero {c z : ℂ} (hc : ‖c‖<1) (hz : ‖z‖<1) :
    deriv (diskMove c) z≠0 := by
  have hr := diskMove_norm_lt hc hz
  have hc' : ‖-c‖<1 := by simpa only [norm_neg] using hc
  have d₁ := (diskMove_analyticAt hc hz).differentiableAt.hasDerivAt
  have d₂ := (diskMove_analyticAt hc' hr).differentiableAt.hasDerivAt
  have pair := d₂.comp z d₁
  have near : (fun w => diskMove (-c) (diskMove c w)) =ᶠ[nhds z] id := by
    have zBall : z∈ball (0:ℂ) 1 := mem_ball.mpr (by rw [dist_zero_right]; exact hz)
    filter_upwards [isOpen_ball.mem_nhds zBall] with w hw
    exact diskMove_inverse hc (by simpa only [mem_ball,dist_zero_right] using hw)
  have val := pair.deriv
  change deriv (fun w => diskMove (-c) (diskMove c w)) z=_ at val
  rw [near.deriv_eq,deriv_id] at val
  intro e
  rw [e,mul_zero] at val
  exact one_ne_zero val

theorem diskMove_norm_comm {c z : ℂ} : ‖diskMove c z‖=‖diskMove z c‖ := by
  rw [diskMove,diskMove,norm_div,norm_div,norm_sub_rev]
  have eq : conj (1-conj c*z)=1-conj z*c := by simp [mul_comm]
  rw [← eq,norm_conj]

def centeredMarkMax (a b c k : ℂ) : ℝ :=
  markMax (diskMove k a) (diskMove k b) (diskMove k c)

def pseudoMarkRadius (a b c : ℂ) : ℝ :=
  sInf (centeredMarkMax a b c '' ball (0:ℂ) 1)

theorem centeredMarkMax_continuousOn {a b c : ℂ} (ha : ‖a‖<1) (hb : ‖b‖<1) (hc : ‖c‖<1) :
    ContinuousOn (centeredMarkMax a b c) (ball (0:ℂ) 1) := by
  have C (z : ℂ) (hz : ‖z‖<1) : ContinuousOn (fun k => ‖diskMove k z‖) (ball (0:ℂ) 1) := by
    intro k hk
    have hk' : ‖k‖<1 := by simpa only [mem_ball,dist_zero_right] using hk
    have h : ContinuousAt (diskMove z) k := (diskMove_analyticAt hz hk').continuousAt
    have eq : (fun k => ‖diskMove k z‖)=(fun k => ‖diskMove z k‖) :=
      funext (fun _ => diskMove_norm_comm)
    rw [eq]
    exact h.norm.continuousWithinAt
  exact (C a ha).sup' ((C b hb).sup' (C c hc))

theorem exists_center_attaining_pseudoMarkRadius {a b c : ℂ}
    (ha : ‖a‖<1) (hb : ‖b‖<1) (hc : ‖c‖<1) :
    ∃ k∈ball (0:ℂ) 1, centeredMarkMax a b c k=pseudoMarkRadius a b c ∧
      ∀ w∈ball (0:ℂ) 1, centeredMarkMax a b c k≤centeredMarkMax a b c w := by
  let r := markMax a b c
  have r1 : r<1 := max_lt ha (max_lt hb hc)
  let K := diskMove (-a) '' closedBall (0:ℂ) r
  have sub : K ⊆ ball (0:ℂ) 1 := by
    rintro _ ⟨w,hw,rfl⟩
    have w1 : ‖w‖<1 := ((by simpa only [mem_closedBall,dist_zero_right] using hw : ‖w‖≤r)).trans_lt r1
    exact mem_ball.mpr (by rw [dist_zero_right]; exact diskMove_norm_lt (by simpa only [norm_neg]) w1)
  have moveContinuous : ContinuousOn (diskMove (-a)) (closedBall (0:ℂ) r) := by
    intro w hw
    have w1 : ‖w‖<1 := ((by simpa only [mem_closedBall,dist_zero_right] using hw : ‖w‖≤r)).trans_lt r1
    exact (diskMove_analyticAt (by simpa only [norm_neg]) w1).continuousAt.continuousWithinAt
  have compactK : IsCompact K := (isCompact_closedBall (0:ℂ) r).image_of_continuousOn moveContinuous
  have zeroK : (0:ℂ)∈K := by
    refine ⟨diskMove a 0,mem_closedBall.mpr ?_,diskMove_inverse ha (by simp)⟩
    rw [dist_zero_right,diskMove_norm_comm,diskMove_zero_center]
    exact le_max_left _ _
  obtain ⟨k,kK,minK⟩ := compactK.exists_isMinOn ⟨0,zeroK⟩
    ((centeredMarkMax_continuousOn ha hb hc).mono sub)
  have kSmall : centeredMarkMax a b c k≤r := by
    have bound := minK zeroK
    change centeredMarkMax a b c k≤centeredMarkMax a b c 0 at bound
    simpa only [centeredMarkMax,diskMove_zero_center] using bound
  have minAll (w : ℂ) (hw : w∈ball (0:ℂ) 1) :
      centeredMarkMax a b c k≤centeredMarkMax a b c w := by
    by_cases close : ‖diskMove a w‖≤r
    · have w1 : ‖w‖<1 := by simpa only [mem_ball,dist_zero_right] using hw
      have wK : w∈K := ⟨diskMove a w,mem_closedBall.mpr (by rwa [dist_zero_right]),diskMove_inverse ha w1⟩
      exact minK wK
    · exact kSmall.trans (((lt_of_not_ge close).le).trans (by
        rw [diskMove_norm_comm]
        exact le_max_left _ _))
  have lower : BddBelow (centeredMarkMax a b c '' ball (0:ℂ) 1) := by
    refine ⟨0,?_⟩
    rintro _ ⟨w,_,rfl⟩
    exact (norm_nonneg _).trans (le_max_left _ _)
  have nonempty : (centeredMarkMax a b c '' ball (0:ℂ) 1).Nonempty :=
    ⟨_,⟨k,sub kK,rfl⟩⟩
  refine ⟨k,sub kK,le_antisymm ?_ (csInf_le lower ⟨k,sub kK,rfl⟩),minAll⟩
  apply le_csInf nonempty
  rintro _ ⟨w,hw,rfl⟩
  exact minAll w hw

end
end KiwiLean.R400.FixedPseudohyperbolicCenter
