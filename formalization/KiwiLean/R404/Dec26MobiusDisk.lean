import KiwiLean.R404.Dec26RecenterWidth
import Mathlib.Analysis.Complex.Schwarz

/-! A disk automorphism with a specified interior center is unique up to one
unit factor on the *closed* disk. Its relative coordinates have no phase
ambiguity, even when the observation point and the opening mark both move. -/
namespace KiwiLean.R404.Triangular.Drive.ArcRead.Recenter

open Set Metric Filter
open scoped Topology ComplexConjugate
noncomputable section

theorem Mden {a z : ℂ} (ha : ‖a‖<1) (hz : ‖z‖≤1) : 1-conj a*z ≠ 0 := by
  have sm : ‖conj a*z‖<1 := by
    rw [norm_mul,Complex.norm_conj]
    exact (mul_le_of_le_one_right (norm_nonneg _) hz).trans_lt ha
  intro eq
  have bad := congrArg norm (sub_eq_zero.mp eq)
  exact sm.ne (bad.symm.trans norm_one)

private lemma norm_gap (a z:ℂ) : ‖1-conj a*z‖^2 - ‖z-a‖^2 =
    (1-‖a‖^2)*(1-‖z‖^2) := by
  simp only [Complex.sq_norm,Complex.normSq_apply,Complex.sub_re,Complex.sub_im,
    Complex.one_re,Complex.one_im,Complex.mul_re,Complex.mul_im,Complex.conj_re,Complex.conj_im]
  ring

theorem M_open {a : ℂ} (ha : ‖a‖<1) : MapsTo (M a) (ball 0 1) (ball 0 1) := by
  intro z hz
  have zp := mem_ball_zero_iff.mp hz
  rw [mem_ball_zero_iff,M,norm_div,div_lt_one (norm_pos_iff.mpr (Mden ha zp.le))]
  rw [← sq_lt_sq₀ (norm_nonneg _) (norm_nonneg _),← sub_pos,norm_gap]
  exact mul_pos (by nlinarith only [ha,norm_nonneg a]) (by nlinarith only [zp,norm_nonneg z])

theorem M_closed {a : ℂ} (ha : ‖a‖<1) : MapsTo (M a) (closedBall 0 1) (closedBall 0 1) := by
  intro z hz
  have zp := mem_closedBall_zero_iff.mp hz
  rw [mem_closedBall_zero_iff,M,norm_div,div_le_one (norm_pos_iff.mpr (Mden ha zp))]
  rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _),← sub_nonneg,norm_gap]
  exact mul_nonneg (by nlinarith only [ha,norm_nonneg a]) (by nlinarith only [zp,norm_nonneg z])

theorem M_reg {a : ℂ} (ha : ‖a‖<1) : DiffContOnCl ℂ (M a) (ball 0 1) := by
  have diff {z : ℂ} (hz : z ∈ closedBall (0:ℂ) 1) : DifferentiableAt ℂ (M a) z :=
    (differentiableAt_id.sub_const _).div ((differentiableAt_id.const_mul _).const_sub _) (Mden ha (mem_closedBall_zero_iff.mp hz))
  refine ⟨fun z hz => (diff (ball_subset_closedBall hz)).differentiableWithinAt,?_⟩
  rw [closure_ball _ one_ne_zero]
  exact fun z hz => (diff hz).continuousAt.continuousWithinAt

theorem M_inverse {a z : ℂ} (ha : ‖a‖<1) (hz : z ∈ closedBall (0:ℂ) 1) :
    M (-a) (M a z)=z := by
  have zn := Mden ha (mem_closedBall_zero_iff.mp hz)
  have dn := Mden (show ‖-a‖<1 by simpa using ha)
    (mem_closedBall_zero_iff.mp (M_closed ha hz))
  change (M a z - -a)/(1-conj (-a)*M a z)=z
  apply (div_eq_iff dn).mpr
  have e : M a z * (1-conj a*z)=z-a := div_mul_cancel₀ _ zn
  rw [map_neg]
  linear_combination e

/-- Schwarz rigidity with a left inverse only; extend the resulting phase
identity to all boundary markings, not only interior points. -/
theorem rotation_of_leftInverse {f g : ℂ → ℂ}
    (df : DiffContOnCl ℂ f (ball 0 1)) (dg : DifferentiableOn ℂ g (ball 0 1))
    (fi : MapsTo f (ball 0 1) (ball 0 1)) (gi : MapsTo g (ball 0 1) (ball 0 1))
    (f0 : f 0=0) (g0 : g 0=0) (inv : LeftInvOn g f (ball 0 1)) :
    ∃ c : ℂ, ‖c‖=1 ∧ EqOn f (fun z => c*z) (closedBall 0 1) := by
  have fcap : MapsTo f (ball 0 1) (closedBall (f 0) 1) :=
    f0.symm ▸ fun _ h => ball_subset_closedBall (fi h)
  have gcap : MapsTo g (ball 0 1) (closedBall (g 0) 1) :=
    g0.symm ▸ fun _ h => ball_subset_closedBall (gi h)
  have fder := Complex.norm_deriv_le_one_of_mapsTo_ball df.1 fcap zero_lt_one
  have gder := Complex.norm_deriv_le_one_of_mapsTo_ball dg gcap zero_lt_one
  have eq : g ∘ f =ᶠ[𝓝 (0:ℂ)] id := by
    filter_upwards [ball_mem_nhds (0:ℂ) zero_lt_one] with z hz
    exact inv hz
  have ddf := df.1.differentiableAt (ball_mem_nhds (0:ℂ) zero_lt_one)
  have ddg : DifferentiableAt ℂ g (f 0) := by rw [f0];exact dg.differentiableAt (ball_mem_nhds _ zero_lt_one)
  have comp := eq.deriv_eq
  rw [(ddg.hasDerivAt.comp 0 ddf.hasDerivAt).deriv,f0,deriv_id] at comp
  have cp := congrArg norm comp
  rw [norm_mul,norm_one] at cp
  have unit : ‖deriv f 0‖=1 := le_antisymm fder (cp.symm.le.trans (mul_le_of_le_one_left (norm_nonneg _) gder))
  refine ⟨deriv f 0,unit,?_⟩
  have eqOn : EqOn f (fun z => deriv f 0*z) (ball 0 1) := by
    have e := Complex.affine_of_mapsTo_ball_of_norm_dslope_eq_div df.1 fcap
      (mem_ball_self zero_lt_one) (by simpa only [dslope_same,div_one] using unit)
    intro z hz
    simpa only [f0,zero_add,sub_zero,dslope_same,smul_eq_mul,mul_comm z] using e hz
  have cl := closure_ball (0:ℂ) (one_ne_zero : (1:ℝ)≠0)
  exact eqOn.of_subset_closure (cl ▸ df.2) (continuous_const.mul continuous_id).continuousOn
    ball_subset_closedBall cl.ge

#print axioms M_inverse
#print axioms rotation_of_leftInverse
end
end KiwiLean.R404.Triangular.Drive.ArcRead.Recenter


