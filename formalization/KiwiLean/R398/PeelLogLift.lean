import KiwiLean.R398.BlochDisk
import Mathlib.Analysis.Complex.BranchLogRoot
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Analysis.Calculus.Deriv.Inverse

/-!
# A weak Koebe estimate from a logarithmic lift

For a univalent map omitting a point b, a logarithm of f−b cannot
take two values differing by one vertical period. The elementary
Bloch bound, used on each subdisk, thus controls its derivative.
The large constant is harmless: only some power will be needed.
-/

namespace KiwiLean.R398.Arm.Transform.Stop.Peel.Distortion

open Complex Filter Metric Set
open scoped Topology
noncomputable section

def period : ℂ := 2*Real.pi*I

theorem period_norm : ‖period‖ = 2*Real.pi := by
  rw [period,norm_mul,norm_mul,norm_I,mul_one,Complex.norm_real,Real.norm_eq_abs,
    abs_of_pos Real.pi_pos]
  norm_num

structure LogLift (f : ℂ → ℂ) (b c : ℂ) (R : ℝ) where
  g : ℂ → ℂ
  value : ∀ z ∈ ball c R, exp (g z) = f z-b
  slope : ∀ z ∈ ball c R, HasDerivAt g (deriv f z/(f z-b)) z
  avoid : ∀ z ∈ ball c R, ∀ w ∈ ball c R, g z-g w ≠ period

theorem lift {f : ℂ → ℂ} {b c : ℂ} {R : ℝ} (rp : 0 < R)
    (diff : DifferentiableOn ℂ f (ball c R)) (inj : InjOn f (ball c R))
    (missing : ∀ z ∈ ball c R, f z ≠ b) : Nonempty (LogLift f b c R) := by
  have simple : IsSimplyConnected (ball c R) := by
    let _ := (convex_ball c R).contractibleSpace ⟨c,mem_ball_self rp⟩
    change SimplyConnectedSpace (ball c R)
    infer_instance
  have nonzero : 0 ∉ (fun z => f z-b) '' ball c R := by
    rintro ⟨z,hz,eq⟩
    exact missing z hz (sub_eq_zero.mp eq)
  obtain ⟨g,cont,eq⟩ := Complex.exists_continuousOn_eqOn_exp_comp simple isOpen_ball
    (diff.continuousOn.sub continuousOn_const) nonzero
  have value (z : ℂ) (hz : z ∈ ball c R) : exp (g z) = f z-b := eq hz
  refine ⟨⟨g,value,?_,?_⟩⟩
  · intro z hz
    have d := diff.differentiableAt (isOpen_ball.mem_nhds hz)
    have h := HasDerivAt.of_comp_left (cont.continuousAt (isOpen_ball.mem_nhds hz))
      (Complex.hasDerivAt_exp _) (d.hasDerivAt.sub_const b) (exp_ne_zero _)
      (isOpen_ball.eventually_mem hz |>.mono fun _ hw => eq hw)
    rwa [value z hz] at h
  · intro z hz w hw same
    have e : exp (g z) = exp (g w) := exp_eq_exp_iff_exp_sub_eq_one.mpr
      (by rw [same];exact exp_two_pi_mul_I)
    rw [value z hz,value w hw] at e
    have ne := norm_ne_zero_iff.mp (period_norm.trans_ne (by positivity : 2*Real.pi ≠ 0))
    exact ne (same.symm.trans (sub_eq_zero.mpr (congrArg g (inj hz hw (sub_left_inj.mp e)))))

namespace LogLift

variable {f : ℂ → ℂ} {b c : ℂ} {R : ℝ} (L : LogLift f b c R)

theorem diff : DifferentiableOn ℂ L.g (ball c R) :=
  fun z hz => (L.slope z hz).differentiableAt.differentiableWithinAt

theorem local_bound {z : ℂ} {d : ℝ} (dp : 0 < d) (sub : ball z d ⊆ ball c R) :
    ‖deriv L.g z‖ * d ≤ 1024 := by
  let T := fun w : ℂ => z+(d:ℂ)*w
  have into : MapsTo T (ball 0 1) (ball c R) := by
    intro w hw
    apply sub
    rw [mem_ball,dist_zero_right] at hw
    rw [mem_ball,dist_eq_norm,show T w-z = d*w by unfold T;ring,norm_mul,
      Complex.norm_real,Real.norm_eq_abs,abs_of_pos dp]
    exact mul_lt_of_lt_one_right dp hw
  have cap := Clearance.derivative_le_of_no_period
    (L.diff.comp (show DifferentiableOn ℂ T (ball 0 1) by unfold T;fun_prop) into)
    (fun z hz w hw => L.avoid _ (into hz) _ (into hw))
  have dt : HasDerivAt T (d:ℂ) 0 :=
    (((hasDerivAt_id' (0:ℂ)).const_mul (d:ℂ)).const_add z).congr_deriv (mul_one _)
  have dg := L.diff.differentiableAt (isOpen_ball.mem_nhds (into (mem_ball_self zero_lt_one)))
  rw [(dg.hasDerivAt.comp 0 dt).deriv,show T 0 = z by simp [T],norm_mul,
    Complex.norm_real,Real.norm_eq_abs,abs_of_pos dp,period_norm] at cap
  linarith only [cap,Real.pi_le_four]

include L in
theorem derivative (rp : 0 < R) : ‖deriv f c‖ * R ≤ 1024 * dist (f c) b := by
  have bound := L.local_bound rp Subset.rfl
  have ne : f c - b ≠ 0 := (L.value c (mem_ball_self rp)).symm.trans_ne (exp_ne_zero _)
  rw [(L.slope c (mem_ball_self rp)).deriv,norm_div,div_mul_eq_mul_div,
    div_le_iff₀ (norm_pos_iff.mpr ne)] at bound
  rwa [dist_eq_norm]

end LogLift
end
end KiwiLean.R398.Arm.Transform.Stop.Peel.Distortion
