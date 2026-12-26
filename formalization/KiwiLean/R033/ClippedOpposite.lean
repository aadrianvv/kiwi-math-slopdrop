import KiwiLean.R033.BrownianHeight
import KiwiLean.R033.MaximalPath
/-! An incomplete dyadic endpoint block and all contributions from
the opposite coefficient ordering. Reversing the ordering makes the
weights increase: the correct Abel bound costs at most twice the largest
weight, so the far end has the sharp one-sided logarithmic wall price. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R033
open Set ProbabilityTheory MeasureTheory Filter Real Finset KiwiLean.P4b KiwiLean.P4b.FBM
open scoped ENNReal

theorem pulse_antitone (t:ℝ):Antitone (pulse t):=by
  intro x y le
  unfold pulse
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left le (neg_nonpos.mpr (exp_pos _).le))

theorem brownian_clipped_profile (F:FBM (1/2)){q r:ℝ}(qp:0<q)(qr:q<r)(cap:r≤q+q)(t:ℝ)(w:F.Ω):
    |brownianPulse F qr.le t w|≤sqrt 2*blockHeight F q w*blockProfile (log q) t:=by
  rw [brownianPulse_physical F qr]
  have B:|primitiveOutput q r t (fun y=>F.B (y-q) w)|≤pulse t q*‖F.block q w‖:=by
    apply primitiveOutput_le qr.le t _ ((F.paths w).comp (continuous_id.sub continuous_const))
    intro y hy
    have H: |F.block q w (rescale q (y-q))|≤‖F.block q w‖:=(F.block q w).norm_coe_le_norm _
    rw [F.block_rescale qp (sub_nonneg.mpr hy.1) (by linarith only [cap,hy.2])] at H
    exact H
  have E:sqrt q*blockHeight F q w=‖F.block q w‖:=by unfold blockHeight;field_simp
  calc _ ≤ _ :=B
       _ = (pulse t q*sqrt q)*blockHeight F q w:=by rw [mul_assoc,E]
       _ ≤ _ :=by
         simpa only [mul_right_comm _ (blockProfile _ _)] using mul_le_mul_of_nonneg_right
           (normalized_pulse_bound qp t) (blockHeight_nonneg F q w)

theorem weighted_prefix_identity (u f:ℕ→ℝ)(n:ℕ):
    (∑j∈range n,f j*u j)=f n*pref u n-∑j∈range n,(f (j+1)-f j)*pref u (j+1):=by
  induction n with
  | zero=>simp [pref]
  | succ n ih=>
    rw [sum_range_succ,sum_range_succ,ih,pref_succ]
    ring

theorem increasing_weighted_prefix (u f:ℕ→ℝ)(n:ℕ)(mp:Monotone f)(f0:0≤f 0):
    |∑j∈range n,f j*u j|≤2*f n*runAbs u n:=by
  let M:=runAbs u n
  let d:=fun j=>f (j+1)-f j
  have d0(j:ℕ):0≤d j:=sub_nonneg.mpr (mp (Nat.le_succ j))
  have fn:0≤f n:=f0.trans (mp (Nat.zero_le _))
  have tel(k:ℕ):∑j∈range k,d j=f k-f 0:=by
    induction k with
    | zero=>simp
    | succ k ih=>rw [sum_range_succ,ih];dsimp only [d];ring
  have H:|∑j∈range n,d j*pref u (j+1)|≤(f n-f 0)*M:=by
    apply (Finset.abs_sum_le_sum_abs _ _).trans
    rw [←tel,Finset.sum_mul]
    apply Finset.sum_le_sum
    intro j hj
    rw [abs_mul,abs_of_nonneg (d0 j)]
    exact mul_le_mul_of_nonneg_left (pref_le_runAbs u (Finset.mem_range.mp hj)) (d0 j)
  have L:=abs_sub (f n*pref u n) (∑j∈range n,d j*pref u (j+1))
  have G:|f n*pref u n|≤f n*M:=by
    rw [abs_mul,abs_of_nonneg fn];exact mul_le_mul_of_nonneg_left (pref_le_runAbs u le_rfl) fn
  rw [weighted_prefix_identity]
  change |f n*pref u n-∑j∈range n,d j*pref u (j+1)|≤_
  nlinarith only [H,L,G,mul_nonneg f0 (runAbs_nonneg u n)]

theorem opposite_block_profile (u:ℕ→ℝ)(n:ℕ)(y:ℕ→ℝ)(ym:Antitone y)
    {R q D t:ℝ}(Rp:0<R)(qp:0<q)(D0:0≤D)(far:R≤y n)
    (bound:runAbs u n≤sqrt q*D):
    |∑j∈range n,pulse t (y j)*u j| ≤ 2*sqrt 2*sqrt (q/R)*D*blockProfile (log R) t:=by
  have mono:Monotone (fun j=>pulse t (y j)):=fun _ _ h=>(pulse_antitone t) (ym h)
  have h:=increasing_weighted_prefix u (fun j=>pulse t (y j)) n mono (pulse_nonneg _ _)
  have E: sqrt q=sqrt R*sqrt (q/R):=by rw [Real.sqrt_div qp.le];field_simp
  have f:=mul_le_mul ((pulse_antitone t) far) bound (runAbs_nonneg u n) (pulse_nonneg _ _)
  have g:=mul_le_mul_of_nonneg_right (normalized_pulse_bound Rp t) (mul_nonneg (sqrt_nonneg (q/R)) D0)
  rw [E] at f
  calc _ ≤ _ :=h
       _ = 2*(pulse t (y n)*runAbs u n):=by ring
       _ ≤ 2*(pulse t R*(sqrt R*sqrt (q/R)*D)):=mul_le_mul_of_nonneg_left f (by norm_num)
       _ = 2*((pulse t R*sqrt R)*(sqrt (q/R)*D)):=by ring
       _ ≤ 2*((sqrt 2*blockProfile (log R) t)*(sqrt (q/R)*D)):=mul_le_mul_of_nonneg_left g (by norm_num)
       _ = _ :=by ring
#print axioms brownian_clipped_profile
#print axioms opposite_block_profile
end KiwiLean.R033
