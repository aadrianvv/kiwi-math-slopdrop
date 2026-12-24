import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
/-! An eventually nondecreasing nonnegative sequence, sampled with
a slowly varying one-step multiplicative weight, has no additional
odd-size limiting constant once its full even subsequence converges. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.PartitionSmooth
open Filter Real
open scoped Topology
theorem doubles:Tendsto (fun n:ℕ=>2*n) atTop atTop:=by
  apply tendsto_atTop.mpr;intro b;filter_upwards [eventually_ge_atTop b] with n hn;omega
theorem parity_join {f:ℕ→ℝ} {a:ℝ} (E:Tendsto (fun n=>f (2*n)) atTop (𝓝 a))
    (O:Tendsto (fun n=>f (2*n+1)) atTop (𝓝 a)):Tendsto f atTop (𝓝 a):=by
  apply Metric.tendsto_nhds.mpr;intro ε ep
  obtain ⟨N,H⟩:=eventually_atTop.mp ((Metric.tendsto_nhds.mp E ε ep).and (Metric.tendsto_nhds.mp O ε ep))
  filter_upwards [eventually_ge_atTop (2*N)] with n hn
  obtain ⟨e,o⟩:=H (n/2) (by omega)
  rcases Nat.mod_two_eq_zero_or_one n with h|h
  · rwa [show 2*(n/2)=n by omega] at e
  · rwa [show 2*(n/2)+1=n by omega] at o

theorem interpolate_weighted (g a:ℕ→ℝ) {c:ℝ}
    (gp:∀ n,0<n→0<g n) (mono:∀ n,0<n→a n≤a (n+1))
    (ratio:Tendsto (fun n=>g (n+1)/g n) atTop (𝓝 1))
    (even:Tendsto (fun n=>g (2*n)*a (2*n)) atTop (𝓝 c)):
    Tendsto (fun n=>g n*a n) atTop (𝓝 c):=by
  apply parity_join even
  have twoOdd: Tendsto (fun n:ℕ=>2*n+1) atTop atTop:=
    (tendsto_add_atTop_nat 1).comp doubles
  have down:=even.mul (ratio.comp doubles)
  have up:=(even.comp (tendsto_add_atTop_nat 1)).div (ratio.comp twoOdd) (by norm_num)
  simp only [mul_one] at down
  simp only [div_one] at up
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' down up
  · filter_upwards [eventually_ge_atTop 1] with n hn
    have H:=mono (2*n) (by omega)
    have G:=gp (2*n) (by omega)
    change g (2*n)*a (2*n)*(g (2*n+1)/g (2*n))≤g (2*n+1)*a (2*n+1)
    rw [show g (2*n)*a (2*n)*(g (2*n+1)/g (2*n))=g (2*n+1)*a (2*n) by field_simp [G.ne']]
    exact mul_le_mul_of_nonneg_left H (gp _ (by omega)).le
  · filter_upwards [eventually_ge_atTop 1] with n hn
    have H:=mono (2*n+1) (by omega)
    have G:=gp (2*n+1+1) (by omega)
    have J:=gp (2*n+1) (by omega)
    change g (2*n+1)*a (2*n+1)≤g (2*(n+1))*a (2*(n+1))/(g (2*n+1+1)/g (2*n+1))
    rw [show 2*(n+1)=2*n+1+1 by omega]
    rw [show g (2*n+1+1)*a (2*n+1+1)/(g (2*n+1+1)/g (2*n+1))=
      g (2*n+1)*a (2*n+1+1) by field_simp [G.ne',J.ne']]
    exact mul_le_mul_of_nonneg_left H J.le

theorem power_ratio (a:ℝ):Tendsto (fun n:ℕ=>((n+1:ℕ):ℝ)^a/(n:ℝ)^a) atTop (𝓝 1):=by
  have H:=((tendsto_const_nhds (x:=(1:ℝ))).add tendsto_one_div_atTop_nhds_zero_nat)
  simp only [add_zero] at H
  have P:=H.rpow_const (p:=a) (Or.inl one_ne_zero)
  rw [Real.one_rpow] at P
  apply P.congr';filter_upwards [eventually_ge_atTop 1] with n hn
  have np:0<(n:ℝ):=by exact_mod_cast (show 0<n by omega)
  have q:1+1/(n:ℝ)=((n+1:ℕ):ℝ)/(n:ℝ):=by push_cast;field_simp;ring
  rw [q,Real.div_rpow (by positivity) np.le]
#print axioms interpolate_weighted
end KiwiLean.R007.PartitionSmooth
