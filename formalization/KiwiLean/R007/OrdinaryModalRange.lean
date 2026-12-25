import KiwiLean.R007.DurfeeWindowShape

/-! Any modal sequence eventually lies in the true physical range
1≤d≤M, and every fixed integer endpoint threshold is eventually
available. No additional growth or subsequence assumption is needed. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.BlockFourier.Temperature
open Real Filter SideCLT
open scoped Topology

theorem modal_physical_range (M:ℕ→ℝ)(p:∀n,0<M n)(d:ℕ→ℕ)
    (large:Tendsto M atTop atTop)(modal:Tendsto (fun n=>(d n:ℝ)/M n) atTop (𝓝 b)):
    Tendsto d atTop atTop ∧ ∀ᶠ n in atTop,(d n:ℝ)≤M n:=by
  have bp:0<b:=log_pos (by norm_num)
  have b1:b<1:=by
    unfold b
    apply (log_lt_iff_lt_exp (by norm_num:(0:ℝ)<2)).mpr
    linarith only [Real.add_one_lt_exp (by norm_num:(1:ℝ)≠0)]
  have low:∀ᶠ n in atTop,b/2<(d n:ℝ)/M n:=
    modal.eventually (lt_mem_nhds (show b/2<b by linarith only [bp]))
  have hi:∀ᶠ n in atTop,(d n:ℝ)/M n<1:=modal.eventually (gt_mem_nhds b1)
  constructor
  · apply tendsto_atTop.mpr;intro a
    filter_upwards [low,large.eventually_ge_atTop ((a:ℝ)/(b/2))] with n hn hm
    have H:= (lt_div_iff₀ (p n)).mp hn
    have J:= (div_le_iff₀ (half_pos bp)).mp hm
    have Z:(a:ℝ)≤d n:=by linarith only [H,J]
    exact_mod_cast Z
  · filter_upwards [hi] with n hn
    exact ((div_lt_iff₀ (p n)).mp hn).le.trans_eq (one_mul _)

theorem modal_power_transfer (M:ℕ→ℝ)(p:∀n,0<M n)(d:ℕ→ℕ)
    (large:Tendsto M atTop atTop)(modal:Tendsto (fun n=>(d n:ℝ)/M n) atTop (𝓝 b))
    (θ c:ℝ)(f:ℕ→ℝ)
    (H:Tendsto (fun n=>((d n:ℝ)+1)^θ*f n) atTop (𝓝 c)):
    Tendsto (fun n=>(M n)^θ*f n) atTop (𝓝 (b^(-θ)*c)):=by
  have bp:0<b:=log_pos (by norm_num)
  have D:Tendsto (fun n=>((d n:ℝ)+1)/M n) atTop (𝓝 b):=by
    have I : Tendsto (fun n=>1/M n) atTop (𝓝 (0:ℝ)) :=
      tendsto_const_nhds.div_atTop large
    have J:=modal.add I
    rw [add_zero] at J
    exact J.congr (fun n=>(add_div _ _ _).symm)
  have Z:= (D.rpow_const (p:=-θ) (Or.inl bp.ne')).mul H
  apply Z.congr
  intro n
  have dn:0<(d n:ℝ)+1:=by positivity
  rw [Real.div_rpow dn.le (p n).le,Real.rpow_neg dn.le,Real.rpow_neg (p n).le]
  field_simp [(Real.rpow_pos_of_pos dn θ).ne',(Real.rpow_pos_of_pos (p n) θ).ne']

#print axioms modal_physical_range
#print axioms modal_power_transfer
end KiwiLean.R007.BlockFourier.Temperature
