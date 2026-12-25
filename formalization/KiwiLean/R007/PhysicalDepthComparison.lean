import KiwiLean.R007.TwoEndedPacketBudget
import KiwiLean.R007.ShellGeometry
import Mathlib.Data.Nat.Log
/-! Since log 2 < 1, the physical dyadic depth at an integer cut
dominates (not just up to constants) its reference Gaussian unit-shell
depth. This converts the actual uniform array error to the exponentially
decaying barrier without an endpoint or rounding loss. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.BlockApprox
open Real KiwiLean.R007.Gaussian

theorem physical_floor_depth {m k:ℕ}(kp:0<k)(km:k≤m):
    ⌊endDepth (log ((m:ℝ)+1)) (log (k:ℝ))⌋₊≤packetDepth (Nat.log 2 m) (Nat.log 2 k):=by
  let t:=Nat.log 2 k
  let J:=Nat.log 2 m
  have K:0<(k:ℝ):=by exact_mod_cast kp
  have m1:0<(m:ℝ)+1:=by positivity
  have kp':(1:ℝ)≤k:=by exact_mod_cast kp
  have km':(k:ℝ)≤(m:ℝ)+1:=(show (k:ℝ)≤m by exact_mod_cast km).trans (by linarith)
  have T:t≤J:=Nat.log_monotone km
  have U:0≤endDepth (log ((m:ℝ)+1)) (log (k:ℝ)):=le_min (log_nonneg kp') (sub_nonneg.mpr (log_le_log K km'))
  have l:log 2<1:=(log_lt_iff_lt_exp (by norm_num : (0:ℝ)<2)).mpr (by
    linarith only [Real.add_one_lt_exp (by norm_num : (1:ℝ)≠0)])
  have hL:(2:ℝ)^t≤k:=by exact_mod_cast (Nat.pow_log_le_self 2 kp.ne')
  have hH:(k:ℝ)≤(2:ℝ)^(t+1):=by exact_mod_cast (Nat.lt_pow_succ_log_self (by decide : 1<2) k).le
  have mH:(m:ℝ)+1≤(2:ℝ)^(J+1):=by
    exact_mod_cast (show m+1≤2^(J+1) from Nat.lt_pow_succ_log_self (by decide : 1<2) m)
  have lo:=log_le_log (by positivity : 0<(2:ℝ)^t) hL
  have hi:=log_le_log K hH
  have top:=log_le_log m1 mH
  rw [Real.log_pow] at lo hi top
  have jsub:(↑(J-t):ℝ)=(J:ℝ)-t:=Nat.cast_sub T
  have span:0<(J:ℝ)-t+1:=by
    have u:(t:ℝ)≤J:=by exact_mod_cast T
    linarith
  apply le_min
  · apply Nat.le_of_lt_succ;apply (Nat.floor_lt U).mpr
    apply (min_le_left ..).trans_lt
    apply hi.trans_lt
    simpa only [mul_one] using mul_lt_mul_of_pos_left l (by positivity : (0:ℝ)<(t+1:ℕ))
  · apply Nat.le_of_lt_succ;apply (Nat.floor_lt U).mpr
    apply (min_le_right ..).trans_lt
    have H:=mul_lt_mul_of_pos_left l span
    push_cast at lo hi top ⊢
    rw [jsub]
    linarith only [lo,top,H]

#print axioms physical_floor_depth
end KiwiLean.R007.BlockApprox
