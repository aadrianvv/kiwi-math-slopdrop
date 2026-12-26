import KiwiLean.R007.DyadicEndpointBudget
import Mathlib.Analysis.Real.Sqrt
/-! Dividing the actual weighted row readout by its natural square-root
scale produces geometric off-diagonal decay in the *integer* block
addresses. No abstract decay of this weight is assumed. The estimate
holds simultaneously for every threshold in its full dyadic slab. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.BlockApprox
open Finset Real

theorem normalized_packet_weight {c y:ℝ}(hc:1≤c){s t:ℕ}(lo:c^t≤y)(hi:y≤c^(t+1)):
    min 1 ((y/c^s)^2)*c^s/y ≤ c*(1/c)^nestDist s t:=by
  have cp:0<c:=zero_lt_one.trans_le hc
  have yp:0<y:=(pow_pos cp t).trans_le lo
  by_cases st:s≤t
  · have eq:c^t=c^s*c^(t-s):=by rw [←pow_add,Nat.add_sub_of_le st]
    have w:c^s/y≤1/c^(t-s):=by
      apply (div_le_div_iff₀ yp (pow_pos cp _)).2
      simpa only [one_mul,←eq] using lo
    have d:nestDist s t=t-s:=by unfold nestDist;omega
    calc _≤1*c^s/y:=div_le_div_of_nonneg_right
              (mul_le_mul_of_nonneg_right (min_le_left ..) (pow_nonneg cp.le _)) yp.le
         _≤1/c^(t-s):=by simpa only [one_mul] using w
         _≤c*(1/c)^nestDist s t:=by
              rw [d,one_div_pow]
              exact le_mul_of_one_le_left (by positivity) hc
  · have ts:t≤s:=by omega
    have eq:c^s=c^t*c^(s-t):=by rw [←pow_add,Nat.add_sub_of_le ts]
    have w:y/c^s≤c/c^(s-t):=by
      apply (div_le_div_iff₀ (pow_pos cp _) (pow_pos cp _)).2
      calc _ ≤ c^(t+1)*c^(s-t):=mul_le_mul_of_nonneg_right hi (pow_nonneg cp.le _)
           _ = _ := by rw [pow_succ,eq];ring
    have d:nestDist s t=s-t:=by unfold nestDist;omega
    calc _≤(y/c^s)^2*c^s/y:=div_le_div_of_nonneg_right
              (mul_le_mul_of_nonneg_right (min_le_right ..) (pow_nonneg cp.le _)) yp.le
         _=y/c^s:=by field_simp [cp.ne',yp.ne']
         _≤c/c^(s-t):=w
         _=c*(1/c)^nestDist s t:=by rw [d,one_div_pow,div_eq_mul_one_div]

theorem square_root_dyadic (s:ℕ):sqrt ((2:ℝ)^s)=(sqrt 2)^s:=by
  have p:0≤(sqrt 2)^s:=by positivity
  apply (sq_eq_sq₀ (sqrt_nonneg _) p).mp
  rw [sq_sqrt (by positivity),←pow_mul,Nat.mul_comm s 2,pow_mul,sq_sqrt (by norm_num)]

theorem physical_packet_decay {s t:ℕ}{k:ℝ}(lo:(2:ℝ)^t≤k)(hi:k≤(2:ℝ)^(t+1)):
    min 1 (k/2^s)*sqrt ((2:ℝ)^s)/sqrt k
      ≤sqrt 2*(1/sqrt 2)^nestDist s t:=by
  have kp:0<k:=(pow_pos (by norm_num : (0:ℝ)<2) t).trans_le lo
  have low: (sqrt 2)^t≤sqrt k:=by rw [←square_root_dyadic];exact sqrt_le_sqrt lo
  have high:sqrt k≤(sqrt 2)^(t+1):=by rw [←square_root_dyadic];exact sqrt_le_sqrt hi
  have P:=normalized_packet_weight (s:=s) (by exact one_le_sqrt.mpr (by norm_num : (1:ℝ)≤2)) low high
  have W:(sqrt k/(sqrt 2)^s)^2=k/2^s:=by rw [←square_root_dyadic,div_pow,sq_sqrt kp.le,sq_sqrt (by positivity)]
  simpa only [W,square_root_dyadic] using P
#print axioms physical_packet_decay
end KiwiLean.R007.BlockApprox
