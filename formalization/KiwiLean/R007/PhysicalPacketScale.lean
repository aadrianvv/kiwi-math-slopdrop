import KiwiLean.R007.TwoEndedPacketBudget
import Mathlib.Analysis.SpecialFunctions.Pow.Real
/-! The 1/192 gain for the TRUE sampler, after division by the fluctuation
scale of its own block, is geometric in the physical block index, also for
the last truncated packet. No lower bound on the number of cells is needed. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.BlockApprox
open Real

def packetGain:ℝ:=(2:ℝ)^(-(1/192:ℝ))
def packetFactor:ℝ:=(2:ℝ)^((1/2:ℝ)-1/192)

theorem packetGain_mem:0<packetGain ∧ packetGain<1:=by
  constructor
  · exact Real.rpow_pos_of_pos (by norm_num) _
  · exact Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by norm_num)

theorem physical_packet_scale {n s:ℕ}(hn:n≤2^s):
    (2*(n:ℝ))^((1/2:ℝ)-1/192) ≤ packetFactor*Real.sqrt ((2:ℝ)^s)*packetGain^s:=by
  let L:ℝ:=(2:ℝ)^s
  have lp:0<L:=by dsimp [L];positivity
  have nx:(n:ℝ)≤L:=by dsimp only [L];exact_mod_cast hn
  have G:L^(-(1/192:ℝ))=packetGain^s:=by
    unfold L packetGain
    rw [←Real.rpow_natCast_mul (by norm_num : (0:ℝ)≤2),mul_comm (s:ℝ),Real.rpow_mul_natCast (by norm_num : (0:ℝ)≤2)]
  calc
    _ ≤ (2*L)^((1/2:ℝ)-1/192):=Real.rpow_le_rpow (by positivity) (by gcongr) (by norm_num)
    _ = packetFactor*(L^(1/2:ℝ)*L^(-(1/192:ℝ))):=by
      rw [Real.mul_rpow (by norm_num : (0:ℝ)≤2) lp.le]
      dsimp only [packetFactor]
      rw [←Real.rpow_add lp];congr 2
    _ = _ := by rw [←Real.sqrt_eq_rpow,G,mul_assoc]

theorem physical_packet_sqrt_price {n s J p:ℕ}(hn:n≤2^s){S x:ℝ}(s0:0≤S)(xp:0<x):
    Real.sqrt (S*((2*(n:ℝ))^((1/2:ℝ)-1/192))^p/(x*Real.sqrt ((2:ℝ)^s))^p)
       ≤Real.sqrt (S*(packetFactor*packetGain^(packetDepth J s))^p/x^p):=by
  let y:=Real.sqrt ((2:ℝ)^s)
  have yp:0<y:=Real.sqrt_pos.mpr (by positivity)
  have fac:0≤packetFactor:=Real.rpow_nonneg (by norm_num) _
  have gpow:packetGain^s≤packetGain^(packetDepth J s):=
    pow_le_pow_of_le_one packetGain_mem.1.le packetGain_mem.2.le (min_le_left ..)
  have L:(2*(n:ℝ))^((1/2:ℝ)-1/192)≤(packetFactor*packetGain^(packetDepth J s))*y:=
    (physical_packet_scale hn).trans ((mul_le_mul_of_nonneg_left gpow (mul_nonneg fac yp.le)).trans_eq (by ring))
  apply Real.sqrt_le_sqrt
  apply (div_le_div_iff₀ (pow_pos (mul_pos xp yp) _) (pow_pos xp _)).2
  have P:=pow_le_pow_left₀ (Real.rpow_nonneg (by positivity) _) L p
  calc _≤(S*((packetFactor*packetGain^(packetDepth J s))*y)^p)*x^p:=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left P s0) (pow_nonneg xp.le _)
       _=_:=by simp only [mul_pow];ring
#print axioms physical_packet_sqrt_price
end KiwiLean.R007.BlockApprox
