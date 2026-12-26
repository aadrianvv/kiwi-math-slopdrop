import KiwiLean.R007.PhysicalPacketExceptional
import KiwiLean.R007.PhysicalPacketDecay
/-! Collapse every physical packet on its good event, at each true
integer threshold k. Applying a single exception bound for the packets
therefore controls an arbitrary number of thresholds simultaneously. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.BlockApprox
open Finset MeasureTheory Real Set

theorem physical_cut_on_good {m k:ℕ}(kp:0<k)(km:k≤m)(r wall:ℝ)
    (ar:1/Real.sqrt 2<r)(r1:r≤1)(wp:0≤wall)(f:PacketIndex m→ℝ)
    (good:∀b,abs (f b)≤min 1 ((k:ℝ)/packetStart b)*physicalCap (Nat.log 2 m) b.val wall r):
    let t:=Nat.log 2 k
    abs (∑b:PacketIndex m,f b)/Real.sqrt k ≤
      Real.sqrt 2*wall*r^(packetDepth (Nat.log 2 m) t)*(2/(1-(1/Real.sqrt 2)/r)):=by
  intro t
  let J:=Nat.log 2 m
  let a:=1/Real.sqrt 2
  have a0:0≤a:=by dsimp [a];positivity
  have rp:0<r:=a0.trans_lt ar
  have kr:0<(k:ℝ):=by exact_mod_cast kp
  have K:0<Real.sqrt (k:ℝ):=Real.sqrt_pos.mpr kr
  have tJ:t≤J:=Nat.log_monotone km
  have lo:(2:ℝ)^t≤k:=by exact_mod_cast (Nat.pow_log_le_self 2 kp.ne')
  have hi:(k:ℝ)≤(2:ℝ)^(t+1):=by exact_mod_cast (Nat.lt_pow_succ_log_self (by decide : 1<2) k).le
  have cell (b:PacketIndex m):abs (f b)/Real.sqrt k≤
      (Real.sqrt 2*wall)*(a^nestDist b.val t*r^packetDepth J b.val):=by
    let d:=packetDepth J b.val
    have dt:0≤wall*r^d:=mul_nonneg wp (pow_nonneg rp.le _)
    have D:=physical_packet_decay (s:=b.val) lo hi
    calc _≤min 1 ((k:ℝ)/packetStart b)*physicalCap J b.val wall r/Real.sqrt k:=
              div_le_div_of_nonneg_right (good b) K.le
         _=(min 1 ((k:ℝ)/(2:ℝ)^b.val)*Real.sqrt ((2:ℝ)^b.val)/Real.sqrt k)*(wall*r^d):=by
              simp only [physicalCap,packetStart,Nat.cast_pow,Nat.cast_ofNat];dsimp only [d];ring
         _≤(Real.sqrt 2*a^nestDist b.val t)*(wall*r^d):=mul_le_mul_of_nonneg_right D dt
         _=_:=by ring
  have S:(∑b:PacketIndex m,a^nestDist b.val t*r^packetDepth J b.val)
      ≤r^packetDepth J t*(2/(1-a/r)):=by
    change (∑b:Fin (J+1),a^nestDist b.val t*r^packetDepth J b.val)≤_
    rw [Fin.sum_univ_eq_sum_range (fun b=>a^nestDist b t*r^packetDepth J b)]
    exact packet_depth_convolution a r a0 ar r1 J t tJ
  calc _≤(∑b:PacketIndex m,abs (f b))/Real.sqrt k:=div_le_div_of_nonneg_right (abs_sum_le_sum_abs ..) K.le
       _=∑b:PacketIndex m,abs (f b)/Real.sqrt k:=Finset.sum_div ..
       _≤∑b:PacketIndex m,(Real.sqrt 2*wall)*(a^nestDist b.val t*r^packetDepth J b.val):=
          sum_le_sum fun b _=>cell b
       _=(Real.sqrt 2*wall)*(∑b:PacketIndex m,a^nestDist b.val t*r^packetDepth J b.val):=(mul_sum ..).symm
       _≤(Real.sqrt 2*wall)*(r^packetDepth J t*(2/(1-a/r))):=
          mul_le_mul_of_nonneg_left S (mul_nonneg (Real.sqrt_nonneg _) wp)
       _=_:=by ring
#print axioms physical_cut_on_good
end KiwiLean.R007.BlockApprox
