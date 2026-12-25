import KiwiLean.R007.PhysicalPacketScale
import KiwiLean.R007.TwoEndedPacketPrice
import KiwiLean.R007.WholeDyadicAddresses
/-! An actual all-block price from the natural unscaled raw even-moment
bound. The final partial block is included. There is NO union over the
number of queried partition cuts or over the random cutoff. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.BlockApprox
open Finset MeasureTheory Real Set

def physicalCap (J s:ℕ)(wall r:ℝ):ℝ:=(wall*r^(packetDepth J s))*Real.sqrt ((2:ℝ)^s)

theorem physical_packet_exceptional {Ω:Type*} [MeasurableSpace Ω] (ν:Measure Ω)[IsFiniteMeasure ν]
    {m:ℕ}(hm:0<m)(B:PacketIndex m→Ω→ℝ)
    (r wall Z C S:ℝ)(p:ℕ)(pp:0<p)(br:packetGain<r)(lp:0<wall)
    (z0:0≤Z)(c0:0≤C)(s0:0≤S)
    (cost:∀b:PacketIndex m,∀x:ℝ,0<x→ν.real {w|x≤B b w}≤Z*C*
      Real.sqrt (S*((2*(packetCount b:ℝ))^((1/2:ℝ)-1/192))^(2*p)/x^(2*p))):
    let J:=Nat.log 2 m
    let W:=Real.sqrt (S*packetFactor^(2*p))/wall^p
    let q:=(packetGain/r)^p
    ν.real (⋃b:PacketIndex m,{w|physicalCap J b.val wall r<B b w})≤
      Z*C*W*2/(1-q):=by
  intro J W q
  have rp:0<r:=packetGain_mem.1.trans br
  have q0:0≤q:=pow_nonneg (div_nonneg packetGain_mem.1.le rp.le) p
  have q1:q<1:=pow_lt_one₀ (div_nonneg packetGain_mem.1.le rp.le) ((div_lt_one rp).mpr br) pp.ne'
  have fac:0≤packetFactor:=Real.rpow_nonneg (by norm_num) _
  have s1:0≤S*packetFactor^(2*p):=mul_nonneg s0 (pow_nonneg fac _)
  let A:=fun b:PacketIndex m=>{w|physicalCap J b.val wall r<B b w}
  have localPrice (b:PacketIndex m):ν.real (A b)≤Z*C*W*q^(packetDepth J b.val):=by
    let d:=packetDepth J b.val
    let x:=wall*r^d
    have xp:0<x:=mul_pos lp (pow_pos rp d)
    have capPos:0<physicalCap J b.val wall r:=mul_pos xp (Real.sqrt_pos.mpr (by positivity))
    have less:A b⊆{w|physicalCap J b.val wall r≤B b w}:=by
      intro w hw
      change physicalCap J b.val wall r<B b w at hw
      exact (show physicalCap J b.val wall r≤B b w from hw.le)
    have sz:=physical_packet_sqrt_price (J:=J) (p:=2*p) (S:=S) (x:=x) (s:=(b.val))
       (packet_limits hm b).2.2.1 s0 xp
    have R:Real.sqrt (S*(packetFactor*packetGain^d)^(2*p)/x^(2*p))=W*q^d:=by
      rw [mul_pow,←mul_assoc]
      exact relaxed_packet_sqrt _ _ _ _ s1 packetGain_mem.1.le rp lp p d
    calc ν.real (A b) ≤ ν.real {w|physicalCap J b.val wall r≤B b w}:=
             measureReal_mono less (measure_ne_top ν _)
         _ ≤ _:=cost b _ capPos
         _ ≤ Z*C*Real.sqrt (S*(packetFactor*packetGain^d)^(2*p)/x^(2*p)):=
             mul_le_mul_of_nonneg_left sz (mul_nonneg z0 c0)
         _ = _:=by rw [R];ring
  refine (measureReal_iUnion_fintype_le A).trans ((sum_le_sum (fun b _=>localPrice b)).trans ?_)
  rw [←mul_sum]
  have geo:(∑b:PacketIndex m,q^packetDepth J b.val)≤2/(1-q):=by
    change (∑b:Fin (J+1),q^packetDepth J b.val)≤_
    rw [Fin.sum_univ_eq_sum_range (fun b=>q^packetDepth J b)]
    exact packet_depth_series q q0 q1 J
  exact (mul_le_mul_of_nonneg_left geo (mul_nonneg (mul_nonneg z0 c0)
    (div_nonneg (Real.sqrt_nonneg _) (pow_nonneg lp.le _)))).trans_eq (by ring)
#print axioms physical_packet_exceptional
end KiwiLean.R007.BlockApprox
