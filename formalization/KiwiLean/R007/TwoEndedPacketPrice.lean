import KiwiLean.R007.TwoEndedPacketBudget
import Mathlib.Analysis.Real.Sqrt
/-! Raw even moments give the required packet prices under the actual
square-root conditional change of measure. Widening the packet decay
from b^d to r^d, b<r<1, yields a **summable** geometric bill across
the two ends, with the wall mass Z intact. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.BlockApprox
open Finset MeasureTheory Real

theorem relaxed_packet_sqrt (S b r wall:ℝ)(hS:0≤S)(b0:0≤b)(r0:0<r)(lp:0<wall)(p d:ℕ):
    Real.sqrt (S*(b^d)^(2*p)/(wall*r^d)^(2*p))=
       (Real.sqrt S/wall^p)*((b/r)^p)^d:=by
  let u:=b^d/(wall*r^d)
  have nn:0≤u:=div_nonneg (pow_nonneg b0 _) (mul_nonneg lp.le (pow_nonneg r0.le _))
  have a:S*(b^d)^(2*p)/(wall*r^d)^(2*p)=S*(u^p)^2:=by
    unfold u;rw [div_pow,div_pow];simp only [←pow_mul];rw [Nat.mul_comm p 2];ring
  rw [a,Real.sqrt_mul hS,Real.sqrt_sq (pow_nonneg nn p)]
  unfold u;rw [div_pow,mul_pow,div_pow,div_pow]
  rw [show (b^p)^d=(b^d)^p by rw [←pow_mul,←pow_mul,Nat.mul_comm p d],
      show (r^p)^d=(r^d)^p by rw [←pow_mul,←pow_mul,Nat.mul_comm p d]]
  ring

theorem rare_packet_simultaneous_from_moments {Ω:Type*} [MeasurableSpace Ω] (ν:Measure Ω)[IsFiniteMeasure ν]
    (J:ℕ)(H error:ℕ→Ω→ℝ)(a b r wall Z C S:ℝ)(p:ℕ)(pp:0<p)
    (a0:0≤a)(ar:a<r)(b0:0≤b)(br:b<r)(r1:r≤1)(lp:0<wall)
    (z0:0≤Z)(c0:0≤C)(s0:0≤S)
    (add:∀t≤J,∀w,abs (error t w)≤∑s∈range (J+1),a^nestDist s t*H s w)
    (cost:∀s≤J,∀x:ℝ,0<x→ν.real {w|x<H s w}≤Z*C*
      Real.sqrt (S*(b^packetDepth J s)^(2*p)/x^(2*p))):
    ν.real {w|∃t≤J, wall*r^packetDepth J t*(2/(1-a/r))<abs (error t w)}≤
      Z*(C*(Real.sqrt S/wall^p))*2/(1-(b/r)^p):=by
  have rp:0<r:=b0.trans_lt br
  have q: (b/r)^p<1:=pow_lt_one₀ (div_nonneg b0 rp.le) ((div_lt_one rp).mpr br) pp.ne'
  apply rare_packet_simultaneous ν J H error a r wall Z (C*(Real.sqrt S/wall^p)) ((b/r)^p)
    a0 ar r1 lp.le z0 (by positivity) (by positivity) q add
  intro s hs
  have P:=cost s hs (wall*r^packetDepth J s) (mul_pos lp (pow_pos rp _))
  rw [relaxed_packet_sqrt S b r wall s0 b0 rp lp] at P
  exact P.trans_eq (by ring)
#print axioms rare_packet_simultaneous_from_moments
end KiwiLean.R007.BlockApprox
