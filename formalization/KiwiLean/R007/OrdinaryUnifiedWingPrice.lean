import KiwiLean.R007.OrdinaryBoundedPacketPenalty
import KiwiLean.R007.PermanentMarkedWing
/-! Express both sources of true packet error (the fixed-temperature
certificate plus a deterministic rounding penalty, or the independent
singleton certificate) on exactly the common all-cuts census scale. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.BlockApprox
open Set ProbabilityTheory MeasureTheory Filter Real Finset KiwiLean.R033

def physicalPacketScale (n:ℕ):ℝ:=(2*(n:ℝ))^((1/2:ℝ)-1/192)

theorem one_le_physical_packet_scale {n:ℕ}(np:0<n):1≤physicalPacketScale n:=by
  apply Real.one_le_rpow
  · have x:1≤(n:ℝ):=by exact_mod_cast np
    linarith
  · norm_num

theorem uniform_shifted_wing_tail {Ω:Type*}[MeasurableSpace Ω](Q:Measure Ω)[IsFiniteMeasure Q]
    (B:Ω→ℝ){Z C:ℝ}{n p:ℕ}(np:0<n)(z0:0≤Z)(c0:0≤C)(mass:Q.real univ≤Z)
    (tail:∀ x:ℝ,0<x→Q.real {w|x≤B w}≤Z*C*
      sqrt (slabC (2*p)*(physicalPacketScale n)^(2*p)/x^(2*p))):
    ∀ x:ℝ,0<x→Q.real {w|x≤B w+3}≤
      Z*((6:ℝ)^p+C*sqrt (slabC (2*p))*2^p)*
      sqrt (1*(physicalPacketScale n)^(2*p)/x^(2*p)):=by
  let X:=physicalPacketScale n
  let S:=slabC (2*p)
  have x1:1≤X:=one_le_physical_packet_scale np
  have x0:0≤X:=zero_le_one.trans x1
  have s0:0≤S:=by unfold S slabC;positivity [slabB_nonneg (2*p)]
  have plain(y:ℝ)(yp:0<y):Q.real {w|y≤B w}≤Z*C*sqrt S*(X/y)^p:=by
    convert tail y yp using 1
    rw [even_sqrt_price _ _ _ s0 x0 yp];ring
  intro y yp
  have H:=bounded_packet_penalty Q B Z C (sqrt S) X 3 p z0 c0 (sqrt_nonneg _) x1
    (by norm_num) mass plain y yp
  rw [even_sqrt_price _ _ _ zero_le_one x0 yp,Real.sqrt_one,one_mul]
  simpa only [show (2:ℝ)*3=6 by norm_num] using H

theorem uniform_singleton_wing_tail {Ω:Type*}[MeasurableSpace Ω](Q:Measure Ω)
    (B:Ω→ℝ){Z C K:ℝ}(p:ℕ)(z0:0≤Z)(c0:0≤C)(k0:0≤K)
    (tail:∀x:ℝ,0<x→Q.real {w|x≤B w}≤Z*C*sqrt (K/x^(2*p))):
    ∀ x:ℝ,0<x→Q.real {w|x≤B w}≤Z*(C*sqrt K)*
      sqrt (1*(physicalPacketScale 1)^(2*p)/x^(2*p)):=by
  have s:1≤physicalPacketScale 1:=one_le_physical_packet_scale (by decide)
  intro x xp
  have E:sqrt (K/x^(2*p))=sqrt K*((1:ℝ)/x)^p:=by
    simpa only [one_pow,mul_one] using (even_sqrt_price K 1 x k0 zero_le_one xp p)
  have H:=tail x xp
  rw [E] at H
  rw [even_sqrt_price _ _ _ zero_le_one (zero_le_one.trans s) xp,Real.sqrt_one,one_mul]
  calc _ ≤ Z*C*(sqrt K*((1:ℝ)/x)^p):=H
       _ = (Z*(C*sqrt K))*((1:ℝ)/x)^p:=by ring
       _ ≤ _:=mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (one_div_nonneg.mpr xp.le)
         (div_le_div_of_nonneg_right s xp.le) p) (mul_nonneg z0 (mul_nonneg c0 (sqrt_nonneg _)))
#print axioms uniform_shifted_wing_tail
#print axioms uniform_singleton_wing_tail
end KiwiLean.R007.BlockApprox
