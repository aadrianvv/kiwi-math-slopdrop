import KiwiLean.R007.TwoEndedPacketPrice
/-! An actual constant rounding cost on each retained packet is harmless
on that packet's natural relative probability scale, even at very small
thresholds. No control of the globally unconditioned error is used. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.BlockApprox
open Set MeasureTheory Filter Real
theorem even_sqrt_price (S A x:ℝ)(s:0≤S)(a:0≤A)(xp:0<x)(p:ℕ):
    sqrt (S*A^(2*p)/x^(2*p))=sqrt S*(A/x)^p:=by
  have E:=relaxed_packet_sqrt S A 1 x s a zero_lt_one xp p 1
  calc _=(sqrt S/x^p)*A^p:=by simpa only [pow_one,one_pow,mul_one,div_one] using E
       _=_:=by rw [div_pow];ring

theorem bounded_packet_penalty {Ω:Type*}[MeasurableSpace Ω](ν:Measure Ω)[IsFiniteMeasure ν]
    (B:Ω→ℝ)(Z C K A u:ℝ)(p:ℕ)(z0:0≤Z)(c0:0≤C)(k0:0≤K)(big:1≤A)(u0:0≤u)
    (mass:ν.real univ≤Z)(tail:∀x:ℝ,0<x→ν.real {w|x≤B w}≤Z*C*K*(A/x)^p):
    ∀ x:ℝ,0<x→ν.real {w|x≤B w+u}≤Z*((2*u)^p+C*K*2^p)*(A/x)^p:=by
  intro x xp
  have Az:0≤A:=zero_le_one.trans big
  have Co:0≤C*K:=mul_nonneg c0 k0
  have z':0≤Z*(A/x)^p:=mul_nonneg z0 (pow_nonneg (div_nonneg Az xp.le) _)
  by_cases small:x≤2*u
  · have one:1≤(2*u)*(A/x):=by
      rw [←mul_div_assoc];apply (one_le_div xp).mpr
      exact small.trans ((le_of_eq (mul_one (2*u)).symm).trans
        (mul_le_mul_of_nonneg_left big (mul_nonneg (by norm_num) u0)))
    have y:=one_le_pow₀ (n:=p) one
    rw [mul_pow] at y
    have H:=measureReal_mono (subset_univ {w|x≤B w+u}) (measure_ne_top ν univ)
    exact (H.trans mass).trans ((le_of_eq (mul_one Z).symm).trans
      ((mul_le_mul_of_nonneg_left y z0).trans (by
        nlinarith only [mul_nonneg z' (mul_nonneg Co (pow_nonneg (by norm_num:0≤(2:ℝ)) p))])))
  · have subset:{w|x≤B w+u}⊆{w|x/2≤B w}:=by
      intro w hw;change x≤B w+u at hw;change x/2≤B w
      linarith only [hw,lt_of_not_ge small]
    have H:=tail (x/2) (half_pos xp)
    have E:A/(x/2)=2*(A/x):=by ring
    rw [E,mul_pow] at H
    exact (measureReal_mono subset (measure_ne_top ν _)).trans (H.trans (by
      nlinarith only [mul_nonneg z' (pow_nonneg (mul_nonneg (by norm_num:0≤(2:ℝ)) u0) p)]))
#print axioms bounded_packet_penalty
end KiwiLean.R007.BlockApprox
