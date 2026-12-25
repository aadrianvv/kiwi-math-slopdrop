import KiwiLean.R007.TwoEndedPacketPrice
/-! An arbitrary number of physical thresholds per dyadic slab, without a
union bound over k. The assumptions on the sum may hold almost surely,
as they actually do for the sampled geometric wings. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.BlockApprox
open Finset Set MeasureTheory Real Filter
open scoped ENNReal

theorem all_cuts_packet_bill {Ω K:Type*} [MeasurableSpace Ω] (ν:Measure Ω)[IsFiniteMeasure ν]
    (J:ℕ)(index:K→ℕ)(hi:∀k,index k≤J)(H:ℕ→Ω→ℝ)(err:K→Ω→ℝ)
    (a r w Z C q:ℝ)(a0:0≤a)(ar:a<r)(r1:r≤1)(wp:0≤w)(z0:0≤Z)(c0:0≤C)(q0:0≤q)(q1:q<1)
    (sum:∀ᵐx ∂ν,∀k,abs (err k x)≤∑s∈range (J+1),a^nestDist s (index k)*H s x)
    (price:∀s≤J,ν.real {x|w*r^packetDepth J s<H s x}≤Z*C*q^packetDepth J s):
    ν.real {x|∃k,w*r^packetDepth J (index k)*(2/(1-a/r))<abs (err k x)}
        ≤ Z*C*2/(1-q):=by
  let E:=fun s=>{x|w*r^packetDepth J s<H s x}
  have inclusion:{x|∃k,w*r^packetDepth J (index k)*(2/(1-a/r))<abs (err k x)}
      ≤ᵐ[ν] ⋃s∈range (J+1), E s:=by
    filter_upwards [sum] with x hx
    rintro ⟨k,large⟩
    by_contra miss
    have small (s:ℕ)(hs:s∈range (J+1)):H s x≤w*r^packetDepth J s:=
      le_of_not_gt (fun z=>miss (mem_iUnion.mpr ⟨s,mem_iUnion.mpr ⟨hs,z⟩⟩))
    apply large.not_ge
    apply (hx k).trans
    calc _≤∑s∈range (J+1),w*(a^nestDist s (index k)*r^packetDepth J s):=by
          apply sum_le_sum;intro s hs
          exact (mul_le_mul_of_nonneg_left (small s hs) (pow_nonneg a0 _)).trans_eq (by ring)
         _ = w*(∑s∈range (J+1),a^nestDist s (index k)*r^packetDepth J s):=(mul_sum ..).symm
         _ ≤ w*(r^packetDepth J (index k)*(2/(1-a/r))):=
          mul_le_mul_of_nonneg_left (packet_depth_convolution a r a0 ar r1 J _ (hi k)) wp
         _ = _ := by ring
  refine (ENNReal.toReal_mono (measure_ne_top ν _) (measure_mono_ae inclusion)).trans
    ((measureReal_biUnion_finset_le _ _).trans ?_)
  calc _≤∑s∈range (J+1),(Z*C)*q^packetDepth J s:=by
          apply sum_le_sum;intro s hs;apply price;have:=mem_range.mp hs;omega
       _ = (Z*C)*(∑s∈range (J+1),q^packetDepth J s):=(mul_sum ..).symm
       _ ≤ (Z*C)*(2/(1-q)):=mul_le_mul_of_nonneg_left (packet_depth_series q q0 q1 J) (mul_nonneg z0 c0)
       _ = _ := by ring

#print axioms all_cuts_packet_bill
end KiwiLean.R007.BlockApprox
