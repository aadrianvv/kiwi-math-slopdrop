import KiwiLean.R007.TwoSidedPhysicalScales
/-! Global physical block error, with the *last artificial endpoint*
k=m+1 included. Physical Gaussian integrals there are not set equal
to those at m. Only the envelope weights plateau, since every original
cell index is ≤m. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.BlockApprox
open Finset MeasureTheory Real Set Filter

theorem packet_cut_with_last {m k:ℕ}(hm:0<m)(kp:0<k)(_km:k≤m+1)(r wall:ℝ)
    (ar:1/Real.sqrt 2<r)(r1:r≤1)(wp:0≤wall)(f:PacketIndex m→ℝ)
    (good:∀b,abs (f b)≤min 1 ((k:ℝ)/packetStart b)*physicalCap (Nat.log 2 m) b.val wall r):
    abs (∑b:PacketIndex m,f b)/Real.sqrt k ≤Real.sqrt 2*wall*
      r^(packetDepth (Nat.log 2 m) (Nat.log 2 (min k m)))*(2/(1-(1/Real.sqrt 2)/r)):=by
  by_cases inside:k≤m
  · rw [min_eq_left inside];exact physical_cut_on_good kp inside r wall ar r1 wp f good
  · have mk:m≤k:=le_of_lt (lt_of_not_ge inside)
    rw [min_eq_right mk]
    have bound:∀b,abs (f b)≤min 1 ((m:ℝ)/packetStart b)*physicalCap (Nat.log 2 m) b.val wall r:=by
      intro b
      have L:packetStart b≤m:=Nat.pow_le_of_le_log hm.ne' (Nat.le_of_lt_succ b.isLt)
      have lp:0<((packetStart b:ℕ):ℝ):=by exact_mod_cast (packet_limits hm b).1
      have r₁:1≤(m:ℝ)/packetStart b:=(one_le_div lp).mpr (by exact_mod_cast L)
      have r₂:1≤(k:ℝ)/packetStart b:=(one_le_div lp).mpr (by exact_mod_cast L.trans mk)
      simpa only [min_eq_left r₁,min_eq_left r₂] using good b
    have := physical_cut_on_good hm le_rfl r wall ar r1 wp f bound
    exact (div_le_div_of_nonneg_left (abs_nonneg _) (sqrt_pos.mpr (by exact_mod_cast hm))
      (sqrt_le_sqrt (by exact_mod_cast mk))).trans this

theorem gaussian_whole_packet_bill {Ω:Type*}[MeasurableSpace Ω](ν:Measure Ω)[IsFiniteMeasure ν]
    {m:ℕ}(hm:0<m)(B:PacketIndex m→Ω→ℝ)(f:PacketIndex m→ℕ→Ω→ℝ)
    {g r wall Z C S:ℝ}{p:ℕ}(g0:0≤g)(gr:g<r)(ar:1/sqrt 2<r)(r1:r≤1)(wp:0<wall)
    (pp:0<p)(z0:0≤Z)(c0:0≤C)(s0:0≤S)
    (path:∀b,∀ᵐz ∂ν,∀k:ℕ,abs (f b k z)≤min 1 ((k:ℝ)/packetStart b)*B b z)
    (cost:∀(b:PacketIndex m){x:ℝ},0<x→ν.real {w|x≤B b w}≤Z*C*
      Real.sqrt (S*(gaussianPacketScale (Nat.log 2 m) b.val g)^(2*p)/x^(2*p))):
    let J:=Nat.log 2 m
    ν.real {z|∃k:ℕ,0<k ∧ k≤m+1 ∧ sqrt 2*wall*r^(packetDepth J (Nat.log 2 (min k m)))*
       (2/(1-(1/sqrt 2)/r))<abs (∑b:PacketIndex m,f b k z)/sqrt k}≤
       Z*C*(sqrt S/wall^p)*2/(1-(g/r)^p):=by
  intro J
  let Bad:=⋃b:PacketIndex m,{w|physicalCap J b.val wall r<B b w}
  have sub:{z|∃k:ℕ,0<k ∧ k≤m+1 ∧ sqrt 2*wall*r^(packetDepth J (Nat.log 2 (min k m)))*
       (2/(1-(1/sqrt 2)/r))<abs (∑b:PacketIndex m,f b k z)/sqrt k}≤ᵐ[ν] Bad:=by
    filter_upwards [ae_all_iff.mpr path] with z H
    rintro ⟨k,K,Km,fail⟩
    by_contra miss
    apply fail.not_ge
    apply packet_cut_with_last hm K Km r wall ar r1 wp.le
    intro b
    have cap:B b z≤physicalCap J b.val wall r:=le_of_not_gt (fun Y=>miss (mem_iUnion.mpr ⟨b,Y⟩))
    exact (H b k).trans (mul_le_mul_of_nonneg_left cap (le_min zero_le_one (by positivity)))
  exact (ENNReal.toReal_mono (measure_ne_top ν _) (measure_mono_ae sub)).trans
    (physical_packet_scale_escape ν B g0 gr wp pp z0 c0 s0 cost)
#print axioms gaussian_whole_packet_bill
end KiwiLean.R007.BlockApprox
