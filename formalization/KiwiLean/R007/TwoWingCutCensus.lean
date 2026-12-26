import KiwiLean.R007.PhysicalCutCensus
/-! Full cutoff-free at once: the two actual per-wing packet inputs imply
a rare-scale bound simultaneously at EVERY physical integer comparison.
There is no independence assumption on any of the retained objects. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.BlockApprox
open Finset MeasureTheory Real Set Filter

theorem two_wing_cut_census {Ω:Type*} [MeasurableSpace Ω] (ν:Measure Ω)[IsFiniteMeasure ν]
    {m:ℕ}(hm:0<m)(B:Bool→PacketIndex m→Ω→ℝ)(f:Bool→PacketIndex m→ℕ→Ω→ℝ)
    (r wall Z C S:ℝ)(p:ℕ)(pp:0<p)(br:packetGain<r)(ar:1/Real.sqrt 2<r)(r1:r≤1)(lp:0<wall)
    (z0:0≤Z)(c0:0≤C)(s0:0≤S)
    (path:∀e b,∀ᵐz ∂ν,∀k:ℕ,abs (f e b k z)≤min 1 ((k:ℝ)/packetStart b)*B e b z)
    (cost:∀e b,∀x:ℝ,0<x→ν.real {w|x≤B e b w}≤Z*C*
      Real.sqrt (S*((2*(packetCount b:ℝ))^((1/2:ℝ)-1/192))^(2*p)/x^(2*p))):
    let J:=Nat.log 2 m
    let a:=1/Real.sqrt 2
    let q:=(packetGain/r)^p
    let W:=Real.sqrt (S*packetFactor^(2*p))/wall^p
    ν.real {z|∃k:ℕ,0<k ∧ k≤m ∧
      2*(Real.sqrt 2*wall*r^(packetDepth J (Nat.log 2 k))*(2/(1-a/r)))<
      abs ((∑b:PacketIndex m,f false b k z)-(∑b:PacketIndex m,f true b k z))/Real.sqrt k}
      ≤ 2*(Z*C*W*2/(1-q)):=by
  intro J a q W
  let A:=fun e:Bool=>⋃b:PacketIndex m,{z|physicalCap J b.val wall r<B e b z}
  have bd(e:Bool):ν.real (A e)≤Z*C*W*2/(1-q):=
    physical_packet_exceptional ν hm (B e) r wall Z C S p pp br lp z0 c0 s0 (cost e)
  have aeP:∀ᵐz ∂ν,∀ e b,∀k:ℕ,abs (f e b k z)≤min 1 ((k:ℝ)/packetStart b)*B e b z:=
    ae_all_iff.mpr (fun e=>ae_all_iff.mpr (path e))
  have sub:{z|∃k:ℕ,0<k ∧ k≤m ∧
      2*(Real.sqrt 2*wall*r^(packetDepth J (Nat.log 2 k))*(2/(1-a/r)))<
      abs ((∑b:PacketIndex m,f false b k z)-(∑b:PacketIndex m,f true b k z))/Real.sqrt k}
      ≤ᵐ[ν] A false ∪ A true:=by
    filter_upwards [aeP] with z H
    rintro ⟨k,kp,km,large⟩
    by_contra miss
    have small(e:Bool)(b:PacketIndex m):B e b z≤physicalCap J b.val wall r:=by
      apply le_of_not_gt; intro bad
      have E:z∈A e:=mem_iUnion.mpr ⟨b,bad⟩
      cases e
      · exact miss (Or.inl E)
      · exact miss (Or.inr E)
    have one(e:Bool):abs (∑b:PacketIndex m,f e b k z)/Real.sqrt k≤
      Real.sqrt 2*wall*r^(packetDepth J (Nat.log 2 k))*(2/(1-a/r)):=by
      apply physical_cut_on_good kp km r wall ar r1 lp.le
      intro b
      exact (H e b k).trans (mul_le_mul_of_nonneg_left (small e b) (le_min zero_le_one (by positivity)))
    have T:=div_le_div_of_nonneg_right
      (abs_sub (∑b:PacketIndex m,f false b k z) (∑b:PacketIndex m,f true b k z)) (Real.sqrt_nonneg (k:ℝ))
    rw [add_div] at T
    exact large.not_ge (T.trans ((add_le_add (one false) (one true)).trans_eq (by ring)))
  exact (ENNReal.toReal_mono (measure_ne_top ν _) (measure_mono_ae sub)).trans
    ((measureReal_union_le ..).trans ((add_le_add (bd false) (bd true)).trans_eq (by ring)))
#print axioms two_wing_cut_census
end KiwiLean.R007.BlockApprox
