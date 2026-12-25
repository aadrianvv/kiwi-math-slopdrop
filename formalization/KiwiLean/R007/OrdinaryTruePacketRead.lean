import KiwiLean.R007.OrdinaryFrozenGlobalRead
import KiwiLean.R007.OrdinaryPhysicalExperiment
/-! All physical original-temperature counts on the canonical rotated
and permanently marked experiment are within the correct deterministic
rounding allowance of the artificial-temperature certificate. This is
true after retention and simultaneously at all integer cuts. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.BlockApprox
open Set ProbabilityTheory MeasureTheory Filter Real Finset KiwiLean.P4a.Isonormal KiwiLean.R033
open KiwiLean.R007.Gaussian KiwiLean.R007.BlockFourier
open scoped ENNReal NNReal MeasureTheory ProbabilityTheory

theorem realised_original_heat_budget {Ω ι:Type}[MeasurableSpace Ω]{P:Measure Ω}
    [IsProbabilityMeasure P][Countable ι]{J:Driving→ₗᵢ[ℝ]Lp ℝ 2 P}
    (law:∀u,HasLaw ⇑(J u) (gaussianReal 0 (‖u‖₊^2)) P)
    {m:ℕ}(hm:0<m){M:ℝ}(mp:0<M)(lim:(m:ℝ)≤M)(b:PacketIndex m)(e:Bool)
    {T:ℝ}(t k:ι→ℝ)(T1:1≤T)(finish:log ((m:ℝ)+1)≤T)
    (times:∀i,t i∈Set.Icc 0 T)(levels:∀i,0≤k i):
    let U:Measure unitInterval:=volume
    let A:={z:Ω|∀i,J (interior T (t i)) z≤k i}
    let Q:=(((P.restrict A).prod P).prod P).prod (Measure.pi fun _:PacketIndex m=>U.prod U)
    let X:=((Ω×Ω)×Ω)×(PacketIndex m→unitInterval×unitInterval)
    let L:=packetStart b
    let n:=packetCount b
    let h:=hybridHeat M b
    let w:=fun (z:Ω)(i:Fin n)=>J (logDyadicLoad L i.val h) z
    let g:=fun z:X=>wingSide e (realWingChannels (hybridGain b) ((w z.1.1.1,w z.1.1.2),w z.1.2))
    let x:=fun z:X=>seedValues (singletonFree b) n (packet_limits hm b).2.1 h (hybrid_heat_pos mp b)
      (fun _ hi=>hybrid_heat_cap hm mp lim b hi) (g z) (wingSide e (z.2 b))
    let read:=fun (a:ℕ→ℝ)(ap:∀i,0<a i)(d:ℕ)(z:X)=>∑i∈range n,rowWeight d L i*
      observedError a ap (fun i=>rounded (a i.val) (x z i)) (g z) i
    ∀ᵐz ∂Q,∀d:ℕ,abs (read (packetHeat M b) (packetHeat_pos mp b) d z)≤
      abs (read h (hybrid_heat_pos mp b) d z)+min 1 ((d:ℝ)/L)*3:=by
  intro U A Q X L n h w g x read
  by_cases stable:stablePacket b
  · have Lp:0<L:=(packet_limits hm b).1
    have nl:n≤L:=(packet_limits hm b).2.2.1
    have pL:0<(L:ℝ):=by exact_mod_cast Lp
    have sz:(L:ℝ)^2≤M:=(show (L:ℝ)^2≤m by exact_mod_cast stable).trans lim
    have F:log ((L:ℝ)+n)≤T:=le_trans (log_le_log (by positivity)
      (by exact_mod_cast (packet_limits hm b).2.2.2)) finish
    have R:=realised_frozen_cut_read law Lp (packet_limits hm b).2.1 nl b e (singletonFree b)
      t k T1 F times levels
    filter_upwards [R] with z hz d
    have H:=hz M mp sz d (g z)
    have sh:hybridHeat M b=(fun _:ℕ=>1/(packetStart b:ℝ)):=by
      funext i; exact ite_eq_left stable
    have sg:hybridGain b=(fun _:Fin (packetCount b)=>0):=by
      funext i; exact ite_eq_left stable
    have pa:packetHeat M b=(fun i:ℕ=>((packetStart b:ℝ)+i)/M):=by
      funext i;unfold packetHeat;rw [Nat.cast_add]
    simpa [read,x,g,w,h,L,n,sh,sg,pa] using H
  · filter_upwards [] with z d
    have H:0≤min 1 ((d:ℝ)/L)*3:=mul_nonneg (le_min zero_le_one (by positivity)) (by norm_num)
    have sh:hybridHeat M b=packetHeat M b:=by
      funext i; exact ite_eq_right stable
    simpa only [h,sh] using
      (le_add_of_nonneg_right H:abs (read (packetHeat M b) (packetHeat_pos mp b) d z)≤_)
#print axioms realised_original_heat_budget
end KiwiLean.R007.BlockApprox
