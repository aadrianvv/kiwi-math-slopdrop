import KiwiLean.R007.OrdinaryJointPacketLaw
import KiwiLean.R007.OrdinaryPhysicalExperiment
import KiwiLean.R007.ExactEndpointSeries
/-! Remove any family of physical packets from the genuine two-wing Gibbs
sampler, after retaining its reference sheet. These are simultaneous
bounds for all early cuts and all late cuts; the constants do not depend
on the selected packets, nor on the Gibbs temperature or barrier. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.BlockApprox
open Set ProbabilityTheory MeasureTheory Filter Real Finset KiwiLean.P4a.Isonormal KiwiLean.R033
open KiwiLean.R007.Gaussian KiwiLean.R007.BlockFourier KiwiLean.R007.BlockFourier.EndpointPacket
open scoped ENNReal NNReal MeasureTheory ProbabilityTheory

theorem physical_family_ends {Ω:Type}[MeasurableSpace Ω]{P:Measure Ω}[IsProbabilityMeasure P]
    {J:Driving→ₗᵢ[ℝ]Lp ℝ 2 P}(law:∀u,HasLaw ⇑(J u) (gaussianReal 0 (‖u‖₊^2)) P):
    ∃C:ℝ≥0∞,C≠⊤ ∧ ∀{m:ℕ}(hm:0<m){M:ℝ}(mp:0<M)(lim:(m:ℝ)≤M)
    {T:ℝ}{ι:Type}[Countable ι](t h:ι→ℝ)(_T1:1≤T)(_Tbig:Real.log ((m:ℝ)+1)≤T)
    (_times:∀i,t i∈Set.Icc 0 T)(_levels:∀i,0≤h i)(s:ℕ)(family:Fin s→PacketIndex m)(y:ℝ),
    let U:Measure unitInterval:=volume
    let V:=Measure.pi fun _:PacketIndex m=>U.prod U
    let A:={z:Ω|∀i,J (interior T (t i)) z≤h i}
    let Q:=(((P.restrict A).prod P).prod P).prod V
    let X:=((Ω×Ω)×Ω)×(PacketIndex m→unitInterval×unitInterval)
    let w:=fun (ω:Ω)(b:PacketIndex m)(i:Fin (packetCount b))=>J (logDyadicLoad (packetStart b) i.val (hybridHeat M b)) ω
    let O:=fun (b:PacketIndex m)(z:X)=>
      let g:=realWingChannels (hybridGain b) ((w z.1.1.1 b,w z.1.1.2 b),w z.1.2 b)
      let f:=roundedSeedValues (singletonFree b) (packet_limits hm b).2.1 (hybridHeat M b) (hybrid_heat_pos mp b)
        (fun _ hi=>hybrid_heat_cap hm mp lim b hi) (packetHeat M b)
      (f g.1 (z.2 b).1,f g.2 (z.2 b).2)
    let H:=fun k z=>∑i:Fin s,rawPart (packetStart (family i)) k (O (family i) z)
    ENNReal.ofReal y*Q {z|∃k:ℕ,0<k ∧ (∀i,k≤packetStart (family i)) ∧ y*k≤|H k z|}≤
        (P A*C)*ENNReal.ofReal (∑i:Fin s,√(6*M^2/(packetStart (family i):ℝ))) ∧
    ENNReal.ofReal y*Q {z|∃k:ℕ,(∀i,packetStart (family i)+packetCount (family i)≤k) ∧ y≤|H k z|}≤
        (P A*C)*ENNReal.ofReal (∑i:Fin s,√(6*M^2*(packetCount (family i):ℝ))):=by
  obtain ⟨C,cfin,B⟩:=true_two_wing_packet_likelihood law
  refine ⟨C,cfin,?_⟩
  intro m hm M mp lim T ι _ t h T1 Tbig times levels s family y U V A Q X w O H
  let L:=@packetStart m
  let n:=@packetCount m
  let hp:=fun b:PacketIndex m=>hybrid_heat_pos mp b
  let cap:=fun (b:PacketIndex m)(i:ℕ)(hi:i<n b)=>hybrid_heat_cap hm mp lim b hi
  let R:=fun b:PacketIndex m=>wing (@temp M (L b) (n b)) (rate_pos mp (packet_limits hm b).1)
  have localLaw (b:PacketIndex m):Measurable (O b) ∧ PacketL2Bill (Q.map (O b)) ((R b).prod (R b)) (P A*C):=by
    let H₀:=normalCells (windowVars (hybridHeat M b) (hp b)) (n b)
    let f:=roundedSeedValues (singletonFree b) (packet_limits hm b).2.1 (hybridHeat M b) (hp b) (cap b) (packetHeat M b)
    let _ : IsProbabilityMeasure H₀:=by dsimp only [H₀,normalCells];infer_instance
    have round:MeasurePreserving (fun z:Fin (n b)→ℝ=>fun i=>rounded (packetHeat M b i.val) (z i))
        (expNoise (n b)) (R b):=
      ⟨Measurable.of_eval (fun i=>(measurable_rounded _).comp (measurable_pi_apply i)),
        joint_rounded_law (fun i:Fin (n b)=>packetHeat M b i.val) (fun i=>packetHeat_pos mp b i.val)⟩
    have bc:MeasurePreserving (Function.uncurry f) (H₀.prod U) (R b):=
      round.comp (seed_values_exp_law (singletonFree b) (packet_limits hm b).2.1 (hybridHeat M b) (hp b) (cap b))
    have fin:log ((L b:ℝ)+n b)≤T:=by
      apply le_trans _ Tbig
      have p:0<(L b:ℝ):=by exact_mod_cast (packet_limits hm b).1
      apply Real.log_le_log (add_pos_of_pos_of_nonneg p (Nat.cast_nonneg _))
      exact_mod_cast (packet_limits hm b).2.2.2
    exact B t h (packet_limits hm b).1 (packet_limits hm b).2.2.1 (hybridHeat M b) (hp b) (hybridGain b)
        (fun i=>(hybrid_gain_bounds hm b i).1) (fun i=>(hybrid_gain_bounds hm b i).2) T1 fin times levels b
        (R b) (Function.uncurry f) bc
  exact aggregate_true_packets Q s (fun i=>n (family i)) (fun i=>L (family i)) mp
    (fun i=>(packet_limits hm (family i)).1) (fun i=>(packet_limits hm (family i)).2.2.1)
    (fun i=>O (family i)) (fun i=>(localLaw (family i)).1) (P A*C) (fun i=>(localLaw (family i)).2) y

#print axioms physical_family_ends
end KiwiLean.R007.BlockApprox
