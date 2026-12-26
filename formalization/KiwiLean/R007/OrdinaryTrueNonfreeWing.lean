import KiwiLean.R007.OrdinaryPermanentNominalBudget
import KiwiLean.R007.OrdinaryTruePacketRead
/-! Bind the original-temperature block lemma to the same permanent
preselected sampler. The additive price 3 is charged within the
packet-weight factor min(1,k/L), not once for every tested integer. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.BlockApprox
open Set ProbabilityTheory MeasureTheory Filter Real Finset KiwiLean.P4a.Isonormal KiwiLean.R033
open KiwiLean.R007.Gaussian KiwiLean.R007.BlockFourier
open scoped ENNReal NNReal MeasureTheory ProbabilityTheory

theorem permanent_nonfree_true_wing {Ω:Type}[MeasurableSpace Ω]{P:Measure Ω}
    [IsProbabilityMeasure P]{J:Driving→ₗᵢ[ℝ]Lp ℝ 2 P}
    (law:∀u,HasLaw ⇑(J u) (gaussianReal 0 (‖u‖₊^2)) P)(p:ℕ)(p48:48≤p):
    ∃C:ℝ,0≤C ∧ ∀{m:ℕ}(hm:0<m){M:ℝ}(mp:0<M)(lim:(m:ℝ)≤M)(b:PacketIndex m)
    (_nf:singletonFree b=false)(e:Bool){ι:Type}[Countable ι]{T:ℝ}(t k:ι→ℝ)(_T1:1≤T)
    (_finish:log ((m:ℝ)+1)≤T)(_times:∀i,t i∈Set.Icc 0 T)(_levels:∀i,0≤k i),
    let U:Measure unitInterval:=volume
    let A:={z:Ω|∀i,J (interior T (t i)) z≤k i}
    let Q:=(((P.restrict A).prod P).prod P).prod (Measure.pi fun _:PacketIndex m=>U.prod U)
    let X:=((Ω×Ω)×Ω)×(PacketIndex m→unitInterval×unitInterval)
    let L:=packetStart b
    let n:=packetCount b
    let h:=hybridHeat M b
    let a:=packetHeat M b
    let np:0<n:=(packet_limits hm b).2.1
    let hp:=hybrid_heat_pos mp b
    let hc:=fun _ hi=>hybrid_heat_cap hm mp lim b hi
    let w:=fun (z:Ω)(i:Fin n)=>J (logDyadicLoad L i.val h) z
    let g:=fun z:X=>wingSide e (realWingChannels (hybridGain b) ((w z.1.1.1,w z.1.1.2),w z.1.2))
    let θ:=fun z:X=>wingSide e (z.2 b)
    let x:=fun z:X=>seedValues (singletonFree b) n np h hp hc (g z) (θ z)
    let err:=fun d (z:X)=>∑i∈range n,rowWeight d L i*
       observedError a (packetHeat_pos mp b) (fun i=>rounded (a i.val) (x z i)) (g z) i
    let H:=fun z:X=>(markedSeedCertificate np h hp hc (g z) (θ z)).2+3
    (∀ᵐz ∂Q,∀d:ℕ,abs (err d z)≤min 1 ((d:ℝ)/L)*H z) ∧
    ∀y:ℝ,0<y→Q.real {z|y≤H z}≤P.real A*C*sqrt (1*(physicalPacketScale n)^(2*p)/y^(2*p)):=by
  obtain ⟨C,c0,S⟩:=permanent_nominal_packet_budget law p p48
  refine ⟨C,c0,?_⟩
  intro m hm M mp lim b nf e ι _ T t k T1 finish times levels U A Q X L n h a np hp hc w g θ x err H
  have lp:0<L:=(packet_limits hm b).1
  have nl:n≤L:=(packet_limits hm b).2.2.1
  have packetEnd:log ((L:ℝ)+n)≤T:=le_trans (log_le_log (by positivity)
    (by exact_mod_cast (packet_limits hm b).2.2.2)) finish
  have cert:=S lp np nl h hp hc (hybridGain b) (fun i=>(hybrid_gain_bounds hm b i).1)
    (fun i=>(hybrid_gain_bounds hm b i).2) t k T1 packetEnd times levels b e
  have physical:=realised_original_heat_budget law hm mp lim b e t k T1 finish times levels
  refine ⟨?_,cert.2⟩
  filter_upwards [physical,cert.1] with z h₁ h₂ d
  let v:=markedSeedCertificate np h hp hc (g z) (θ z)
  have ex:(fun i:Fin n=>rounded (h i.val) (x z i))=v.1:=by
    simp only [x,nf,seedValues,Bool.false_eq_true,ite_false,v,markedSeedCertificate]
  let nominal:=∑i∈range n,rowWeight d L i*observedError h hp v.1 (g z) i
  have transfer:=h₁ d
  change abs (err d z)≤
    abs (∑i∈range n,rowWeight d L i*observedError h hp (fun i=>rounded (h i.val) (x z i)) (g z) i)+_ at transfer
  rw [ex] at transfer
  have paid:|nominal|≤min 1 ((d:ℝ)/L)*v.2:=h₂ d
  change |err d z|≤min 1 ((d:ℝ)/L)*(v.2+3)
  rw [mul_add]
  exact transfer.trans (add_le_add paid le_rfl)

#print axioms permanent_nonfree_true_wing
end KiwiLean.R007.BlockApprox
