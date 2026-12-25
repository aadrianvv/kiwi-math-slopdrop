import KiwiLean.R007.FixedSeedRarePacket
import KiwiLean.R007.RotatedRetainedProjection
/-! Global rare price of the very same permanent exponential marks used
by the entrance limit, including an independently rotated Gaussian channel.
The marks are chosen before the wall; only the first actual white sheet
is restricted. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.BlockApprox
open Set ProbabilityTheory MeasureTheory Filter Real Finset KiwiLean.P4a.Isonormal KiwiLean.R033
open KiwiLean.R007.Gaussian KiwiLean.R007.BlockFourier
open scoped ENNReal NNReal MeasureTheory ProbabilityTheory

theorem realised_permanent_marked_packet {Ω:Type}[MeasurableSpace Ω]{P:Measure Ω}
    [IsProbabilityMeasure P]{J:Driving→ₗᵢ[ℝ]Lp ℝ 2 P}
    (law:∀u,HasLaw ⇑(J u) (gaussianReal 0 (‖u‖₊^2)) P):
    ∃C:ℝ,0≤C ∧ ∀{B ι:Type}[Fintype B][Countable ι]{L n:ℕ}(_lp:0<L)(np:0<n)(_nl:n≤L)
    (h:ℕ→ℝ)(hp:∀i,0<h i)(cap:∀i<n,h i≤1)(a:Fin n→ℝ)(_a0:∀i,0≤a i)(_a1:∀i,a i≤1)
    {T:ℝ}(t k:ι→ℝ)(_T₁:1≤T)(_finish:Real.log ((L:ℝ)+n)≤T)
    (_times:∀i,t i∈Set.Icc 0 T)(_levels:∀i,0≤k i)(b:B)(e:Bool),
    let U:Measure unitInterval:=volume
    let A:={z:Ω|∀i,J (interior T (t i)) z≤k i}
    let Q:=(((P.restrict A).prod P).prod P).prod (Measure.pi fun _:B=>U.prod U)
    let cells:=fun (x:Ω)(i:Fin n)=>J (logDyadicLoad L i.val h) x
    let X:=((Ω×Ω)×Ω)×(B→unitInterval×unitInterval)
    let g:=fun z:X=>wingSide e (realWingChannels a ((cells z.1.1.1,cells z.1.1.2),cells z.1.2))
    let out:=fun z:X=>markedSeedCertificate np h hp cap (g z) (wingSide e (z.2 b))
    (∀ᵐz ∂Q,∀d:ℕ,abs (∑i∈range n,rowWeight d L i*observedError h hp (out z).1 (g z) i)
      ≤min 1 ((d:ℝ)/L)*(out z).2) ∧
    ∀r:ℕ,96≤r→Even r→∀x:ℝ,0<x→Q.real {z|x≤(out z).2}≤
       P.real A*C*Real.sqrt (slabC r*((2*(n:ℝ))^((1/2:ℝ)-1/192))^r/x^r):=by
  obtain ⟨C,c0,S⟩:=fixed_seed_rotated_packet_price law
  refine ⟨C,c0,?_⟩
  intro B ι _ _ L n lp np nl h hp cap a a0 a1 T t k T₁ finish times levels b e U A Q cells X g out
  exact realised_rotated_wing_price law lp nl h hp a t k T₁ finish times levels b e
    (markedSeedCertificate np h hp cap) (marked_seed_certificate_meas np h hp cap) C
    (S lp np nl h hp cap a a0 a1 t k T₁ finish times levels e)

#print axioms realised_permanent_marked_packet
end KiwiLean.R007.BlockApprox
