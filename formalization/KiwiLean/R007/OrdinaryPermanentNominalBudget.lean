import KiwiLean.R007.OrdinaryPermanentPacketPrice
import KiwiLean.R007.OrdinaryUnifiedWingPrice
/-! Genuine deterministic rounding penalties at all early dyadic levels are
summable on the rare-event scale. This version exposes exactly the single
distributional certificate used by the all-cuts census. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.BlockApprox
open Set ProbabilityTheory MeasureTheory Filter Real Finset KiwiLean.P4a.Isonormal KiwiLean.R033
open KiwiLean.R007.Gaussian KiwiLean.R007.BlockFourier
open scoped ENNReal NNReal MeasureTheory ProbabilityTheory

theorem permanent_nominal_packet_budget {Ω:Type}[MeasurableSpace Ω]{P:Measure Ω}
    [IsProbabilityMeasure P]{J:Driving→ₗᵢ[ℝ]Lp ℝ 2 P}
    (law:∀u,HasLaw ⇑(J u) (gaussianReal 0 (‖u‖₊^2)) P)(p:ℕ)(p48:48≤p):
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
    ∀x:ℝ,0<x→Q.real {z|x≤(out z).2+3}≤
       P.real A*C*Real.sqrt (1*(physicalPacketScale n)^(2*p)/x^(2*p)):=by
  obtain ⟨C,c0,S⟩:=realised_permanent_marked_packet law
  refine ⟨(6:ℝ)^p+C*Real.sqrt (slabC (2*p))*2^p,by positivity,?_⟩
  intro B ι _ _ L n lp np nl h hp cap a a0 a1 T t k T₁ finish times levels b e U A Q cells X g out
  have H:=S lp np nl h hp cap a a0 a1 t k T₁ finish times levels b e
  have pr:MeasurePreserving (fun z:X=>z.1.1.1) Q (P.restrict A):=
    measurePreserving_fst.comp (measurePreserving_fst.comp measurePreserving_fst)
  have mass:Q.real univ=P.real A:=by
    simpa only [Set.preimage_univ,Measure.real,Measure.restrict_apply_univ] using
      (global_packet_event pr Set.univ MeasurableSet.univ)
  refine ⟨H.1,uniform_shifted_wing_tail Q (fun z=>(out z).2) np measureReal_nonneg c0 mass.le ?_⟩
  intro x xp
  exact H.2 (2*p) (by omega) (even_two_mul p) x xp
#print axioms permanent_nominal_packet_budget
end KiwiLean.R007.BlockApprox
