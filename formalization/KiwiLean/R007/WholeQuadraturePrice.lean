import KiwiLean.R007.LastPhysicalGridBill
import KiwiLean.R007.RetainedQuadratureBill
/-! Genuine physical white-noise quadrature against the full rare event,
at all integer cuts including the virtual right endpoint. The literal
number of cuts and the dyadic phase do not enter the bound. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.Gaussian
open Set ProbabilityTheory MeasureTheory Filter Real Finset KiwiLean.P4a.Isonormal KiwiLean.R007.BlockApprox KiwiLean.R007.BlockFourier
open scoped ENNReal NNReal Topology

def cellQuadError {Ω:Type}[MeasurableSpace Ω]{P:Measure Ω}(I:Driving→ₗᵢ[ℝ]Lp ℝ 2 P)
    {m:ℕ}(hm:0<m)(b:PacketIndex m)(k:ℕ)(z:Ω):ℝ:=
  ∑i:Fin (packetCount b),(rowWeight k (packetStart b) i.val*I (unitCellLoad (packetStart b+i.val)) z-
     I (trueCappedCell k (packetStart b+i.val) (by have p:=(packet_limits hm b).1;omega)) z)

theorem whole_thermal_quadrature_price {Ω:Type}[MeasurableSpace Ω]{P:Measure Ω}[IsProbabilityMeasure P]
    {I:Driving→ₗᵢ[ℝ]Lp ℝ 2 P}(law:∀u,HasLaw ⇑(I u) (gaussianReal 0 (‖u‖₊^2)) P)
    {g r:ℝ}(ag:1/sqrt 2≤g)(gr:g<r)(r1:r≤1)(p:ℕ)(pp:0<p):
    ∃C:ℝ,0≤C ∧ ∀{m:ℕ}(hm:0<m)(_T₁:1≤log ((m:ℝ)+1)){ι:Type}[Countable ι]
      (t h:ι→ℝ)(_times:∀i,t i∈Icc 0 (log ((m:ℝ)+1)))(_levels:∀i,0≤h i){w:ℝ},0<w→
    let J:=Nat.log 2 m
    let A:={z|∀i,I (physicalLoad (log ((m:ℝ)+1)) (t i)) z≤h i}
    (P.restrict A).real {z|∃k:ℕ,0<k ∧ k≤m+1 ∧ sqrt 2*w*r^(packetDepth J (Nat.log 2 (min k m)))*
       (2/(1-(1/sqrt 2)/r))<abs (∑b:PacketIndex m,cellQuadError I hm b k z)/sqrt k}≤
       P.real A*C/w^p:=by
  obtain ⟨C,c0,S⟩:=retained_quadrature_packet law
  let V:ℝ:=(2:ℝ)^(2*p)*normalMoment (2*p)
  have vn:0≤V:=by
    apply mul_nonneg (by positivity)
    apply integral_nonneg;intro x;positivity
  have g0:0≤g:=(by positivity:0≤1/sqrt (2:ℝ)).trans ag
  have rp:0<r:=(g0.trans_lt gr)
  have q1:(g/r)^p<1:=pow_lt_one₀ (div_nonneg g0 rp.le) ((div_lt_one rp).mpr gr) pp.ne'
  refine ⟨C*sqrt V*2/(1-(g/r)^p),by positivity,?_⟩
  intro m hm T₁ ι _ t h times levels w wp J A
  let E:=fun (b:PacketIndex m)(z:Ω)=>(2*(packetStart b:ℝ))*∑i:Fin (packetCount b),
     |I (quLoad (packetStart b+i.val) (by have k:=(packet_limits hm b).1;omega)) z|
  have H (b:PacketIndex m):=
    let P₀:=packet_limits hm b
    S t h P₀.1 P₀.2.1 P₀.2.2.1 T₁ (log_le_log (add_pos_of_pos_of_nonneg (by exact_mod_cast P₀.1) (Nat.cast_nonneg _))
      (by exact_mod_cast P₀.2.2.2 : (packetStart b:ℝ)+packetCount b≤(m:ℝ)+1)) times levels
  have path(b:PacketIndex m):∀ᵐz ∂P.restrict A,∀k,abs (cellQuadError I hm b k z)≤
    min 1 ((k:ℝ)/packetStart b)*E b z:=(H b).1
  have bill(b:PacketIndex m){x:ℝ}(xp:0<x):(P.restrict A).real {z|x≤E b z}≤P.real A*C*
      sqrt (V*(gaussianPacketScale J b.val g)^(2*p)/x^(2*p)):=by
    refine ((H b).2 (2*p) xp).trans (mul_le_mul_of_nonneg_left (sqrt_le_sqrt ?_) (mul_nonneg measureReal_nonneg c0))
    apply div_le_div_of_nonneg_right _ (pow_nonneg xp.le _)
    change V≤V*(gaussianPacketScale J b.val g)^(2*p)
    exact le_mul_of_one_le_right vn (one_le_pow₀ (one_le_gaussianPacketScale ag (gr.le.trans r1)))
  exact (gaussian_whole_packet_bill _ hm E (cellQuadError I hm) g0 gr (ag.trans_lt gr) r1 wp pp
     measureReal_nonneg c0 vn path bill).trans_eq (by ring)
#print axioms whole_thermal_quadrature_price
end KiwiLean.R007.Gaussian
