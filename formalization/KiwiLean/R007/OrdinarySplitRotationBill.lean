import KiwiLean.R007.OrdinaryFreeRotationGrid
import KiwiLean.R007.OrdinaryHybridAmplitude
import KiwiLean.R007.PhysicalPacketLocalLaw
/-! Bind both Gaussian perturbation prices in the permanent four-factor
Gibbs experiment. The auxiliary estimate is paid under the product AFTER
restricting the reference sheet; no independence of either discrete wing
under the retained law is asserted. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.Gaussian
open Set ProbabilityTheory MeasureTheory Filter Real Finset KiwiLean.P4a.Isonormal KiwiLean.R007.BlockApprox
open KiwiLean.R007.Switch.Low
open scoped ENNReal NNReal Topology

theorem retained_reserve_event {Ω Y:Type*}[MeasurableSpace Ω][MeasurableSpace Y]
    (P:Measure Ω)[IsProbabilityMeasure P](V:Measure Y)[IsProbabilityMeasure V](A E:Set Ω):
    ((((P.restrict A).prod P).prod P).prod V).real {z:((Ω×Ω)×Ω)×Y|z.1.1.2∈E}=
      P.real A*P.real E:=by
  change (((((P.restrict A).prod P).prod P).prod V) _).toReal=_
  rw [show {z:((Ω×Ω)×Ω)×Y|z.1.1.2∈E}=((univ×ˢE)×ˢuniv)×ˢuniv by ext; simp]
  simp only [Measure.prod_prod,measure_univ,mul_one,Measure.restrict_apply_univ,ENNReal.toReal_mul,measureReal_def]

theorem retained_two_channel_prices {Ω:Type}[MeasurableSpace Ω]{P:Measure Ω}[IsProbabilityMeasure P]
    {J:Driving→ₗᵢ[ℝ]Lp ℝ 2 P}(law:∀u,HasLaw ⇑(J u) (gaussianReal 0 (‖u‖₊^2)) P)
    {g r:ℝ}(ag:1/sqrt 2≤g)(gr:g<r)(r1:r≤1)(p:ℕ)(pp:0<p):
    ∃C:ℝ,0≤C ∧ ∀{Y:Type}[MeasurableSpace Y](V:Measure Y)[IsProbabilityMeasure V]
      {m:ℕ}(_hm:0<m){M:ℝ}(_mp:0<M)(_hM:(m:ℝ)≤M)(_time:1≤log ((m:ℝ)+1))
      {ι:Type}[Countable ι](t h:ι→ℝ)(_times:∀i,t i∈Set.Icc 0 (log ((m:ℝ)+1)))(_levels:∀i,0≤h i)
      {w:ℝ},0<w→
    let T:=log ((m:ℝ)+1)
    let A:={z:Ω|∀i,J (interior T (t i)) z≤h i}
    let Q:=(((P.restrict A).prod P).prod P).prod V
    let X:=((Ω×Ω)×Ω)×Y
    let own:=fun (k:ℕ)(z:X)=>@packetStep m (fun j=>1+hybridOwnCoeff m M j) (fun i=>J (logCell i) z.1.1.1) k
    let aux:=fun (k:ℕ)(z:X)=>@packetStep m (hybridReserveCoeff m M) (fun i=>J (logCell i) z.1.1.2) k
    let u:=fun (y:ℝ)(z:X)=>J (interior T (log y)) z.1.1.1
    Q.real {z:X|∃k:ℕ,0<k ∧ k≤m+1 ∧ 2*gridCutAllowance m r w k<abs (own k z-sqrt (2*(k:ℝ))*u k z)/sqrt k}+
    Q.real {z:X|∃k:ℕ,0<k ∧ k≤m+1 ∧ 4*gridCutAllowance m r w k<abs (aux k z)/sqrt k}
      ≤P.real A*C/w^p:=by
  obtain ⟨C,c0,S⟩:=logarithmic_thermal_grid_price law ag gr r1 p pp
  obtain ⟨B,b0,H⟩:=unretained_free_rotation_price law ag gr r1 p pp
  refine ⟨C+B,add_nonneg c0 b0,?_⟩
  intro Y _ V _ m hm M mp lim time ι _ t h times levels w wp T A Q X own aux u
  let σ:=fun j=>1+hybridOwnCoeff m M j
  let ψ:=hybridReserveCoeff m M
  let W:=fun (z:Ω)(j:ℕ⊕ℝ)=>J (Sum.elim logCell (interior T) j) z
  let E: Set Ω:={z|∃k:ℕ,0<k ∧ k≤m+1 ∧ 4*gridCutAllowance m r w k<
       abs (@packetStep m ψ (fun i=>J (logCell i) z) k)/sqrt k}
  have O:=S hm time σ (by intro b i hi;simpa only [σ,add_sub_cancel_left] using (hybrid_packet_amplitude hm mp lim b i hi).1)
       t h times levels wp
  have B':=H hm time ψ (fun b i hi=>(hybrid_packet_amplitude hm mp lim b i hi).2) wp
  let proj:=fun z:X=>z.1.1.1
  have pr:MeasurePreserving proj Q (P.restrict A):=measurePreserving_fst.comp (measurePreserving_fst.comp measurePreserving_fst)
  have mW:Measurable W:=Measurable.of_eval (fun _=>eval_meas J _)
  have q:=global_packet_event pr (W ⁻¹' thermalCutBad m r w σ) ((measurable_thermalCutBad m r w σ).preimage mW)
  have q':Q.real {z:X|z.1.1.2∈E}=P.real A*P.real E:=retained_reserve_event P V A E
  exact (add_le_add (q.le.trans O) (q'.le.trans (mul_le_mul_of_nonneg_left B' measureReal_nonneg))).trans_eq (by ring)
#print axioms retained_two_channel_prices
end KiwiLean.R007.Gaussian

