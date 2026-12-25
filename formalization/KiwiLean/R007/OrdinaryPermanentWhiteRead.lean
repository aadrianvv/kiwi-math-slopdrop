import KiwiLean.R007.OrdinaryHybridAmplitude
import KiwiLean.R007.DecodedStepIdentity
import KiwiLean.R007.PhysicalIntegerPrice
/-! Read back the genuine Gaussian input to the permanent dyadic Gibbs sampler.
This identity holds simultaneously for the two actual white sheets and every
threshold, before treating the separate retained or unretained error prices. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.BlockApprox
open Set ProbabilityTheory MeasureTheory Filter Real Finset KiwiLean.P4a.Isonormal KiwiLean.R033
open KiwiLean.R007.Gaussian KiwiLean.R007.BlockFourier KiwiLean.R007.Switch.Low
open scoped ENNReal NNReal MeasureTheory ProbabilityTheory

theorem permanent_cells_ae {Ω:Type}[MeasurableSpace Ω]{P:Measure Ω}
    (J:Driving→ₗᵢ[ℝ]Lp ℝ 2 P)(m:ℕ)(M:ℝ):
    ∀ᵐz ∂P,∀(b:PacketIndex m)(i:Fin (packetCount b)),
      J (logDyadicLoad (packetStart b) i.val (hybridHeat M b)) z=
       cellSD (hybridHeat M b i.val)*J (logCell (packetStart b+i.val)) z:=by
  apply ae_all_iff.mpr;intro b;apply ae_all_iff.mpr;intro i
  simp only [logDyadicLoad,map_smul]
  exact Lp.coeFn_smul _ _

theorem permanent_white_gap {Ω:Type}[MeasurableSpace Ω]{P:Measure Ω}
    (J:Driving→ₗᵢ[ℝ]Lp ℝ 2 P){m:ℕ}(hm:0<m)(M:ℝ)(A:Set Ω){Y:Type}[MeasurableSpace Y]
    (V:Measure Y)[IsProbabilityMeasure V][IsProbabilityMeasure P]:
    let Q:=(((P.restrict A).prod P).prod P).prod V
    let X:=((Ω×Ω)×Ω)×Y
    let W:=fun (z:Ω)(b:PacketIndex m)(i:Fin (packetCount b))=>
      J (logDyadicLoad (packetStart b) i.val (hybridHeat M b)) z
    let g:=fun (e:Bool)(z:X)=>unpackPhysical hm (fun b=>wingSide e (realWingChannels (hybridGain b)
        ((W z.1.1.1 b,W z.1.1.2 b),W z.1.2 b)))
    let own:=fun (k:ℕ)(z:X)=>@packetStep m (fun j=>1+hybridOwnCoeff m M j) (fun i=>J (logCell i) z.1.1.1) k
    let aux:=fun (k:ℕ)(z:X)=>@packetStep m (hybridReserveCoeff m M) (fun i=>J (logCell i) z.1.1.2) k
    ∀ᵐz ∂Q,∀k,whiteGap (g false z) (g true z) k=sqrt 2*(own k z+aux k z):=by
  intro Q X W g own aux
  let L:=fun z:X=>z.1.1
  have lawL:MeasurePreserving L Q ((P.restrict A).prod P):=measurePreserving_fst.comp measurePreserving_fst
  have B:=permanent_cells_ae J m M
  have E:∀ᵐp ∂((P.restrict A).prod P),
      (∀(b:PacketIndex m)(i:Fin (packetCount b)),W p.1 b i=cellSD (hybridHeat M b i.val)*J (logCell (packetStart b+i.val)) p.1) ∧
      (∀(b:PacketIndex m)(i:Fin (packetCount b)),W p.2 b i=cellSD (hybridHeat M b i.val)*J (logCell (packetStart b+i.val)) p.2):=by
    exact (Measure.quasiMeasurePreserving_fst.ae (ae_restrict_of_ae B)).and (Measure.quasiMeasurePreserving_snd.ae B)
  filter_upwards [lawL.quasiMeasurePreserving.ae E] with z eq k
  let v:=fun (b:PacketIndex m)(i:Fin (packetCount b))=>
       keepGain (hybridGain b i)*W z.1.1.1 b i+hybridGain b i*W z.1.1.2 b i
  change whiteGap (unpackPhysical hm (fun b=>wingSide false (mixedPair (v b,W z.1.2 b))))
      (unpackPhysical hm (fun b=>wingSide true (mixedPair (v b,W z.1.2 b)))) k=_
  rw [unpacked_exact_difference hm v (W z.1.2)]
  congr 1
  dsimp only [own,aux,packetStep]
  rw [←sum_add_distrib]
  apply sum_congr rfl;intro b _
  rw [←sum_add_distrib]
  apply sum_congr rfl;intro i _
  have addr:=physical_hybrid_coincide M b i
  dsimp only [v,hybridOwnCoeff,hybridReserveCoeff]
  rw [show W z.1.1.1 b i=_ from eq.1 b i,show W z.1.1.2 b i=_ from eq.2 b i,addr.1,addr.2]
  ring

#print axioms permanent_white_gap
end KiwiLean.R007.BlockApprox
