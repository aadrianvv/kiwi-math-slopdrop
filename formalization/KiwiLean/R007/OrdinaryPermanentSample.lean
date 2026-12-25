import KiwiLean.R007.OrdinaryPhysicalExperiment
/-! Identical explicit random arrays for all the unconditioned, soft-wall
and endpoint claims. In particular later cap tests can still inspect the
fresh first letter and the internally rotated right window. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.BlockApprox
open Set ProbabilityTheory MeasureTheory Filter Real Finset KiwiLean.P4a.Isonormal KiwiLean.R033
open KiwiLean.R007.Gaussian KiwiLean.R007.BlockFourier
open scoped ENNReal NNReal MeasureTheory ProbabilityTheory

abbrev PermanentSample (Ω:Type)(m:ℕ):= ((Ω×Ω)×Ω)×(PacketIndex m→unitInterval×unitInterval)

def permanentUniforms (m:ℕ):Measure (PacketIndex m→unitInterval×unitInterval):=
  Measure.pi fun _:PacketIndex m=>(volume:Measure unitInterval).prod volume
instance permanent_uniform_probability (m:ℕ):IsProbabilityMeasure (permanentUniforms m):=by
  unfold permanentUniforms; infer_instance

def permanentWingInput {Ω:Type}[MeasurableSpace Ω]{P:Measure Ω}(J:Driving→ₗᵢ[ℝ]Lp ℝ 2 P)
    {m:ℕ}(M:ℝ)(e:Bool)(z:PermanentSample Ω m)(b:PacketIndex m):Fin (packetCount b)→ℝ:=
  let w:=fun (ω:Ω)(i:Fin (packetCount b))=>J (logDyadicLoad (packetStart b) i.val (hybridHeat M b)) ω
  wingSide e (realWingChannels (hybridGain b) ((w z.1.1.1,w z.1.1.2),w z.1.2))

def permanentGibbsPair {Ω:Type}[MeasurableSpace Ω]{P:Measure Ω}(J:Driving→ₗᵢ[ℝ]Lp ℝ 2 P)
    {m:ℕ}(hm:0<m){M:ℝ}(mp:0<M)(lim:(m:ℝ)≤M)(z:PermanentSample Ω m):ArrayPair m:=
  let v:=fun (e:Bool)(b:PacketIndex m)=>roundedSeedValues (singletonFree b)
       (packet_limits hm b).2.1 (hybridHeat M b) (hybrid_heat_pos mp b)
       (fun _ hi=>hybrid_heat_cap hm mp lim b hi) (packetHeat M b) (permanentWingInput J M e z b) (wingSide e (z.2 b))
  (unpackPhysical hm (v false),unpackPhysical hm (v true))

theorem permanent_pair_exact {Ω:Type}[MeasurableSpace Ω]{P:Measure Ω}[IsProbabilityMeasure P]
    (J:Driving→ₗᵢ[ℝ]Lp ℝ 2 P)(law:∀u,HasLaw ⇑(J u) (gaussianReal 0 (‖u‖₊^2)) P)
    {m:ℕ}(hm:0<m){M:ℝ}(mp:0<M)(lim:(m:ℝ)≤M):
    MeasurePreserving (permanentGibbsPair J hm mp lim)
      (((P.prod P).prod P).prod (permanentUniforms m)) (pairLaw (expTilt M mp) m):=ordinary_physical_experiment J law hm mp lim

#print axioms permanent_pair_exact
end KiwiLean.R007.BlockApprox

