import KiwiLean.R007.RotatedRetainedProjection
import KiwiLean.R007.GibbsDyadicRate
/-! The actual internally rotated whole Gibbs experiment: one reference, one fresh macro channel, and one independent sum sheet.
One sampler is selected before the barrier. Under its ordinary input, forgetting
white noise gives the canonical two-wing Boltzmann partition law for every
integer 1,…,m without exception. Retaining the survival of the very same
white difference sheet still pays the local all-threshold physical errors
at the natural rare scale. No independence of geometric wings after retention. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.BlockApprox
open Set ProbabilityTheory MeasureTheory Filter Real Finset KiwiLean.P4a.Isonormal KiwiLean.R033
open KiwiLean.R007.Gaussian KiwiLean.R007.BlockFourier
open scoped ENNReal NNReal MeasureTheory ProbabilityTheory

theorem original_rotated_gibbs_witness {Ω:Type} [MeasurableSpace Ω]{P:Measure Ω}[IsProbabilityMeasure P]
    (J:Driving→ₗᵢ[ℝ]Lp ℝ 2 P)(law:∀u,HasLaw ⇑(J u) (gaussianReal 0 (‖u‖₊^2)) P):
    ∃C:ℝ,0≤C ∧ ∀{m:ℕ}(hm:0<m){M:ℝ}(mp:0<M)(_lim:(m:ℝ)≤M)(gain:(b:PacketIndex m)→Fin (packetCount b)→ℝ)(_g0:∀b i,0≤gain b i)(_g1:∀b i,gain b i≤1),
    let U:Measure unitInterval:=volume
    let V:=Measure.pi fun _:PacketIndex m=>U.prod U
    let h:=@packetHeat m M
    let cells:=fun (w:Ω)(b:PacketIndex m)(i:Fin (packetCount b))=>J (logDyadicLoad (packetStart b) i.val (h b)) w
    let Ω:= ((Ω×Ω)×Ω)×(PacketIndex m→unitInterval×unitInterval)
    let g:=fun (b:PacketIndex m)(e:Bool)(z:Ω)=>wingSide e (realWingChannels (gain b) ((cells z.1.1.1 b,cells z.1.1.2 b),cells z.1.2 b))
    ∃s:(b:PacketIndex m)→(Fin (packetCount b)→ℝ)→unitInterval→((Fin (packetCount b)→ℕ)×ℝ),
    (∀b,Measurable (Function.uncurry (s b))) ∧
    let v:=fun (b:PacketIndex m)(e:Bool)(z:Ω)=>s b (g b e z) (wingSide e (z.2 b))
    MeasurePreserving
       (fun z:Ω=>(unpackPhysical hm (fun b=>(v b false z).1),unpackPhysical hm (fun b=>(v b true z).1)))
       (((P.prod P).prod P).prod V) (pairLaw (expTilt M mp) m) ∧
    ∀{ι:Type}[Countable ι]{T:ℝ}(t k:ι→ℝ)(_T₁:1≤T)(_Tbig:Real.log ((m:ℝ)+1)≤T)
      (_times:∀i,t i∈Set.Icc 0 T)(_levels:∀i,0≤k i),
      let A:={w|∀i,J (interior T (t i)) w≤k i}
      let Q:=(((P.restrict A).prod P).prod P).prod V
      ∀b:PacketIndex m,∀e:Bool,
        (∀ᵐz ∂Q,∀d:ℕ, abs (∑i∈range (packetCount b),rowWeight d (packetStart b) i*
          observedError (h b) (packetHeat_pos mp b) (v b e z).1 (g b e z) i)
             ≤ min 1 ((d:ℝ)/packetStart b)*(v b e z).2) ∧
        ∀r:ℕ,96≤r→Even r→∀x:ℝ,0<x→Q.real {z|x≤(v b e z).2}≤P.real A*C*
          Real.sqrt (slabC r*((2*(packetCount b:ℝ))^((1/2:ℝ)-1/192))^r/x^r):=by
  obtain ⟨C,c0,packet⟩:=genuine_rotated_wing_packet law
  refine ⟨C,c0,?_⟩
  intro m hm M mp lim gain g0 g1 U V h cells Ω g
  let L:=@packetStart m
  let n:=@packetCount m
  let G:=fun b:PacketIndex m=>normalCells (windowVars (h b) (packetHeat_pos mp b)) (n b)
  let H:=fun b:PacketIndex m=>blockLaw (windowRates (n:=n b) (h b) (packetHeat_pos mp b))
  choose s ms base W using fun b:PacketIndex m=>packet (packet_limits hm b).1
    (packet_limits hm b).2.1 (packet_limits hm b).2.2.1 (h b) (packetHeat_pos mp b)
    (fun _ hi=>packetHeat_le hm mp lim b hi)
  let _ (b:PacketIndex m):IsProbabilityMeasure (G b):=by dsimp only [G,normalCells];infer_instance
  let _ (b:PacketIndex m):IsProbabilityMeasure (H b):=by dsimp only [H,blockLaw];infer_instance
  refine ⟨s,ms,?_⟩
  intro v
  constructor
  · have V₀:=rotated_gibbs_product J law L n h (packetHeat_pos mp) (cellAddress_injective m) gain g0 g1
        (fun b x u=>(s b x u).1) H base
    exact (unpack_to_boltz_pair hm mp).comp V₀
  intro ι _ T t k T₁ Tbig times levels A Q b e
  have P₁:0<(L b):=(packet_limits hm b).1
  have P₂:n b≤L b:=(packet_limits hm b).2.2.1
  have P₃:Real.log ((L b:ℝ)+n b)≤T:=by
    apply le_trans _ Tbig
    apply Real.log_le_log (by positivity)
    exact_mod_cast (packet_limits hm b).2.2.2
  exact realised_rotated_wing_price law P₁ P₂ (h b) (packetHeat_pos mp b) (gain b) t k T₁ P₃
    times levels b e (s b) (ms b) C ((W b (gain b) (g0 b) (g1 b) t k T₁ P₃ times levels).2 e)
#print axioms original_rotated_gibbs_witness
end KiwiLean.R007.BlockApprox
