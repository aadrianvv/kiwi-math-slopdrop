import KiwiLean.R007.FixedSeedGibbsSampler
import KiwiLean.R007.GibbsDyadicRate
/-! One physical experiment for every endpoint test: full early dyadic packets
are sampled with permanent exponential marks at a fixed temperature, the
first mark is fresh, while on late packets we rotate the difference input
inside the genuine sampler. No perturbation is added after sampling.
Rounding is always at the original temperature i/M. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.BlockApprox
open Set ProbabilityTheory MeasureTheory Filter Real Finset KiwiLean.R033 KiwiLean.P4a.Isonormal
open KiwiLean.R007.Gaussian KiwiLean.R007.BlockFourier
open scoped ENNReal NNReal MeasureTheory ProbabilityTheory

def stablePacket {m:ℕ}(b:PacketIndex m):Prop:=(packetStart b)^2≤m
instance {m:ℕ}(b:PacketIndex m):Decidable (stablePacket b):=Nat.decLe _ _
def hybridHeat {m:ℕ}(M:ℝ)(b:PacketIndex m)(i:ℕ):ℝ:=
  if stablePacket b then 1/(packetStart b:ℝ) else packetHeat M b i
def hybridGain {m:ℕ}(b:PacketIndex m)(i:Fin (packetCount b)):ℝ:=
  if stablePacket b then 0 else ((packetStart b:ℝ)+i.val)/((m:ℝ)+1)
def singletonFree {m:ℕ}(b:PacketIndex m):Bool:=decide (packetStart b=1)

theorem stable_packet_is_full {m:ℕ}(b:PacketIndex m)(s:stablePacket b):packetCount b=packetStart b:=by
  let L:=packetStart b
  have lp:0<L:=by dsimp only [L,packetStart];positivity
  have B:L^2≤m:=s
  have h:2*L≤L^2+1:=by
    by_cases q:L=1
    · simp [q]
    · have h₂:2≤L:=by omega
      have h₃:=Nat.mul_le_mul_right L h₂
      simpa only [sq] using Nat.le_succ_of_le h₃
  change min L (m+1-L)=L
  exact min_eq_left (by omega)

theorem hybrid_heat_pos {m:ℕ}{M:ℝ}(mp:0<M)(b:PacketIndex m)(i:ℕ):0<hybridHeat M b i:=by
  unfold hybridHeat
  split
  · have l:0<packetStart b:=by unfold packetStart;positivity
    positivity
  · exact packetHeat_pos mp b i

theorem hybrid_heat_cap {m:ℕ}(hm:0<m){M:ℝ}(mp:0<M)(mM:(m:ℝ)≤M)(b:PacketIndex m){i:ℕ}
    (hi:i<packetCount b):hybridHeat M b i≤1:=by
  unfold hybridHeat
  split
  · have l:1≤packetStart b:=by have pos:0<packetStart b:=by unfold packetStart;positivity
                                omega
    exact (one_div_le_one_div_of_le zero_lt_one (show 1≤(packetStart b:ℝ) by exact_mod_cast l)).trans_eq (by norm_num)
  · exact packetHeat_le hm mp mM b hi

theorem hybrid_gain_bounds {m:ℕ}(hm:0<m)(b:PacketIndex m)(i:Fin (packetCount b)):
    0≤hybridGain b i ∧ hybridGain b i≤1:=by
  unfold hybridGain
  split
  · exact ⟨le_rfl,zero_le_one⟩
  · have h:=((cellAddress_range hm (cellAddress ⟨b,i⟩)).mp ⟨⟨b,i⟩,rfl⟩).2
    change packetStart b+i.val≤m at h
    exact ⟨by positivity,(div_le_one (by positivity)).mpr
      (by exact_mod_cast (show packetStart b+i.val≤m+1 by omega))⟩

theorem ordinary_physical_experiment {Ω:Type}[MeasurableSpace Ω]{P:Measure Ω}[IsProbabilityMeasure P]
    (J:Driving→ₗᵢ[ℝ]Lp ℝ 2 P)(law:∀u,HasLaw ⇑(J u) (gaussianReal 0 (‖u‖₊^2)) P)
    {m:ℕ}(hm:0<m){M:ℝ}(mp:0<M)(mM:(m:ℝ)≤M):
    let U:Measure unitInterval:=volume
    let V:=Measure.pi fun _:PacketIndex m=>U.prod U
    let zType:=((Ω×Ω)×Ω)×(PacketIndex m→unitInterval×unitInterval)
    let w:=fun (ω:Ω)(b:PacketIndex m)(i:Fin (packetCount b))=>
      J (logDyadicLoad (packetStart b) i.val (hybridHeat M b)) ω
    let A:=fun (z:zType)(e:Bool)(b:PacketIndex m)=>
      let g:=realWingChannels (hybridGain b) ((w z.1.1.1 b,w z.1.1.2 b),w z.1.2 b)
      roundedSeedValues (singletonFree b) (packet_limits hm b).2.1 (hybridHeat M b) (hybrid_heat_pos mp b)
        (fun _ hi=>hybrid_heat_cap hm mp mM b hi) (packetHeat M b) (wingSide e g) (wingSide e (z.2 b))
    MeasurePreserving (fun z:zType=>(unpackPhysical hm (A z false),unpackPhysical hm (A z true)))
      (((P.prod P).prod P).prod V) (pairLaw (expTilt M mp) m):=by
  intro U V zType w A
  have B:=rotated_true_from_fixed_seed J law (@packetStart m) (@packetCount m)
    (fun b=>(packet_limits hm b).2.1) (hybridHeat M) (hybrid_heat_pos mp)
    (fun b _ hi=>hybrid_heat_cap hm mp mM b hi) (packetHeat M) (packetHeat_pos mp) singletonFree
    (cellAddress_injective m) hybridGain (fun b i=>(hybrid_gain_bounds hm b i).1)
    (fun b i=>(hybrid_gain_bounds hm b i).2)
  exact (unpack_to_boltz_pair hm mp).comp B

#print axioms stable_packet_is_full
#print axioms ordinary_physical_experiment
end KiwiLean.R007.BlockApprox
