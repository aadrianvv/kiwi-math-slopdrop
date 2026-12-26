import KiwiLean.R007.OrdinaryPermanentAllBudgets
import KiwiLean.R007.CanonicalGibbsCutCensus
import KiwiLean.R007.OrdinaryPhysicalJointBill
/-! Honest all-cut census for the single permanent, internally rotated
two-wing experiment, including its genuine fresh first geometric.
The probability restriction is on the original sheet only. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.BlockApprox
open Set ProbabilityTheory MeasureTheory Filter Real Finset KiwiLean.P4a.Isonormal KiwiLean.R033
open KiwiLean.R007.Gaussian KiwiLean.R007.BlockFourier KiwiLean.R007.Switch.Low
open scoped ENNReal NNReal MeasureTheory ProbabilityTheory

theorem permanent_physical_cut_census {Ω:Type}[MeasurableSpace Ω]{P:Measure Ω}
    [IsProbabilityMeasure P](J:Driving→ₗᵢ[ℝ]Lp ℝ 2 P)
    (law:∀u,HasLaw ⇑(J u) (gaussianReal 0 (‖u‖₊^2)) P)(p:ℕ)(p48:48≤p):
    ∃C:ℝ,0≤C ∧ ∀{m:ℕ}(hm:0<m){M:ℝ}(mp:0<M)(lim:(m:ℝ)≤M){ι:Type}[Countable ι]
    {T:ℝ}(t k:ι→ℝ)(_T1:1≤T)(_finish:log ((m:ℝ)+1)≤T)(_times:∀i,t i∈Set.Icc 0 T)(_levels:∀i,0≤k i),
    let U:Measure unitInterval:=volume
    let V:=Measure.pi fun _:PacketIndex m=>U.prod U
    let A:={z:Ω|∀i,J (interior T (t i)) z≤k i}
    let Q:=(((P.restrict A).prod P).prod P).prod V
    let X:=((Ω×Ω)×Ω)×(PacketIndex m→unitInterval×unitInterval)
    let w:=fun (z:Ω)(b:PacketIndex m)(i:Fin (packetCount b))=>J (logDyadicLoad (packetStart b) i.val (hybridHeat M b)) z
    let g:=fun (e:Bool)(z:X)(b:PacketIndex m)=>wingSide e (realWingChannels (hybridGain b)
        ((w z.1.1.1 b,w z.1.1.2 b),w z.1.2 b))
    let v:=fun (e:Bool)(z:X)(b:PacketIndex m)=>roundedSeedValues (singletonFree b)
      (packet_limits hm b).2.1 (hybridHeat M b) (hybrid_heat_pos mp b)
      (fun _ hi=>hybrid_heat_cap hm mp lim b hi) (packetHeat M b) (g e z b) (wingSide e (z.2 b))
    let F:=fun z:X=>(unpackPhysical hm (v false z),unpackPhysical hm (v true z))
    MeasurePreserving F (((P.prod P).prod P).prod V) (pairLaw (expTilt M mp) m) ∧
    ∀ {r u : ℝ}, packetGain < r → 1/sqrt 2 < r → r ≤ 1 → 0 < u →
    Q.real {z|∃l:ℕ,0<l ∧ l≤m ∧ 2*gridCutAllowance m r u l<
      abs (lowGap M (F z) l-whiteGap (unpackPhysical hm (g false z)) (unpackPhysical hm (g true z)) l)/sqrt l}≤
      2*(P.real A*C*(sqrt (1*packetFactor^(2*p))/u^p)*2/(1-(packetGain/r)^p)):=by
  obtain ⟨C,c0,shared⟩:=permanent_all_packet_budgets J law p p48
  refine ⟨C,c0,?_⟩
  intro m hm M mp lim ι _ T t k T1 finish times levels U V A Q X w g v F
  refine ⟨ordinary_physical_experiment J law hm mp lim,?_⟩
  intro r u br ar r1 up
  let f:=fun (e:Bool)(b:PacketIndex m)(d:ℕ)(z:X)=>∑i∈range (packetCount b),rowWeight d (packetStart b) i*
      observedError (packetHeat M b) (packetHeat_pos mp b) (v e z b) (g e z b) i
  have E:=shared hm mp lim t k T1 finish times levels
  choose B path cost using E
  have S₂:=two_wing_cut_census Q hm B f r u (P.real A) C 1 p (by omega)
    br ar r1 up measureReal_nonneg c0 zero_le_one path cost
  apply (measureReal_mono (s₂:={z|∃l:ℕ,0<l∧l≤m ∧
    2*(sqrt 2*u*r^(packetDepth (Nat.log 2 m) (Nat.log 2 l))*(2/(1-(1/sqrt 2)/r)))<
      abs ((∑b:PacketIndex m,f false b l z)-(∑b:PacketIndex m,f true b l z))/sqrt l}) ?_ (measure_ne_top Q _)).trans S₂
  rintro z ⟨l,lp,lm,bad⟩
  refine ⟨l,lp,lm,?_⟩
  have eq:=exact_paired_durfee_cuts hm mp l (v false z) (v true z) (g false z) (g true z)
  change lowGap M (F z) l-whiteGap (unpackPhysical hm (g false z)) (unpackPhysical hm (g true z)) l=
    (∑b:PacketIndex m,f true b l z)-(∑b:PacketIndex m,f false b l z) at eq
  rwa [gridCutAllowance,min_eq_left lm,eq,abs_sub_comm] at bad

#print axioms permanent_physical_cut_census
end KiwiLean.R007.BlockApprox
