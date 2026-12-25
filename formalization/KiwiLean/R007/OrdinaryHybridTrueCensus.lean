import KiwiLean.R007.OrdinaryTrueFreshWing
import KiwiLean.R007.OrdinaryTrueNonfreeWing
import KiwiLean.R007.CanonicalGibbsCutCensus
import KiwiLean.R007.OrdinaryPhysicalJointBill
/-! Honest all-cut census for the single permanent, internally rotated
two-wing experiment, including its genuine fresh first geometric.
The probability restriction is on the original sheet only. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.BlockApprox
open Set ProbabilityTheory MeasureTheory Filter Real Finset KiwiLean.P4a.Isonormal KiwiLean.R033
open KiwiLean.R007.Gaussian KiwiLean.R007.BlockFourier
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
    ∀{r u:ℝ},packetGain<r→1/sqrt 2<r→r≤1→0<u→
    Q.real {z|∃l:ℕ,0<l ∧ l≤m ∧ 2*gridCutAllowance m r u l<
      abs (lowGap M (F z) l-whiteGap (unpackPhysical hm (g false z)) (unpackPhysical hm (g true z)) l)/sqrt l}≤
      2*(P.real A*C*(sqrt (1*packetFactor^(2*p))/u^p)*2/(1-(packetGain/r)^p)):=by
  obtain ⟨C,c0,S⟩:=permanent_nonfree_true_wing law p p48
  obtain ⟨K,k0,H⟩:=permanent_singleton_true_wing law p (by omega)
  refine ⟨C+K,add_nonneg c0 k0,?_⟩
  intro m hm M mp lim ι _ T t k T1 finish times levels U V A Q X w g v F
  refine ⟨ordinary_physical_experiment J law hm mp lim,?_⟩
  intro r u br ar r1 up
  let f:=fun (e:Bool)(b:PacketIndex m)(d:ℕ)(z:X)=>∑i∈range (packetCount b),rowWeight d (packetStart b) i*
      observedError (packetHeat M b) (packetHeat_pos mp b) (v e z b) (g e z b) i
  have E(e:Bool)(b:PacketIndex m):∃B:X→ℝ,
      (∀ᵐz ∂Q,∀d:ℕ,abs (f e b d z)≤min 1 ((d:ℝ)/packetStart b)*B z) ∧
      ∀y:ℝ,0<y→Q.real {z|y≤B z}≤P.real A*(C+K)*sqrt (1*(physicalPacketScale (packetCount b))^(2*p)/y^(2*p)):=by
    by_cases one:packetStart b=1
    · have stable:stablePacket b:=by unfold stablePacket;rw [one];simpa only [one_pow] using hm
      have n₁:packetCount b=1:=(stable_packet_is_full b stable).trans one
      have h₁:hybridHeat M b=fun _=>1:=by funext i;simp only [hybridHeat,if_pos stable,one,Nat.cast_one,div_one]
      have g₁:hybridGain b=fun _=>0:=by funext i;simp only [hybridGain,if_pos stable]
      have F₁:log 2≤T:=le_trans (log_le_log (by norm_num) (by exact_mod_cast (show 2≤m+1 by omega))) finish
      have cap:=packetHeat_le hm mp lim b (packet_limits hm b).2.1
      have price:=H one n₁ (packet_limits hm b).2.1 (hybridHeat M b) h₁ (hybridGain b) g₁
        (packetHeat M b) (packetHeat_pos mp b) cap t k T1 F₁ times levels b e
      let x:=fun z:X=>freshExpVector (packetCount b) (wingSide e (z.2 b))
      let B:=fun z:X=>freshCellBudget (x z ⟨0,(packet_limits hm b).2.1⟩,g e z b ⟨0,(packet_limits hm b).2.1⟩)
      refine ⟨B,?_,?_⟩
      · simpa only [f,v,roundedSeedValues,seedValues,singletonFree,one,decide_true,ite_true] using price.1
      · intro y yp
        exact (price.2 y yp).trans (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left c0) measureReal_nonneg) (sqrt_nonneg _))
    · have nf:singletonFree b=false:=by simp only [singletonFree,decide_eq_false_iff_not,one,not_false_eq_true]
      have λB:=S hm mp lim b nf e t k T1 finish times levels
      let n:=packetCount b
      let h:=hybridHeat M b
      let B:=fun z:X=>(markedSeedCertificate (packet_limits hm b).2.1 h (hybrid_heat_pos mp b)
        (fun _ hi=>hybrid_heat_cap hm mp lim b hi) (g e z b) (wingSide e (z.2 b))).2+3
      refine ⟨B,λB.1,?_⟩
      intro y yp
      exact (λB.2 y yp).trans (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right k0) measureReal_nonneg) (sqrt_nonneg _))
  choose B path cost using E
  have S₂:=two_wing_cut_census Q hm B f r u (P.real A) (C+K) 1 p (by omega)
    br ar r1 up measureReal_nonneg (add_nonneg c0 k0) zero_le_one path cost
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
