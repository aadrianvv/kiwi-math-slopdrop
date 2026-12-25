import KiwiLean.R007.OrdinaryPermanentWhiteRead
import KiwiLean.R007.OrdinaryPermanentSample
import KiwiLean.R007.OrdinaryHybridTrueCensus
import KiwiLean.R007.OrdinarySplitRotationBill
import KiwiLean.R007.OrdinaryRotatedIntegerAssembly
import KiwiLean.R007.OrdinaryGridTransfer
/-! Genuine time-uniform relative error, including the last capped input.
Unlike an existential coupling, the sampled integer F is specified and is
identical for every height, entrance truncation and right Gaussian reserve. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.BlockApprox
open Set ProbabilityTheory MeasureTheory Filter Real Finset KiwiLean.P4a.Isonormal KiwiLean.R033
open KiwiLean.R007.Gaussian KiwiLean.R007.BlockFourier KiwiLean.R007.Switch.Low
open KiwiLean.R007.Switch
open scoped ENNReal NNReal MeasureTheory ProbabilityTheory

theorem permanent_physical_grid {Ω:Type}[MeasurableSpace Ω]{P:Measure Ω}[IsProbabilityMeasure P]
    (J:Driving→ₗᵢ[ℝ]Lp ℝ 2 P)(law:∀u,HasLaw ⇑(J u) (gaussianReal 0 (‖u‖₊^2)) P)
    {g r:ℝ}(ag:1/sqrt 2≤g)(gr:g<r)(r1:r≤1)(br:packetGain<r)(p:ℕ)(p48:48≤p):
    ∃C:ℝ,0≤C ∧ ∀{m:ℕ}(hm:0<m){M:ℝ}(mp:0<M)(lim:(m:ℝ)≤M){ι:Type}[Countable ι]
      (t h:ι→ℝ)(_T1:1≤log ((m:ℝ)+1))(_times:∀i,t i∈Set.Icc 0 (log ((m:ℝ)+1)))(_levels:∀i,0≤h i)
      {w:ℝ},0<w→
    let T:=log ((m:ℝ)+1)
    let A:={z:Ω|∀i,J (interior T (t i)) z≤h i}
    let Q:=(((P.restrict A).prod P).prod P).prod (permanentUniforms m)
    let F:=fun z=>(permanentGibbsPair J hm mp lim z).swap
    let X:=fun (y:ℝ)(z:PermanentSample Ω m)=>J (interior T (log y)) z.1.1.1
    Q.real (integerCouplingBad m (-log r) (physicalBillAmplitude r (3*w)) (actualUnscaledSign M F) X)
      ≤P.real A*C/w^p:=by
  obtain ⟨C,c0,S⟩:=permanent_physical_cut_census J law p p48
  obtain ⟨B,b0,H⟩:=retained_two_channel_prices law ag gr r1 p (by omega)
  have ar:1/sqrt 2<r:=ag.trans_lt gr
  have rp:0<r:=(by positivity:0<(1:ℝ)/sqrt 2).trans ar
  have den:0<1-(packetGain/r)^p:=sub_pos.mpr (pow_lt_one₀ (div_nonneg packetGain_mem.1.le rp.le)
     ((div_lt_one rp).mpr br) (by omega))
  let C₁:=4*C*sqrt (1*packetFactor^(2*p))/(1-(packetGain/r)^p)
  have cp:0≤C₁:=by dsimp only [C₁];positivity
  refine ⟨C₁+B,add_nonneg cp b0,?_⟩
  intro m hm M mp lim ι _ t h time times levels w wp T A Q F X
  let Ω':=PermanentSample Ω m
  let f:=permanentGibbsPair J hm mp lim
  let g₀:=fun (e:Bool)(z:Ω')=>unpackPhysical hm (permanentWingInput J M e z)
  let own:=fun k (z:Ω')=>@packetStep m (fun j=>1+hybridOwnCoeff m M j) (fun i=>J (logCell i) z.1.1.1) k
  let aux:=fun k (z:Ω')=>@packetStep m (hybridReserveCoeff m M) (fun i=>J (logCell i) z.1.1.2) k
  let v:=fun k (z:Ω')=>lowGap M (f z) k
  let K:=fun d:ℕ=>2*(sqrt 2*w*r^(packetDepth (Nat.log 2 m) (Nat.log 2 d))*(2/(1-(1/sqrt 2)/r)))
  have read:∀ᵐz ∂Q,∀k,whiteGap (g₀ false z) (g₀ true z) k=sqrt 2*(own k z+aux k z):=
      permanent_white_gap J hm M A (permanentUniforms m)
  have c:= (S hm mp lim t h time le_rfl times levels).2 br ar r1 wp
  have cn:Q.real {z:Ω'|∃k:ℕ,0<k∧k≤m∧K k<abs (v k z-whiteGap (g₀ false z) (g₀ true z) k)/sqrt k}≤
     P.real A*C₁/w^p:=by
    let E:=fun k (z:Ω')=>abs (v k z-whiteGap (g₀ false z) (g₀ true z) k)/sqrt k
    have e:{z:Ω'|∃k:ℕ,0<k∧k≤m∧K k<E k z}⊆
        {z:Ω'|∃k:ℕ,0<k∧k≤m∧2*gridCutAllowance m r w k<E k z}:=by
      rintro z ⟨k,hp,hk,sz⟩
      exact ⟨k,hp,hk,by simpa only [gridCutAllowance,min_eq_left hk,K] using sz⟩
    exact ((measureReal_mono e (measure_ne_top Q _)).trans c).trans_eq (by dsimp only [C₁];ring)
  have last:=gibbs_bad_at_last Q hm M f (g₀ false) (g₀ true) K
  have first:Q.real {z|∃k:ℕ,0<k∧k≤m+1∧2*gridCutAllowance m r w k<
       abs (v k z-sqrt 2*(own k z+aux k z))/sqrt k}≤P.real A*C₁/w^p:=by
    apply (measureReal_congr (t:={z|∃k:ℕ,0<k∧k≤m+1∧K (min k m)<
       abs (lowGap M (f z) k-whiteGap (g₀ false z) (g₀ true z) k)/sqrt k}) ?_).le.trans (last.trans cn)
    filter_upwards [read] with z eq
    apply propext
    constructor
    · rintro ⟨k,kp,km,sz⟩;exact ⟨k,kp,km,by rw [eq k];exact sz⟩
    · rintro ⟨k,kp,km,sz⟩;rw [eq k] at sz;exact ⟨k,kp,km,sz⟩
  have ga:=H (permanentUniforms m) hm mp lim time t h times levels wp
  have union:=rotated_integer_union_price (m:=m) Q ar r1 wp.le v own aux X
  have same:actualUnscaledSign M F=fun k z=>v k z/2:=by funext k z;exact swapped_original_readout M f k z
  change Q.real (integerCouplingBad m (-log r) (physicalBillAmplitude r (3*w)) (actualUnscaledSign M F) X)≤_
  rw [same]
  exact (union.trans ((le_of_eq (add_assoc _ _ _)).trans (add_le_add first ga))).trans_eq (by ring)

#print axioms permanent_physical_grid
end KiwiLean.R007.BlockApprox

