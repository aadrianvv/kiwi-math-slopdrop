import KiwiLean.R007.CanonicalGibbsCutCensus
import KiwiLean.R007.OrdinaryGridTransfer
import KiwiLean.R007.DecodedStepIdentity
import KiwiLean.R007.OrdinaryPhysicalJointBill
import KiwiLean.R007.LogarithmicTransferPrice
/-! Genuine finite Durfee numerator estimate on *one* probability space:
the ordinary arrays have their true product Gibbs law; only the original
difference sheet is retained. The bound controls every physical cut
through the extra last endpoint on the natural Gaussian rare scale. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.BlockApprox
open Set ProbabilityTheory MeasureTheory Filter Real Finset KiwiLean.P4a.Isonormal KiwiLean.R033
open KiwiLean.R007.Gaussian KiwiLean.R007.BlockFourier KiwiLean.R007.Switch.Low
open KiwiLean.R007.Switch
open scoped ENNReal NNReal MeasureTheory ProbabilityTheory

theorem gibbs_temperature_amplitude {m:ℕ}(hm:0<m){M:ℝ}(mp:0<M)(lim:(m:ℝ)≤M)(b:PacketIndex m)
    (i:ℕ)(hi:i∈range (packetCount b)):
    abs (cellSD (((packetStart b+i:ℕ):ℝ)/M)-1)≤4*(packetStart b:ℝ)/m+4/sqrt (packetStart b:ℝ):=by
  obtain ⟨L,_,n,endp⟩:=packet_limits hm b
  have I:i<packetCount b:=mem_range.mp hi
  have h₁:(packetStart b+i:ℝ)≤m:=by exact_mod_cast (show packetStart b+i≤m by omega)
  have h₂:(packetStart b+i:ℝ)≤2*packetStart b:=by exact_mod_cast (show packetStart b+i≤2*packetStart b by omega)
  have mp':0<(m:ℝ):=by exact_mod_cast hm
  have pos:0<(packetStart b:ℝ):=by exact_mod_cast L
  push_cast
  apply (cell_sd_cost (div_pos (by positivity) mp) ((div_le_one mp).mpr (h₁.trans lim))).trans
  apply (div_le_div_of_nonneg_right h₂ mp.le).trans
  have E:=div_le_div_of_nonneg_left (by positivity:0≤2*(packetStart b:ℝ)) mp' lim
  have z:0≤4/sqrt (packetStart b:ℝ):=by positivity
  exact E.trans ((div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (by norm_num:(2:ℝ)≤4) pos.le) mp'.le).trans (le_add_of_nonneg_right z))

theorem actual_gibbs_grid_probability {Ω:Type}[MeasurableSpace Ω]{P:Measure Ω}[IsProbabilityMeasure P]
    (J:Driving→ₗᵢ[ℝ]Lp ℝ 2 P)(law:∀u,HasLaw ⇑(J u) (gaussianReal 0 (‖u‖₊^2)) P)
    {g r:ℝ}(ag:1/sqrt 2≤g)(gr:g<r)(r1:r≤1)(br:packetGain<r)(p:ℕ)(hp:48≤p):
    ∃C:ℝ,0≤C ∧ ∀{m:ℕ}(_hm:0<m){M:ℝ}(mp:0<M)(_hM:(m:ℝ)≤M),
    let U:Measure unitInterval:=volume
    let V:=Measure.pi fun _:PacketIndex m=>U.prod U
    let Ω':=(Ω×Ω)×(PacketIndex m→unitInterval×unitInterval)
    let T:=log ((m:ℝ)+1)
    ∃F:Ω'→ArrayPair m,MeasurePreserving F ((P.prod P).prod V) (pairLaw (expTilt M mp) m) ∧
    ∀{ι:Type}[Countable ι](t h:ι→ℝ)(_T₁:1≤T)(_times:∀i,t i∈Set.Icc 0 T)(_levels:∀i,0≤h i)
       {w:ℝ},0<w→
    let A:={z:Ω|∀i,J (interior T (t i)) z≤h i}
    let Q:=((P.restrict A).prod P).prod V
    let X:=fun (y:ℝ)(z:Ω')=>J (interior T (log y)) z.1.1
    Q.real (integerCouplingBad m (-log r) (physicalBillAmplitude r w) (actualUnscaledSign M F) X)
      ≤P.real A*C/w^p:=by
  obtain ⟨C,c0,S⟩:=canonical_gibbs_cut_census J law
  obtain ⟨D,d0,H⟩:=logarithmic_thermal_grid_price law ag gr r1 p (by omega)
  have a0:0<(1/sqrt (2:ℝ)):=by positivity
  have ar:1/sqrt 2<r:=ag.trans_lt gr
  have rp:0<r:=a0.trans ar
  have den:0<1-(packetGain/r)^p:=sub_pos.mpr (pow_lt_one₀ (div_nonneg packetGain_mem.1.le rp.le)
     ((div_lt_one rp).mpr br) (by omega))
  let C₁:=4*C*sqrt (slabC (2*p)*packetFactor^(2*p))/(1-(packetGain/r)^p)
  have C₁p:0≤C₁:=by dsimp only [C₁];positivity
  refine ⟨C₁+D,add_nonneg C₁p d0,?_⟩
  intro m hm M mp lim U V Ω' T
  obtain ⟨f,lawf,s⟩:=S hm mp lim
  let F:=fun z:Ω'=>(f z).swap
  refine ⟨F,(reversal_preserves_boltz _ _).comp lawf,?_⟩
  intro ι _ t h time tmem hn w wp A Q X
  let σ:=fun i:ℕ=>cellSD ((i:ℝ)/M)
  let W:=fun (z:Ω)(j:ℕ⊕ℝ)=>J (Sum.elim logCell (interior T) j) z
  let gstep:=fun (k:ℕ)(z:Ω')=>@packetStep m σ (fun i=>W z.1.1 (.inl i)) k
  let cells:=fun (z:Ω)(b:PacketIndex m)(i:Fin (packetCount b))=>J (logDyadicLoad (packetStart b) i.val (packetHeat M b)) z
  let input:=fun (e:Bool)(z:Ω')=>unpackPhysical hm (fun b=>wingSide e (mixedPair (cells z.1.1 b,cells z.1.2 b)))
  let v:=fun (k:ℕ)(z:Ω')=>lowGap M (f z) k
  let K:=fun d:ℕ=>2*(sqrt 2*w*r^(packetDepth (Nat.log 2 m) (Nat.log 2 d))*(2/(1-(1/sqrt 2)/r)))
  let proj:Ω'→Ω:=fun z=>z.1.1
  have pr:MeasurePreserving proj Q (P.restrict A):=measurePreserving_fst.comp measurePreserving_fst
  have aeT:=pr.quasiMeasurePreserving.ae (ae_restrict_of_ae (actual_thermal_cells_ae J m M))
  have read:∀ᵐz ∂Q,∀k,whiteGap (input false z) (input true z) k=sqrt 2*gstep k z:=by
    filter_upwards [aeT] with z eq
    intro k;rw [unpacked_exact_difference hm (cells z.1.1) (cells z.1.2)]
    unfold gstep packetStep
    congr 1;apply sum_congr rfl;intro b _;apply sum_congr rfl;intro i _
    change _*J (logDyadicLoad (packetStart b) i.val (packetHeat M b)) z.1.1=_
    rw [eq b i];rfl
  have same:actualUnscaledSign M F=(fun k z=>v k z/2):=by
    funext k z;exact swapped_original_readout M f k z
  have b1:=gibbs_bad_at_last Q hm M f (input false) (input true) K
  have gb:=s t h time le_rfl tmem hn hp wp br ar r1
  have cmp:
    Q.real {z|∃k:ℕ,0<k ∧ k≤m+1 ∧ 2*gridCutAllowance m r w k<abs (v k z-sqrt 2*gstep k z)/sqrt k}≤
    P.real A*C₁/w^p:=by
    apply (measureReal_congr (t:={z|∃k:ℕ,0<k ∧ k≤m+1 ∧ K (min k m)<
         abs (lowGap M (f z) k-whiteGap (input false z) (input true z) k)/sqrt k}) ?_).le.trans
    · exact (b1.trans gb).trans_eq (by dsimp only [C₁];ring)
    · filter_upwards [read] with z eq;apply propext
      constructor
      · rintro ⟨k,kp,km,hk⟩;refine ⟨k,kp,km,?_⟩
        rw [eq k];exact hk
      · rintro ⟨k,kp,km,hk⟩;refine ⟨k,kp,km,?_⟩
        rw [eq k] at hk;exact hk
  have ga:=H hm time σ (gibbs_temperature_amplitude hm mp lim) t h tmem hn wp
  have mW:Measurable W:=Measurable.of_eval (fun _=>eval_meas J _)
  have projcost:=global_packet_event pr (W ⁻¹' thermalCutBad m r w σ)
      ((measurable_thermalCutBad m r w σ).preimage mW)
  have fcmp:= original_integer_joint_bill (m:=m) Q ar r1 wp.le v gstep X
  change Q.real (integerCouplingBad m (-log r) (physicalBillAmplitude r w) (actualUnscaledSign M F) X)≤_
  rw [same]
  exact (fcmp.trans (add_le_add cmp (projcost.le.trans ga))).trans_eq (by ring)
#print axioms actual_gibbs_grid_probability
end KiwiLean.R007.BlockApprox
