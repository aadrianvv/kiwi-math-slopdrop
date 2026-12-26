import KiwiLean.R007.LastPhysicalGridBill
import KiwiLean.R007.RetainedGenericCurve
/-! Global rare price of a change of amplitudes on the original white
sheet. One bound for the full physical interval, all integer cuts and the
last interpolation endpoint. It applies to the actual internally rotated
thermal coefficient as well as (by independent tensoring) the fresh sheet. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.Gaussian
open Set ProbabilityTheory MeasureTheory Filter Real Finset KiwiLean.P4a.Isonormal KiwiLean.R007.BlockApprox KiwiLean.R007.BlockFourier KiwiLean.R007.Moments
open scoped ENNReal NNReal Topology

theorem whole_thermal_curve_price {Ω:Type}[MeasurableSpace Ω]{P:Measure Ω}[IsProbabilityMeasure P]
    {I:Driving→ₗᵢ[ℝ]Lp ℝ 2 P}(law:∀u,HasLaw ⇑(I u) (gaussianReal 0 (‖u‖₊^2)) P)
    {g r:ℝ}(ag:1/sqrt 2≤g)(gr:g<r)(r1:r≤1)(p:ℕ)(pp:0<p):
    ∃C:ℝ,0≤C ∧ ∀{m:ℕ}(_hm:0<m)(_T₁:1≤log ((m:ℝ)+1))(η:ℕ→ℝ)
      (_amp:∀(b:PacketIndex m) i,i∈range (packetCount b)→
        abs (η (packetStart b+i))≤4*(packetStart b:ℝ)/m+4/sqrt (packetStart b:ℝ))
      {ι:Type}[Countable ι](t h:ι→ℝ)(_times:∀i,t i∈Icc 0 (log ((m:ℝ)+1)))(_levels:∀i,0≤h i)
      {w:ℝ},0<w→
    let J:=Nat.log 2 m
    let A:={z|∀i,I (physicalLoad (log ((m:ℝ)+1)) (t i)) z≤h i}
    let f:=fun (b:PacketIndex m)(k:ℕ)(z:Ω)=>thresholdCurve (packetStart b) (fun i=>η (packetStart b+i))
         (fun i:Fin (packetCount b)=>I (unitCellLoad (packetStart b+i.val)) z) k
    (P.restrict A).real {z|∃k:ℕ,0<k ∧ k≤m+1 ∧ sqrt 2*w*r^(packetDepth J (Nat.log 2 (min k m)))*
       (2/(1-(1/sqrt 2)/r))<abs (∑b:PacketIndex m,f b k z)/sqrt k}≤P.real A*C/w^p:=by
  obtain ⟨C,c0,S⟩:=retained_arbitrary_packet law
  let V:ℝ:=(2:ℝ)^(2*p)*(1+2^(2*p))*8^(2*p)*normalMoment (2*p)
  have vn:0≤V:=by
    have H:0≤normalMoment (2*p):=integral_nonneg (fun _=>by positivity)
    dsimp only [V];positivity
  have g0:0≤g:=(by positivity:0≤1/sqrt (2:ℝ)).trans ag
  have rp:0<r:=(g0.trans_lt gr)
  have den:0<1-(g/r)^p:=sub_pos.mpr (pow_lt_one₀ (div_nonneg g0 rp.le) ((div_lt_one rp).mpr gr) pp.ne')
  have ghalf:(1/2:ℝ)≤g:=by
    refine le_trans ?_ ag
    apply (one_div_le_one_div_of_le (by positivity:sqrt (2:ℝ)>0))
    nlinarith only [Real.sq_sqrt (by norm_num:0≤(2:ℝ)),Real.sqrt_nonneg (2:ℝ)]
  refine ⟨C*sqrt V*2/(1-(g/r)^p),by positivity,?_⟩
  intro m hm T₁ η amp ι _ t h times levels w wp J A f
  let x:=fun (b:PacketIndex m)(z:Ω)(i:Fin (packetCount b))=>I (unitCellLoad (packetStart b+i.val)) z
  have X(b:PacketIndex m):=S (packet_limits hm b).1 (packet_limits hm b).2.2.1 (2*p)
      (fun i=>η (packetStart b+i)) (by positivity:0≤4*(packetStart b:ℝ)/m+4/sqrt (packetStart b:ℝ)) (amp b)
  choose E _em _e0 all high using X
  let B:=fun (b:PacketIndex m)(z:Ω)=>E b (x b z)
  have path(b:PacketIndex m):∀ᵐz ∂P.restrict A,∀k,abs (f b k z)≤min 1 ((k:ℝ)/packetStart b)*B b z:=
    Eventually.of_forall (fun z k=>all b z k)
  have bill(b:PacketIndex m){y:ℝ}(yp:0<y):(P.restrict A).real {z|y≤B b z}≤P.real A*C*
      sqrt (V*(gaussianPacketScale J b.val g)^(2*p)/y^(2*p)):=by
    have N:=packet_limits hm b
    have lp:0<((packetStart b:ℕ):ℝ):=by exact_mod_cast N.1
    have finish:log ((packetStart b:ℝ)+packetCount b)≤log ((m:ℝ)+1):=
      log_le_log (by positivity) (by exact_mod_cast N.2.2.2)
    refine (high b t h T₁ finish times levels yp).trans (mul_le_mul_of_nonneg_left (sqrt_le_sqrt ?_)
      (mul_nonneg measureReal_nonneg c0))
    apply div_le_div_of_nonneg_right _ (pow_nonneg yp.le _)
    have DM:(2:ℝ)^J≤m:=by exact_mod_cast (Nat.pow_log_le_self 2 hm.ne')
    have Nl:(packetCount b:ℝ)≤(2:ℝ)^b.val:=by exact_mod_cast N.2.2.1
    have P₁:=thermal_scale_le (s:=b.val) (Nat.le_of_lt_succ b.isLt) DM Nl ghalf (gr.le.trans r1)
    have c:(packetStart b:ℝ)=(2:ℝ)^b.val:=by simp [packetStart]
    have nL:(packetCount b:ℝ)≤packetStart b:=by exact_mod_cast N.2.2.1
    have Ls:0<sqrt (packetStart b:ℝ):=sqrt_pos.mpr lp
    have small:4/sqrt (packetStart b:ℝ)*sqrt (packetCount b:ℝ)≤4:=
      (mul_le_mul_of_nonneg_left (sqrt_le_sqrt nL) (by positivity)).trans_eq (div_mul_cancel₀ _ Ls.ne')
    have p0:1≤gaussianPacketScale J b.val g:=one_le_gaussianPacketScale ag (gr.le.trans r1)
    have scale:((4*(packetStart b:ℝ)/m+4/sqrt (packetStart b:ℝ))*sqrt (packetCount b:ℝ))≤8*gaussianPacketScale J b.val g:=by
      rw [←c] at P₁
      calc _=4*((packetStart b:ℝ)/m*sqrt (packetCount b:ℝ))+4/sqrt (packetStart b:ℝ)*sqrt (packetCount b:ℝ):=by ring
           _≤_:=by linarith only [P₁,small,p0]
    have power:=pow_le_pow_left₀ (by positivity) scale (2*p)
    have n0:0≤normalMoment (2*p):=integral_nonneg (fun _=>by positivity)
    calc _≤(2:ℝ)^(2*p)*(1+2^(2*p))*((8*gaussianPacketScale J b.val g)^(2*p)*normalMoment (2*p)):=
             mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right power n0) (by positivity)
         _=V*(gaussianPacketScale J b.val g)^(2*p):=by dsimp only [V];rw [mul_pow];ring
  exact (gaussian_whole_packet_bill _ hm B f g0 gr (ag.trans_lt gr) r1 wp pp
     measureReal_nonneg c0 vn path bill).trans_eq (by ring)
#print axioms whole_thermal_curve_price
end KiwiLean.R007.Gaussian
