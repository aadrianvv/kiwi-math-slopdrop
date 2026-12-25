import KiwiLean.R007.OrdinaryToleranceCensus
import KiwiLean.R007.OrdinaryCanonicalGibbsOrder
import KiwiLean.R007.ExactCommonSlopeTolerance
/-! An actual pre-area comparison gate incl. every favorable negative
slope, with the normalization used by the true paired lattice bridge.
The two original wings can be exchanged only in their ordinary product
law, before either exact-size atom is imposed. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.Gaussian
open Set ProbabilityTheory MeasureTheory Filter Real KiwiLean.P4a KiwiLean.P4a.Isonormal
open KiwiLean.R007.BlockApprox KiwiLean.R007.BlockFourier KiwiLean.R007.Switch.Low
open KiwiLean.R007.Switch KiwiLean.R007.BlockFourier.Temperature
open scoped ENNReal NNReal Topology ProbabilityTheory MeasureTheory

def lowSlopeGate {m:ℕ}(hm:0<m)(M R:ℝ):Set (ArrayPair m):=
  {v | -R≤cutTolerance hm (contrastRow v)/sqrt M}

theorem reflected_slope_price {m:ℕ}(hm:0<m){M R:ℝ}(mp:0<M)(lim:(m:ℝ)≤M)(R0:0≤R):
    (pairLaw (expTilt M mp) m).real (lowSlopeGate hm M R)≤
      (pairLaw (expTilt M mp) m).real (relaxedGibbsCuts M m R):=by
  let μ:=wingLaw (expTilt M mp) m
  have swap:MeasurePreserving Prod.swap (μ.prod μ) (μ.prod μ):=⟨measurable_swap,Measure.prod_swap⟩
  have incl:Prod.swap ⁻¹' lowSlopeGate hm M R ⊆ relaxedGibbsCuts M m R:=by
    intro v hv k kp km
    have sp:=sqrt_pos.mpr mp
    have pass:= (tolerance_ge_iff hm (contrastRow v.swap) (-R*sqrt M)).mp ((le_div_iff₀ sp).mp hv) k km
    have hcut:(cutOfContrast k (contrastRow v.swap):ℝ)=rdgap k v:=by
      rw [contrast_cut];unfold rdgap;push_cast;rfl
    rw [hcut] at pass
    have numeric:(m:ℝ)+1≤4*M:=by
      have m1:(1:ℝ)≤m:=by exact_mod_cast hm
      linarith only [m1,lim]
    have sizes:sqrt ((m:ℝ)+1)≤2*sqrt M:=by
      calc _≤sqrt (4*M):=sqrt_le_sqrt numeric
           _=2*sqrt M:=by rw [sqrt_mul (by norm_num:0≤(4:ℝ))];norm_num
    have np:0<sqrt ((m:ℝ)+1):=sqrt_pos.mpr (by positivity)
    have den:0<2*M:=by positivity
    calc -rdgap k v/(2*M)≤(R*(k:ℝ)*sqrt M)/(2*M):=div_le_div_of_nonneg_right (by linarith only [pass,show -R*sqrt M*k= -(R*(k:ℝ)*sqrt M) by ring]) den.le
         _=(R*(k:ℝ))/(2*sqrt M):=by
            apply (div_eq_div_iff den.ne' (mul_pos (by norm_num:0<(2:ℝ)) sp).ne').mpr
            calc _=2*(R*(k:ℝ))*(sqrt M)^2:=by ring
                 _=_:=by rw [sq_sqrt mp.le];ring
         _≤_:=div_le_div_of_nonneg_left (mul_nonneg R0 (Nat.cast_nonneg _)) np sizes
  have H:=global_packet_event swap (lowSlopeGate hm M R) MeasurableSet.of_discrete
  exact H.ge.trans (measureReal_mono incl (measure_ne_top _ _))

theorem true_tolerance_upper_at {Ω:Type}[MeasurableSpace Ω]{P:Measure Ω}[IsProbabilityMeasure P]
    (J:Driving→ₗᵢ[ℝ]Lp ℝ 2 P)(law:∀u,HasLaw ⇑(J u) (gaussianReal 0 (‖u‖₊^2)) P)
    {θ D:ℝ}(D0:0<D)
    (rate:Tendsto (fun t=>exp (θ*t)*P.real {z|∀q:ℚ,J (interior t (grid t q)) z≤0})
      atTop (𝓝 D)):
    ∃ C:ℝ,0<C ∧ ∃ N L:ℕ,∀ {m:ℕ}(hm:0<m),L≤m→∀{M:ℝ}(mp:0<M),(m:ℝ)≤M→∀{R:ℝ},0≤R→
      ((m:ℝ)+1)^θ*(pairLaw (expTilt M mp) m).real (lowSlopeGate hm M R)≤C*(1+R)^N:=by
  let r:=(max (1/sqrt 2) packetGain+1)/2
  have inv1:(1:ℝ)/sqrt 2<1:=(div_lt_one (sqrt_pos.mpr (by norm_num))).mpr Real.one_lt_sqrt_two
  have max1:max (1/sqrt 2) packetGain<1:=max_lt inv1 packetGain_mem.2
  have ar:1/sqrt 2<r:=by dsimp only [r];linarith only [max1,le_max_left (1/sqrt 2) packetGain]
  have br:packetGain<r:=by dsimp only [r];linarith only [max1,le_max_right (1/sqrt 2) packetGain]
  have r1:r<1:=by dsimp only [r];linarith only [max1]
  obtain ⟨N,p,K,q,Cg,_,k0,_,_,_,upper⟩:=actual_negative_tolerance_upper J law ar r1 br
  let T:=fun m:ℕ=>log ((m:ℝ)+1)
  let Z:=fun m:ℕ=>P.real {z|∀i:ℚ,J (interior (T m) (grid (T m) i)) z≤0}
  have loglim:Tendsto T atTop atTop:=
    tendsto_log_atTop.comp (tendsto_atTop_add_const_right atTop (1:ℝ) (tendsto_natCast_atTop_atTop (R:=ℝ)))
  have seq:Tendsto (fun m:ℕ=>exp (θ*T m)*Z m) atTop (𝓝 D):=rate.comp loglim
  obtain ⟨L,hl⟩:=eventually_atTop.1 ((seq.eventually (gt_mem_nhds (show D<D+1 by linarith))).and
      (loglim.eventually_ge_atTop (1:ℝ)))
  refine ⟨(K+1)*(D+1),by positivity,N,L,?_⟩
  intro m hm lm M mp lim R R0
  obtain ⟨_,_,_,u,_⟩:=upper hm mp lim R0 (hl m lm).2
  have power:((m:ℝ)+1)^θ=exp (θ*T m):=by
    rw [Real.rpow_def_of_pos (by positivity)];unfold T;rw [mul_comm]
  rw [power]
  have h:=mul_le_mul_of_nonneg_left ((reflected_slope_price hm mp lim R0).trans u) (exp_pos (θ*T m)).le
  have c0:0≤(1+R)^N:=pow_nonneg (by linarith only [R0]) _
  calc _≤exp (θ*T m)*((Z m*(1+R)^N)*K):=h
       _=K*(exp (θ*T m)*Z m)*(1+R)^N:=by ring
       _≤_:=mul_le_mul_of_nonneg_right (mul_le_mul (by linarith:K≤K+1)
              (hl m lm).1.le (mul_nonneg (exp_pos _).le measureReal_nonneg)
              (by linarith only [k0])) c0

#print axioms true_tolerance_upper_at
end KiwiLean.R007.Gaussian
