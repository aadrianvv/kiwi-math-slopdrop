import KiwiLean.R007.ExactUnpoolFloor
import KiwiLean.R007.OrdinaryActualPositiveFloor
import KiwiLean.R007.ReferenceRatePositive
/-! Unconditional fixed-size lower bounds with the actual positive
reference decay exponent. This uses no ordinary Gibbs upper bound. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.BlockFourier.Temperature
open Real MeasureTheory ProbabilityTheory Filter Set SideCLT
open scoped ENNReal NNReal Topology
theorem pooled_floor_of_gibbs_floor (θ:ℝ)(ht:0≤θ)(l:ℝ)(lp:0<l)
    (H:∀ᶠ d:ℕ in atTop, ∀M:ℝ, ∀p:0<M, (d:ℝ)≤M →
      l≤((d:ℝ)+1)^θ*(pairLaw (boltzTilt M p) d).real (event d)):
    PositiveFloor (fun n=>pooledScale θ n*twoAll (originalTilt n) n):=by
  obtain ⟨D,hD⟩:=eventually_atTop.1 H
  have bp:0<b:=Real.log_pos (by norm_num)
  have bu:b<1:=(Real.log_lt_iff_lt_exp (by norm_num : (0:ℝ)<2)).mpr (by
    linarith only [Real.add_one_lt_exp (by norm_num : (1:ℝ)≠0)])
  let ε:=min (b/2) ((1-b)/2)
  have ep:0<ε:=lt_min (half_pos bp) (half_pos (sub_pos.mpr bu))
  have lp':0<(1/2:ℝ)^θ:=Real.rpow_pos_of_pos (by norm_num) _
  apply pooled_floor_from_side ep (min_le_left (b/2) ((1-b)/2)) (mul_pos lp' lp)
  have db:Tendsto (fun n=>(b/2)*temperature n) atTop atTop:=
    temperature_large.const_mul_atTop (half_pos bp)
  filter_upwards [db.eventually (eventually_ge_atTop (D:ℝ)),temperature_large.eventually (eventually_ge_atTop (1:ℝ))] with n big one
  intro d inside
  have close:=((inside_macro_iff (temperature_pos n) ε d).mp inside)
  have mp:=temperature_pos n
  have lo:b/2<(d:ℝ)/temperature n:=by linarith only[(abs_lt.mp close).1,min_le_left (b/2) ((1-b)/2)]
  have hi:(d:ℝ)/temperature n<1:=by linarith only[(abs_lt.mp close).2,min_le_right (b/2) ((1-b)/2),bu]
  have dlo: b/2*temperature n<(d:ℝ):=(lt_div_iff₀ mp).mp lo
  have dhi:(d:ℝ)≤temperature n:=by simpa only[one_mul] using ((div_lt_iff₀ mp).mp hi).le
  have dd:D≤d:=by exact_mod_cast big.trans dlo.le
  have A:=hD d dd (temperature n) mp dhi
  have dp:0<(d:ℝ)+1:=by positivity
  have low:1/2≤temperature n/((d:ℝ)+1):=by apply (le_div_iff₀ dp).mpr;linarith
  have lc:=Real.rpow_le_rpow (by norm_num : (0:ℝ)≤1/2) low ht
  have id:(temperature n/((d:ℝ)+1))^θ*(((d:ℝ)+1)^θ*(pairLaw (boltzTilt (temperature n) mp) d).real (event d))
      =(temperature n)^θ*trueSign n d:=by
    rw [Real.div_rpow mp.le dp.le]
    change _ = (temperature n)^θ*(pairLaw (boltzTilt (temperature n) mp) d).real (event d)
    field_simp [(Real.rpow_pos_of_pos dp θ).ne']
  rw [←id]
  exact mul_le_mul lc A lp.le (Real.rpow_nonneg (div_nonneg mp.le dp.le) _)


end KiwiLean.R007.BlockFourier.Temperature
namespace KiwiLean.R007.Gaussian
open Set ProbabilityTheory MeasureTheory Filter Real KiwiLean.P4a KiwiLean.P4a.Isonormal
open KiwiLean.R007.BlockApprox KiwiLean.R007.BlockFourier KiwiLean.R007.Switch.Low
open KiwiLean.R007.Switch KiwiLean.R007.BlockFourier.Temperature
open scoped ENNReal NNReal Topology ProbabilityTheory MeasureTheory

theorem physical_floor_at_rate {Ω:Type}[MeasurableSpace Ω]{P:Measure Ω}[IsProbabilityMeasure P]
    (J:Driving→ₗᵢ[ℝ]Lp ℝ 2 P)(law:∀ u,HasLaw ⇑(J u) (gaussianReal 0 (‖u‖₊^2)) P)
    {θ D:ℝ}(θp:0≤θ)(Dp:0<D)
    (rate:Tendsto (fun t=>exp (θ*t)*P.real {z|∀q:ℚ,J (interior t (grid t q)) z≤0})
      atTop (𝓝 D)):
    PositiveFloor (fun n:ℕ=>(n:ℝ)^(θ/2)*(conjugateProbability n).toReal) ∧
    PositiveFloor (fun n:ℕ=>((2*n:ℕ):ℝ)^(θ/2)*(graphicalProbability (2*n)).toReal):=by
  let r:=(max (1/sqrt 2) packetGain+1)/2
  have inv1:(1:ℝ)/sqrt 2<1:=(div_lt_one (sqrt_pos.mpr (by norm_num))).mpr Real.one_lt_sqrt_two
  have max1:max (1/sqrt 2) packetGain<1:=max_lt inv1 packetGain_mem.2
  have ar:1/sqrt 2<r:=by dsimp only [r];linarith only [max1,le_max_left (1/sqrt 2) packetGain]
  have br:packetGain<r:=by dsimp only [r];linarith only [max1,le_max_right (1/sqrt 2) packetGain]
  have r1:r<1:=by dsimp only [r];linarith only [max1]
  obtain ⟨L,lo,loPos,lower⟩:=actual_gibbs_retained_continuous_floor J law ar r1 br
  choose B U meas cnt he rep hs using coupled_continuous_reference law
  let T:=fun m:ℕ=>log ((m:ℝ)+1)
  have time:Tendsto T atTop atTop:=tendsto_log_atTop.comp (tendsto_atTop_add_const_right atTop (1:ℝ) (tendsto_natCast_atTop_atTop (R:=ℝ)))
  let Z:=fun m:ℕ=>P.real {z|∀q:ℚ,J (interior (T m) (grid (T m) q)) z≤0}
  have tilt:Tendsto (fun m=>exp (θ*T m)*Z m) atTop (𝓝 D):=rate.comp time
  apply PartitionSmooth.first_two_fixed_size_floor θ
  apply pooled_floor_of_gibbs_floor θ θp (lo*(D/2)) (mul_pos loPos (half_pos Dp))
  filter_upwards [tilt.eventually (Ioi_mem_nhds (show D/2<D by linarith)),eventually_ge_atTop (L*(2*L)+1)] with m good hm
  intro M mp mh
  have t:0≤T m:=Real.log_nonneg (le_add_of_nonneg_left (Nat.cast_nonneg m))
  have rawEq:{z|∀q:ℚ,J (interior (T m) (grid (T m) q)) z≤0}=ᵐ[P]
     {z|∀t∈Icc 0 (T m),U (T m) t z≤0}:=by
    filter_upwards [ae_all_iff.2 (fun q:ℚ=>rep (T m) (grid (T m) q) (grid_mem t q))] with z eq
    apply propext
    exact (forall_congr' (fun q=>by rw [eq q])).trans (grid_test t (Y:=fun t=>U (T m) t z) (cnt (T m) z).2)
  have H:=lower (by omega:0<m) (by omega:L*(2*L)≤m) mp mh (U (T m)) (fun t=>(meas _ t).2) (fun z=>(cnt _ z).2) (rep _)
  have floor:lo*Z m≤signPrice mp m:=by rw [show Z m=_ from measureReal_congr rawEq];exact H
  have pow:((m:ℝ)+1)^θ=exp (θ*T m):=by rw [Real.rpow_def_of_pos (by positivity)];unfold T;rw[mul_comm]
  rw [pow]
  exact ((mul_le_mul_of_nonneg_left good.le loPos.le).trans (le_of_eq (by ring:lo*(exp (θ*T m)*Z m)=exp (θ*T m)*(lo*Z m)))).trans (mul_le_mul_of_nonneg_left floor (exp_pos _).le)

theorem genuine_fixed_size_floor :
    ∃θ:ℝ,0<θ ∧ PositiveFloor (fun n:ℕ=>(n:ℝ)^(θ/2)*(conjugateProbability n).toReal) ∧
      PositiveFloor (fun n:ℕ=>((2*n:ℕ):ℝ)^(θ/2)*(graphicalProbability (2*n)).toReal):=by
  obtain ⟨Ω,ms,P,prob,J,law⟩:=exists_family Driving
  obtain ⟨Ω',ms',Q,prob',I,law'⟩:=exists_family KiwiLean.P4a.Driving
  obtain ⟨θ,C,D,h,cp,_,rate,_,_⟩:=matched_positive_prefactors law law'
  exact ⟨θ,h,physical_floor_at_rate J law h.le cp rate⟩
#print axioms genuine_fixed_size_floor
end KiwiLean.R007.Gaussian
