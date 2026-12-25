import KiwiLean.R007.ExactPhysicalOrderUnpool
/-! One positive power envelope, with the exponent of the genuine finite
continuous reference and no assumption on a leading coefficient, is
enough for both literal uniform fixed-integer-size partition orders. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.BlockFourier.Temperature
open Real MeasureTheory ProbabilityTheory Filter Set SideCLT
open scoped ENNReal NNReal Topology

theorem ordinary_core_of_side_order (θ:ℝ)(ht:0≤θ)(l u:ℝ)(lp:0<l)(up:0<u)
    (H:∀ᶠ d:ℕ in atTop, ∀M:ℝ, ∀p:0<M, (d:ℝ)≤M →
      l≤((d:ℝ)+1)^θ*(pairLaw (boltzTilt M p) d).real (event d) ∧
        ((d:ℝ)+1)^θ*(pairLaw (boltzTilt M p) d).real (event d)≤u):OrdinaryCoreOrder θ:=by
  obtain ⟨D,hD⟩:=eventually_atTop.1 H
  have bp:0<b:=Real.log_pos (by norm_num)
  have bu:b<1:=(Real.log_lt_iff_lt_exp (by norm_num : (0:ℝ)<2)).mpr (by
    linarith only [Real.add_one_lt_exp (by norm_num : (1:ℝ)≠0)])
  let ε:=min (b/2) ((1-b)/2)
  have ep:0<ε:=lt_min (half_pos bp) (half_pos (sub_pos.mpr bu))
  have lp':0<(1/2:ℝ)^θ:=Real.rpow_pos_of_pos (by norm_num) _
  have up':0<(2/b)^θ:=Real.rpow_pos_of_pos (div_pos (by norm_num) bp) _
  refine ⟨ε,ep,(1/2:ℝ)^θ*l,mul_pos lp' lp,(2/b)^θ*u,mul_pos up' up,?_⟩
  have db:Tendsto (fun n=>(b/2)*temperature n) atTop atTop:=
    temperature_large.const_mul_atTop (half_pos bp)
  filter_upwards [db.eventually (eventually_ge_atTop (D:ℝ)),temperature_large.eventually (eventually_ge_atTop (1:ℝ))] with n big one
  intro d close
  have mp:=temperature_pos n
  have lo:b/2<(d:ℝ)/temperature n:=by linarith only[(abs_lt.mp close).1,min_le_left (b/2) ((1-b)/2)]
  have hi:(d:ℝ)/temperature n<1:=by linarith only[(abs_lt.mp close).2,min_le_right (b/2) ((1-b)/2),bu]
  have dlo: b/2*temperature n<(d:ℝ):=(lt_div_iff₀ mp).mp lo
  have dhi:(d:ℝ)≤temperature n:=by simpa only[one_mul] using ((div_lt_iff₀ mp).mp hi).le
  have dd:D≤d:=by exact_mod_cast big.trans dlo.le
  have A:=hD d dd (temperature n) mp dhi
  have dp:0<(d:ℝ)+1:=by positivity
  have low:1/2≤temperature n/((d:ℝ)+1):=by apply (le_div_iff₀ dp).mpr;linarith
  have high:temperature n/((d:ℝ)+1)≤2/b:=by
    apply (div_le_div_iff₀ dp bp).mpr;nlinarith only[dlo]
  have lc:=Real.rpow_le_rpow (by norm_num : (0:ℝ)≤1/2) low ht
  have uc:=Real.rpow_le_rpow (div_nonneg mp.le dp.le) high ht
  have S:0≤((d:ℝ)+1)^θ*(pairLaw (boltzTilt (temperature n) mp) d).real (event d):=
    mul_nonneg (Real.rpow_nonneg dp.le _) measureReal_nonneg
  have id:(temperature n/((d:ℝ)+1))^θ*(((d:ℝ)+1)^θ*(pairLaw (boltzTilt (temperature n) mp) d).real (event d))
      =(temperature n)^θ*trueSign n d:=by
    rw [Real.div_rpow mp.le dp.le]
    change _ = (temperature n)^θ*(pairLaw (boltzTilt (temperature n) mp) d).real (event d)
    field_simp [(Real.rpow_pos_of_pos dp θ).ne']
  rw [←id]
  exact ⟨mul_le_mul lc A.1 lp.le (Real.rpow_nonneg (div_nonneg mp.le dp.le) _),
         mul_le_mul uc A.2 S up'.le⟩

theorem original_partition_order_from_gibbs_order (θ:ℝ)(ht:0≤θ)(l u:ℝ)(lp:0<l)(up:0<u)
    (H:∀ᶠ d:ℕ in atTop, ∀M:ℝ, ∀p:0<M, (d:ℝ)≤M →
      l≤((d:ℝ)+1)^θ*(pairLaw (boltzTilt M p) d).real (event d) ∧
        ((d:ℝ)+1)^θ*(pairLaw (boltzTilt M p) d).real (event d)≤u):
    PositiveOrder (fun n:ℕ=>(n:ℝ)^(θ/2)*(conjugateProbability n).toReal) ∧
    PositiveOrder (fun n:ℕ=>((2*n:ℕ):ℝ)^(θ/2)*(graphicalProbability (2*n)).toReal):=
  PartitionSmooth.first_two_fixed_size_order θ (ordinary_core_of_side_order θ ht l u lp up H)
#print axioms original_partition_order_from_gibbs_order
end KiwiLean.R007.BlockFourier.Temperature
