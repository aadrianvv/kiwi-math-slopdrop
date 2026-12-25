import KiwiLean.R007.ExactJointRankedTop
/-! An actual polynomial two-side price is uniformly integrable on
the double Durfee mesh. This order bound does not presuppose a local
limit or the existence of the sought leading coefficient. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.BlockFourier.Temperature
open Real MeasureTheory ProbabilityTheory Filter Set SideCLT PartitionSmooth
open scoped ENNReal NNReal Topology
def rawGrid (θ:ℝ)(n:ℕ):ℝ×ℝ→ℝ:=gridPair (temperature_pos n) (trueScaledPair θ n)
theorem raw_grid_nonneg (θ:ℝ)(n:ℕ)(z:ℝ×ℝ):0≤rawGrid θ n z:=by
  let p:=temperature_pos n
  exact mul_nonneg (dequantized_nonneg p _) (mul_nonneg (dequantized_nonneg p _)
    (mul_nonneg (mul_nonneg (rpow_nonneg p.le _) (sq_nonneg _)) ENNReal.toReal_nonneg))
theorem actual_raw_grid_integrable (θ:ℝ)(n:ℕ):Integrable (rawGrid θ n) (volume.prod volume):=by
  let s:=twoSideScale θ n
  let M:=temperature n;let p:0<M:=temperature_pos n
  have B(d e:ℕ):trueScaledPair θ n d e≤s:=by
    apply mul_le_of_le_one_right (mul_nonneg (rpow_nonneg p.le _) (sq_nonneg _))
    exact measureReal_le_one
  apply (((dequantized_integrable p).mul_prod (dequantized_integrable p)).mul_const s).mono' (gridPair_meas ..).aestronglyMeasurable
  apply ae_of_all;intro z
  change ‖rawGrid θ n z‖≤_
  rw [Real.norm_of_nonneg (raw_grid_nonneg θ n z)]
  change dequantized M p z.1*(dequantized M p z.2*_)≤(dequantized M p z.1*dequantized M p z.2)*s
  rw[mul_assoc]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (B _ _) (dequantized_nonneg p _)) (dequantized_nonneg p _)
theorem genuine_two_area_integral (θ:ℝ)(n:ℕ):
    twoSideScale θ n*orderedRaw (originalTilt n) n=∫z,rawGrid θ n z ∂(volume.prod volume):=by
  let w:=fun d:ℕ=>(sideLaw (originalTilt n)).real {d}
  let P:=fun d e:ℕ=>(sidePairPrice (originalTilt n) d e n).toReal
  let s:=twoSideScale θ n
  have sp:0≤s:=mul_nonneg (rpow_nonneg (temperature_pos n).le _) (sq_nonneg _)
  have non(d e:ℕ):0≤trueScaledPair θ n d e:=mul_nonneg sp ENNReal.toReal_nonneg
  have bound(d e:ℕ):trueScaledPair θ n d e≤s:=mul_le_of_le_one_right sp (show P d e≤1 from measureReal_le_one)
  rw [rawGrid,exact_gridPair _ _ non bound,orderedRaw,pair_gibbs_numerator,←tsum_mul_left]
  symm
  apply tsum_congr;intro d
  change w d*∑'e,w e*(s*P d e)=s*(w d*∑'e,w e*P d e)
  rw [mul_left_comm s (w d)]
  apply congrArg ((w d)*·);rw [←tsum_mul_left]
  apply tsum_congr;intro e;ring

theorem paired_grid_domination (θ:ℝ)(k:ℕ){K:ℝ}(kp:0≤K)(poly:JointPolynomialBound θ k K):
    ∃ H : ℝ × ℝ → ℝ, Integrable H (volume.prod volume) ∧
      ∀ᶠ n in atTop, ∀ z, rawGrid θ n z ≤ H z := by
  obtain ⟨C,cp,cb⟩:=side_density_global_bound temperature_pos temperature_large
  let A:=fun x:ℝ=>(C*polyFee k)*exp (-(1/16:ℝ)*x^2)
  let H:=fun z:ℝ×ℝ=>K*(A z.1*A z.2)
  have I:Integrable A:=(integrable_exp_neg_mul_sq (show 0<(1/16:ℝ) by norm_num)).const_mul _
  have IH:Integrable H (volume.prod volume):=(I.mul_prod I).const_mul _
  refine ⟨H,IH,?_⟩
  filter_upwards [poly,cb,temperature_large.eventually_ge_atTop 1] with n hn cn big z
  let D:=fun x=>dequantized (temperature n) (temperature_pos n) x
  let v:=fun x:ℝ=>(1+|loc (temperature n) (indexedSide (temperature n) x)|)^k
  have S(x:ℝ):D x*v x≤A x:=atom_weight_domination (temperature_pos n) big cp.le cn k x
  have D0(x:ℝ):0≤D x:=dequantized_nonneg _ _
  have V0(x:ℝ):0≤v x:=by dsimp only[v];positivity
  have A0(x:ℝ):0≤A x:=by dsimp only[A,polyFee];positivity
  change D z.1*(D z.2*trueScaledPair θ n _ _)≤_
  calc _≤ D z.1*(D z.2*(K*v z.1*v z.2)):=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hn _ _) (D0 _)) (D0 _)
       _=K*((D z.1*v z.1)*(D z.2*v z.2)):=by ring
       _≤_:=mul_le_mul_of_nonneg_left (mul_le_mul (S _) (S _) (mul_nonneg (D0 _) (V0 _)) (A0 _)) kp
#print axioms paired_grid_domination

theorem actual_paired_numerator_upper (θ:ℝ)(k:ℕ){K:ℝ}(kp:0≤K)(poly:JointPolynomialBound θ k K):
    ∃U:ℝ,0<U ∧ ∀ᶠ n in atTop,twoSideScale θ n*orderedRaw (originalTilt n) n≤U:=by
  obtain ⟨H,IH,cap⟩ := paired_grid_domination θ k kp poly
  let U := ∫ z,H z ∂(volume.prod volume)
  refine ⟨|U|+1,by positivity,?_⟩
  filter_upwards [cap] with n hn
  rw [genuine_two_area_integral]
  exact (integral_mono (actual_raw_grid_integrable θ n) IH hn).trans
    (by change U ≤ _; linarith only [le_abs_self U])
#print axioms actual_paired_numerator_upper
end KiwiLean.R007.BlockFourier.Temperature
