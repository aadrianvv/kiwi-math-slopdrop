import KiwiLean.R007.ExactAreaTaylor
/-! Full ordinary centered area MGF in the true Boltzmann model.
On the central-limit tilt scale the intermediate Gibbs variance
has exactly the same Riemann clock as the original temperature. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.BlockFourier.Temperature
open Real MeasureTheory ProbabilityTheory Filter Set Finset
open scoped ENNReal NNReal Topology

theorem physical_inverse_squeeze (M a z:ℕ→ℝ)(mp:∀n,0<M n)(pa:∀n,0<a n)
    (ht:Tendsto a atTop (𝓝 1))
    (inside:∀n,z n∈uIcc (-1/M n) (-1/(a n*M n))):
    (∀n, z n<0) ∧ Tendsto (fun n=>(-1/z n)/M n) atTop (𝓝 1):=by
  have neg n:z n<0:=(inside n).2.trans_lt (max_lt (div_neg_of_neg_of_pos (by norm_num) (mp n)) (div_neg_of_neg_of_pos (by norm_num) (mul_pos (pa n) (mp n))))
  refine ⟨neg,?_⟩
  have H n: z n*M n∈uIcc (-1:ℝ) (-1/a n):=by
    have X : (-1:ℝ)/M n*M n=-1 := by field_simp [(mp n).ne']
    have Y : (-1:ℝ)/(a n*M n)*M n=(-1:ℝ)/a n := by field_simp [(pa n).ne',(mp n).ne']
    obtain h|h:=Set.mem_uIcc.mp (inside n)
    · apply Set.mem_uIcc.mpr;left
      constructor
      · simpa only[X] using mul_le_mul_of_nonneg_right h.1 (mp n).le
      · simpa only[Y] using mul_le_mul_of_nonneg_right h.2 (mp n).le
    · apply Set.mem_uIcc.mpr;right
      constructor
      · simpa only[Y] using mul_le_mul_of_nonneg_right h.1 (mp n).le
      · simpa only[X] using mul_le_mul_of_nonneg_right h.2 (mp n).le
  have h:Tendsto (fun n=>(-1:ℝ)/a n) atTop (𝓝 (-1)):=by
    simpa only [Pi.div_def,div_one] using (tendsto_const_nhds (x:=(-1:ℝ))).div ht one_ne_zero
  have L:Tendsto (fun n=>z n*M n) atTop (𝓝 (-1)):=by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le
      (show Tendsto (fun n=>min (-1:ℝ) (-1/a n)) atTop (𝓝 (-1)) by simpa only [min_self] using (tendsto_const_nhds (x:=(-1:ℝ))).min h)
      (show Tendsto (fun n=>max (-1:ℝ) (-1/a n)) atTop (𝓝 (-1)) by simpa only [max_self] using (tendsto_const_nhds (x:=(-1:ℝ))).max h)
      (fun n=>(H n).1) (fun n=>(H n).2)
  have T: Tendsto (fun n=>(-1:ℝ)/(z n*M n)) atTop (𝓝 1):=by
    simpa only [Pi.div_def,div_self (by norm_num :(-1:ℝ)≠0)] using (tendsto_const_nhds (x:=(-1:ℝ))).div L (by norm_num)
  exact T.congr (fun n=>by ring)

theorem ordinary_true_area_mgf (M a:ℕ→ℝ) (d:ℕ→ℕ)(p:∀n,0<M n)(pa:∀n,0<a n)
    (ht:Tendsto M atTop atTop)(atone:Tendsto a atTop (𝓝 1))
    {b t:ℝ}(bp:0<b)(scale:Tendsto (fun n=>(d n:ℝ)/M n) atTop (𝓝 b))
    (test:Tendsto (fun n=>(-1/(a n*M n)-(-1/M n))*M n*sqrt (M n)) atTop (𝓝 t)):
    Tendsto (fun n=>∫v,exp ((-1/(a n*M n)-(-1/M n))*
      ((sizeOfArrays (d n) v:ℝ)-typicalArea (d n) (-1/M n))) ∂pairLaw (boltzTilt (M n) (p n)) (d n))
      atTop (𝓝 (exp (clock b*t^2))):=by
  choose z hz mgf using fun n=>finite_charge_mean_value (div_neg_of_neg_of_pos (by norm_num : (-1:ℝ)<0) (p n))
    (div_neg_of_neg_of_pos (by norm_num : (-1:ℝ)<0) (mul_pos (pa n) (p n))) (d n)
  obtain ⟨neg,rat⟩:=physical_inverse_squeeze M a z p pa atone hz
  let N:=fun n=>(-1:ℝ)/z n
  have np n:0<N n:=div_pos_of_neg_of_neg (by norm_num) (neg n)
  have large:Tendsto N atTop atTop:=by
    refine (rat.pos_mul_atTop zero_lt_one ht).congr (fun n=>?_ )
    dsimp only[N];field_simp [(p n).ne']
  have ds:Tendsto (fun n=>(d n:ℝ)/N n) atTop (𝓝 b):=by
    have H:=scale.div rat one_ne_zero
    simp only [div_one] at H
    exact H.congr (fun n=>by change ((d n:ℝ)/M n)/((-1/z n)/M n)=(d n:ℝ)/(-1/z n);field_simp [(p n).ne',(neg n).ne])
  have clk:=true_clock_limit N np large d bp ds
  have H:=((clk.mul (rat.pow 3)).mul (test.pow 2))
  simp only [one_pow,mul_one] at H
  have E: Tendsto (fun n=>exp (((∑i∈range (d n),cellSD (((i:ℝ)+1)/N n)^2)/N n)*
      (((N n/M n)^3)*((-1/(a n*M n)-(-1/M n))*M n*sqrt (M n))^2))) atTop (𝓝 (exp (clock b*t^2))):=by
    simpa only[Pi.mul_def,Pi.pow_def,Function.comp_def,mul_assoc] using continuous_exp.continuousAt.tendsto.comp H
  refine E.congr (fun n=>?_ )
  have Mg := mgf n
  change (∫ v, exp ((-1/(a n*M n)-(-1/M n))*((sizeOfArrays (d n) v:ℝ)-typicalArea (d n) (-1/M n))) ∂pairLaw (boltzTilt (M n) (p n)) (d n)) = _ at Mg
  rw [Mg]
  congr 1
  have Z:z n=-1/N n:=by dsimp only[N];field_simp
  rw [Z,second_clock _ (np n)]
  rw [mul_pow,mul_pow, sq_sqrt (p n).le]
  field_simp [(np n).ne',(p n).ne']

#print axioms ordinary_true_area_mgf
end KiwiLean.R007.BlockFourier.Temperature
