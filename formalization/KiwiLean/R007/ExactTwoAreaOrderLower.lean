import KiwiLean.R007.ExactTwoAreaOrderUpper
/-! A uniformly positive true paired price just on a fixed central
side box supplies a positive lower bound at the double saddle.
Outside this box the two fixed-size prices need only be nonnegative. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.BlockFourier.Temperature
open Real MeasureTheory ProbabilityTheory Filter Set SideCLT PartitionSmooth
open scoped ENNReal NNReal Topology
def boxTent (x:ℝ):ℝ:=max 0 (1-|x|)
private theorem boxTent_n (x:ℝ):0≤boxTent x:=le_max_left ..
private theorem boxTent_u (x:ℝ):boxTent x≤1:=max_le zero_le_one (sub_le_self _ (abs_nonneg _))
private theorem boxTent_c:Continuous boxTent:=by unfold boxTent;fun_prop
def softPair (n d e:ℕ):ℝ:=boxTent (loc (temperature n) d)*boxTent (loc (temperature n) e)
private theorem soft_bounds (n d e:ℕ):0≤softPair n d e ∧ softPair n d e≤1:=
  ⟨mul_nonneg (boxTent_n _) (boxTent_n _),(mul_le_mul (boxTent_u _) (boxTent_u _) (boxTent_n _) zero_le_one).trans_eq (one_mul _)⟩
theorem soft_pair_integral (n:ℕ):Integrable (gridPair (temperature_pos n) (softPair n)) (volume.prod volume):=by
  let p:=temperature_pos n
  apply ((dequantized_integrable p).mul_prod (dequantized_integrable p)).mono' (gridPair_meas _ _).aestronglyMeasurable
  apply ae_of_all;intro z
  let d:=fun x=> dequantized (temperature n) p x
  have P:=soft_bounds n (indexedSide (temperature n) z.1) (indexedSide (temperature n) z.2)
  change ‖d z.1*(d z.2*_)‖≤d z.1*d z.2
  rw [Real.norm_of_nonneg (mul_nonneg (dequantized_nonneg p _) (mul_nonneg (dequantized_nonneg p _) P.1))]
  exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_right (dequantized_nonneg p _) P.2) (dequantized_nonneg p _)
theorem soft_box_positive_mass :
    ∃v:ℝ,0<v ∧ ∀ᶠ n in atTop,v≤∫z,gridPair (temperature_pos n) (softPair n) z ∂(volume.prod volume):=by
  let g:=fun x:ℝ=>sideDensity x*boxTent x
  have i0:Integrable sideDensity:=Integrable.of_integral_ne_zero (sideDensity_integral ▸ one_ne_zero)
  have ig:Integrable g:=i0.mul_bdd boxTent_c.aestronglyMeasurable (ae_of_all _ fun x=>by rw[Real.norm_of_nonneg (boxTent_n _)];exact boxTent_u x)
  have cg:Continuous g:=(show Continuous sideDensity by unfold sideDensity;fun_prop).mul boxTent_c
  have pos:0<∫x,g x:=by
    apply integral_pos_of_integrable_nonneg_nonzero (x:=(0:ℝ)) cg ig (fun x=>mul_nonneg (sideDensity_nonneg _) (boxTent_n _))
    simp [g,sideDensity,boxTent,Real.sqrt_ne_zero'.mpr Real.pi_pos]
  let v:= (∫x,g x)*(∫x,g x)
  have vp:0<v:=mul_pos pos pos
  have T:=polynomial_joint_saddle softPair (fun x y=>boxTent x*boxTent y) (fun n d e=>(soft_bounds n d e).1)
     (fun n=>⟨1,fun d e=>(soft_bounds n d e).2⟩) 0 zero_le_one
     (.of_forall fun n d e=>by simpa only[pow_zero,mul_one] using (soft_bounds n d e).2)
     (fun x y=>(boxTent_c.continuousAt.tendsto.comp (indexedSide_loc _ temperature_pos temperature_large x)).mul
       (boxTent_c.continuousAt.tendsto.comp (indexedSide_loc _ temperature_pos temperature_large y)))
  have eq:(∫z:ℝ×ℝ,sideDensity z.1*(sideDensity z.2*(boxTent z.1*boxTent z.2)) ∂(volume.prod volume))=v:=by
    have H(z:ℝ×ℝ):sideDensity z.1*(sideDensity z.2*(boxTent z.1*boxTent z.2))=g z.1*g z.2:=by dsimp only[g];ring
    simp_rw[H];exact integral_prod_mul _ _
  rw [eq] at T
  refine ⟨v/2,half_pos vp,?_⟩; filter_upwards [T.eventually (lt_mem_nhds (half_lt_self vp))] with n hn
  rw [exact_gridPair (temperature_pos n) (softPair n) (fun d e=>(soft_bounds n d e).1) (fun d e=>(soft_bounds n d e).2)]
  exact hn.le
theorem actual_paired_numerator_lower (θ:ℝ){c:ℝ}(cp:0<c)
    (floor:∀ᶠ n in atTop,∀d e,|loc (temperature n) d|≤1→|loc (temperature n) e|≤1→c≤trueScaledPair θ n d e):
    ∃U:ℝ,0<U ∧ ∀ᶠ n in atTop,U≤twoSideScale θ n*orderedRaw (originalTilt n) n:=by
  obtain ⟨v,vp,H⟩:=soft_box_positive_mass
  refine ⟨c*v,mul_pos cp vp,?_⟩
  filter_upwards [H,floor] with n hn qn
  have comp(d e):c*softPair n d e≤trueScaledPair θ n d e:=by
    have nn:0≤trueScaledPair θ n d e:=mul_nonneg (mul_nonneg (rpow_nonneg (temperature_pos n).le _) (sq_nonneg _)) ENNReal.toReal_nonneg
    by_cases D:|loc (temperature n) d|≤1
    · by_cases E:|loc (temperature n) e|≤1
      · exact (mul_le_of_le_one_right cp.le (soft_bounds n d e).2).trans (qn d e D E)
      · simpa only[softPair,boxTent,max_eq_left (sub_nonpos.mpr (le_of_not_ge E)),mul_zero] using nn
    · simpa only[softPair,boxTent,max_eq_left (sub_nonpos.mpr (le_of_not_ge D)),zero_mul,mul_zero] using nn
  rw[genuine_two_area_integral]
  apply (mul_le_mul_of_nonneg_left hn cp.le).trans
  rw [←integral_const_mul]
  apply integral_mono ((soft_pair_integral n).const_mul _) (actual_raw_grid_integrable θ n)
  intro z
  change c*(_*(_*softPair n _ _))≤_*(_*trueScaledPair θ n _ _)
  rw[mul_left_comm c _,mul_left_comm c _]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (comp _ _) (dequantized_nonneg _ _)) (dequantized_nonneg _ _)
#print axioms actual_paired_numerator_lower
end KiwiLean.R007.BlockFourier.Temperature
