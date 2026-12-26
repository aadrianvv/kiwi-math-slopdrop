import KiwiLean.R007.ExactJointRankedTop
import KiwiLean.R007.ExactOriginalPartitionOrder
/-! Deconditioning the actual two-area ordered numerator at sharp order,
without assuming a leading coefficient. The uniform pair tie is retained
and is superpolynomially small. The comparison/graphical ratio then has
strictly positive finite bounds at the SAME rate. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.PartitionSmooth
open MeasureTheory ProbabilityTheory Filter Real Switch SideCLT BlockFourier BlockFourier.Temperature Set
open scoped ENNReal Topology

theorem pair_raw_to_ordered_order (θ:ℝ)
    (H:PositiveOrder (fun n=>twoSideScale θ n*orderedRaw (originalTilt n) n)):
    PositiveOrder (fun n:ℕ=>(n:ℝ)^θ*(orderedProbability n).toReal):=by
  let c:=continuumArea b^θ
  have cp:0<c:=Real.rpow_pos_of_pos continuum_area_at_center_pos _
  let den:=fun n=>(originalScale n*(boltzLaw (originalTilt n)).real (atArea n))^2
  have D:Tendsto den atTop (𝓝 (normalizerPrice^2)):=original_exact_size_price.pow 2
  have dp:0<normalizerPrice^2:=pow_pos SideCLT.normalizer_pos _
  apply order_congr (order_mul_poslimit H (div_pos cp dp) ((tendsto_const_nhds (x:=c)).div D dp.ne'))
  filter_upwards [eventually_gt_atTop 0] with n hn
  have P:0<originalScale n:=scale_pos_of_integer n
  have A:0<(boltzLaw (originalTilt n)).real (atArea n):=by
    rw [actual_area_count]
    exact div_pos (mul_pos (total_pos n) (pow_pos (originalTilt n).property.1 _)) (KiwiLean.R007.normalizer_pos _)
  have W:=true_temperature_power n hn (2*θ)
  rw [show (2*θ)/2=θ by ring] at W
  rw [W,ordered_raw_identity]
  dsimp only [twoSideScale,c,den,Pi.div_apply]
  field_simp [P.ne',A.ne']

theorem ordered_to_comparable_order (θ:ℝ)
    (H:PositiveOrder (fun n:ℕ=>(n:ℝ)^θ*(orderedProbability n).toReal)):
    PositiveOrder (fun n:ℕ=>(n:ℝ)^θ*(comparableProbability n).toReal):=by
  obtain ⟨l,lp,u,up,B⟩:=H
  refine ⟨l,lp,2*u,by positivity,?_⟩
  have negligible:=superpolynomial_ties θ
  filter_upwards [B,negligible.eventually (Iio_mem_nhds lp)] with n b q
  have q0:0≤(n:ℝ)^θ/total n:=div_nonneg (Real.rpow_nonneg (Nat.cast_nonneg n) _) (total_pos n).le
  rw [true_compare_linear]
  have E:(n:ℝ)^θ*(2*(orderedProbability n).toReal-1/total n)=
      2*((n:ℝ)^θ*(orderedProbability n).toReal)-(n:ℝ)^θ/total n:=by ring
  rw [E]
  exact ⟨by linarith only [b.1,q],by linarith only [b.2,q0]⟩

theorem pair_raw_to_comparable_order (θ:ℝ)
    (H:PositiveOrder (fun n=>twoSideScale θ n*orderedRaw (originalTilt n) n)):
    PositiveOrder (fun n:ℕ=>(n:ℝ)^θ*(comparableProbability n).toReal):=
  ordered_to_comparable_order θ (pair_raw_to_ordered_order θ H)

theorem comparable_graphical_ratio_order (θ:ℝ)
    (hc:PositiveOrder (fun n:ℕ=>(n:ℝ)^θ*(comparableProbability n).toReal))
    (hg:PositiveOrder (fun n:ℕ=>((2*n:ℕ):ℝ)^(θ/2)*(graphicalProbability (2*n)).toReal)):
    PositiveOrder (fun n:ℕ=>(comparableProbability (2*n)).toReal/((graphicalProbability (2*n)).toReal)^2):=by
  let c:=fun n:ℕ=>((2*n:ℕ):ℝ)^θ*(comparableProbability (2*n)).toReal
  let g:=fun n:ℕ=>((2*n:ℕ):ℝ)^(θ/2)*(graphicalProbability (2*n)).toReal
  have twice:Tendsto (fun n:ℕ=>2*n) atTop atTop:=by
    apply tendsto_atTop.mpr;intro b;filter_upwards [eventually_ge_atTop b] with n hn;omega
  obtain ⟨l,lp,u,up,A⟩:=hc
  obtain ⟨a,ap,b,bp,B⟩:=hg
  have C:∀ᶠ n in atTop,l≤c n ∧ c n≤u:=twice.eventually A
  have G:∀ᶠ n in atTop,a≤g n ∧ g n≤b:=B
  have H:PositiveOrder (fun n=>c n/(g n)^2):=by
    refine ⟨l/b^2,by positivity,u/a^2,by positivity,?_⟩
    filter_upwards [C,G] with n cn gn
    have g0:0<g n:=ap.trans_le gn.1
    have lower:a^2≤(g n)^2:=pow_le_pow_left₀ ap.le gn.1 _
    have upper:(g n)^2≤b^2:=pow_le_pow_left₀ g0.le gn.2 _
    exact ⟨(div_le_div_of_nonneg_left lp.le (pow_pos g0 _) upper).trans
      (div_le_div_of_nonneg_right cn.1 (sq_nonneg _)),
      (div_le_div_of_nonneg_right cn.2 (sq_nonneg _)).trans (div_le_div_of_nonneg_left up.le (pow_pos ap _) lower)⟩
  apply order_congr H
  filter_upwards [eventually_gt_atTop 0,G] with n hn gn
  have X:0<((2*n:ℕ):ℝ):=by exact_mod_cast (show 0<2*n by omega)
  have xp:((2*n:ℕ):ℝ)^(θ/2)≠0:=(Real.rpow_pos_of_pos X _).ne'
  have gp:0<g n:=ap.trans_le gn.1
  have yp:(graphicalProbability (2*n)).toReal≠0:=(mul_ne_zero_iff.mp gp.ne').2
  change (((2*n:ℕ):ℝ)^θ*(comparableProbability (2*n)).toReal)/
    ((((2*n:ℕ):ℝ)^(θ/2)*(graphicalProbability (2*n)).toReal)^2)=_
  rw [mul_pow,←Real.rpow_natCast,←Real.rpow_mul X.le]
  rw [show (θ/2)*((2:ℕ):ℝ)=θ by norm_num]
  field_simp [(Real.rpow_pos_of_pos X θ).ne',yp]

theorem pair_order_and_ratio_at_rate {Ω:Type}[MeasurableSpace Ω]{P:Measure Ω}[IsProbabilityMeasure P]
    (J:Gaussian.Driving→ₗᵢ[ℝ]Lp ℝ 2 P)(law:∀u,HasLaw ⇑(J u) (gaussianReal 0 (‖u‖₊^2)) P)
    {θ D:ℝ}(hp:0≤θ)(dp:0<D)
    (rate:Tendsto (fun t=>exp (θ*t)*P.real {z|∀q:ℚ,J (Gaussian.interior t (KiwiLean.P4a.grid t q)) z≤0})
      atTop (𝓝 D))
    (H:PositiveOrder (fun n=>twoSideScale θ n*orderedRaw (originalTilt n) n)):
    PositiveOrder (fun n:ℕ=>(n:ℝ)^θ*(comparableProbability n).toReal) ∧
    PositiveOrder (fun n:ℕ=>(comparableProbability (2*n)).toReal/((graphicalProbability (2*n)).toReal)^2):=by
  have hc:=pair_raw_to_comparable_order θ H
  exact ⟨hc,comparable_graphical_ratio_order θ hc (fixed_size_order_at_actual_rate J law hp dp rate).2⟩

#print axioms pair_order_and_ratio_at_rate
end KiwiLean.R007.PartitionSmooth
