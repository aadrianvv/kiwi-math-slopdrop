import KiwiLean.R007.ExactPooledOrderTransfer
import KiwiLean.R007.ExactRankedOnePart
/-! Quantitative deconditioning with no assumed sharp ordinary coefficient:
a positive finite envelope survives pooling, integer-size normalization,
and division by the adjacent-size partition count. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.PartitionSmooth
open MeasureTheory ProbabilityTheory Filter Real Switch SideCLT BlockFourier BlockFourier.Temperature
open scoped ENNReal Topology

theorem order_congr {f g:ℕ→ℝ}(h:PositiveOrder f)(eq:f=ᶠ[atTop]g):PositiveOrder g:=by
  obtain ⟨l,lp,u,up,B⟩:=h;exact ⟨l,lp,u,up,B.mp (eq.mono fun _ e H=>e ▸ H)⟩

theorem order_mul_poslimit {f g:ℕ→ℝ}{c:ℝ}(h:PositiveOrder f)(cp:0<c)(L:Tendsto g atTop (𝓝 c)):
    PositiveOrder (fun n=>f n*g n):=by
  obtain ⟨l,lp,u,up,B⟩:=h
  refine ⟨l*(c/2),by positivity,u*(2*c),by positivity,?_⟩
  filter_upwards [B,L.eventually (Ioo_mem_nhds (show c/2<c by linarith) (show c<2*c by linarith))] with n b q
  exact ⟨mul_le_mul b.1 q.1.le (by positivity) (lp.le.trans b.1),
         mul_le_mul b.2 q.2.le (le_trans (by positivity) q.1.le) up.le⟩

theorem pooled_original_uniform_order (θ:ℝ)(P:PositiveOrder (fun n=>pooledScale θ n*twoAll (originalTilt n) n)):
    PositiveOrder (fun n:ℕ=>(n:ℝ)^(θ/2)/total n*((good n+(originalTilt n:ℝ)*good (n+1))/(1+(originalTilt n:ℝ)))):=by
  let c:=continuumArea b^(θ/2)
  have cp:0<c:=Real.rpow_pos_of_pos continuum_area_at_center_pos _
  let den:=fun n=>originalScale n*(boltzLaw (originalTilt n)).real (atArea n)*(1+(originalTilt n:ℝ))
  have D:Tendsto den atTop (𝓝 (normalizerPrice*(1+1))):=original_exact_size_price.mul
    ((tendsto_const_nhds (x:=(1:ℝ))).add original_fugacity_tendsto)
  have dp:0<normalizerPrice*(1+1):=mul_pos SideCLT.normalizer_pos (by norm_num)
  apply order_congr (order_mul_poslimit P (div_pos cp dp) ((tendsto_const_nhds (x:=c)).div D dp.ne'))
  filter_upwards [eventually_gt_atTop 0] with n np
  have S:=scale_pos_of_integer n
  have A:0<(boltzLaw (originalTilt n)).real (atArea n):=by
    rw [actual_area_count];exact div_pos (mul_pos (total_pos n) (pow_pos (originalTilt n).property.1 _)) (KiwiLean.R007.normalizer_pos _)
  have Q:0<1+(originalTilt n:ℝ):=by linarith [(originalTilt n).property.1]
  have C:=literal_pooled_coefficient (originalTilt n) n
  change twoAll (originalTilt n) n/((boltzLaw (originalTilt n)).real (atArea n)*(1+(originalTilt n:ℝ)))=_ at C
  rw [true_temperature_power n np]
  change ((temperature n)^θ*originalScale n*twoAll (originalTilt n) n)*(c/den n)=
    c*(temperature n)^θ/total n*((good n+(originalTilt n:ℝ)*good (n+1))/(1+(originalTilt n:ℝ)))
  rw [show c*(temperature n)^θ/total n*((good n+(originalTilt n:ℝ)*good (n+1))/(1+(originalTilt n:ℝ)))=
      c*(temperature n)^θ*(((good n+(originalTilt n:ℝ)*good (n+1))/(1+(originalTilt n:ℝ)))/total n) by ring,←C]
  dsimp only [den];field_simp [S.ne',A.ne',Q.ne']

theorem positive_unpool_bracket (g a w:ℕ→ℝ)(pos:∀j,0<j→0<g j)
    (bounds:∀j,0<j→a j≤w j ∧ w j≤a (j+1))
    (slow:Tendsto (fun j=>g (j+1)/g j) atTop (𝓝 1))(pool:PositiveOrder (fun j=>g j*w j)):
    PositiveOrder (fun j=>g j*a j):=by
  obtain ⟨l,lp,u,up,B⟩:=pool
  have lb:∀ᶠ n:ℕ in atTop,l/2≤g (n+1)*a (n+1):=by
    filter_upwards [B,slow.eventually (Ioi_mem_nhds (show (1:ℝ)/2<1 by norm_num)),eventually_gt_atTop 0] with n bn half np
    have q:=mul_le_mul bn.1 (le_of_lt half) (by norm_num : (0:ℝ)≤1/2) (lp.le.trans bn.1)
    calc l/2=l*(1/2):=by ring
         _≤(g n*w n)*(g (n+1)/g n):=q
         _=g (n+1)*w n:=by field_simp [(pos n np).ne']
         _≤g (n+1)*a (n+1):=mul_le_mul_of_nonneg_left (bounds n np).2 (pos _ (by omega)).le
  obtain ⟨N,hN⟩:=eventually_atTop.1 lb
  refine ⟨l/2,by positivity,u,up,?_⟩
  filter_upwards [eventually_ge_atTop (N+1),B] with n hn bn
  have e:n-1+1=n:=by omega
  have L:=hN (n-1) (by omega);rw [e] at L
  exact ⟨L,(mul_le_mul_of_nonneg_left (bounds n (by omega)).1 (pos _ (by omega)).le).trans bn.2⟩

theorem physical_conjugate_order (θ:ℝ)(H:OrdinaryCoreOrder θ):
    PositiveOrder (fun n:ℕ=>(n:ℝ)^(θ/2)*(conjugateProbability n).toReal):=by
  let q:=fun n:ℕ=>(originalTilt n:ℝ)
  let a:=θ/2
  let g:=fun n:ℕ=>(n:ℝ)^a/total n
  let w:=fun n:ℕ=>(good n+q n*good (n+1))/(1+q n)
  have p (n:ℕ)(h:0<n):0<g n:=div_pos (Real.rpow_pos_of_pos (by exact_mod_cast h) _) (total_pos n)
  have e (n:ℕ)(h:0<n):good n≤w n ∧ w n≤good (n+1):=by
    have B:good n≤good (n+1):=by unfold good;exact_mod_cast conjugate_count_step n h
    have qp:0≤q n:=(originalTilt n).property.1.le
    have D:0<1+q n:=by linarith
    constructor
    · apply (le_div_iff₀ D).mpr;linarith only[mul_le_mul_of_nonneg_left B qp]
    · apply (div_le_iff₀ D).mpr;linarith only[B]
  have slow:Tendsto (fun n=>g (n+1)/g n) atTop (𝓝 1):=by
    have L:=(power_ratio a).mul adjacent_count_ratio
    simp only [mul_one] at L
    apply L.congr';filter_upwards with n
    dsimp [g];simp only [div_eq_mul_inv,mul_inv_rev,inv_inv];ring
  have B:=positive_unpool_bracket g good w p e slow (pooled_original_uniform_order θ (pooled_order_from_true_ordinary θ H))
  apply order_congr B
  filter_upwards with n;rw [good_eq_price];dsimp only [g,a];ring

theorem first_two_fixed_size_order (θ:ℝ)(H:OrdinaryCoreOrder θ):
    PositiveOrder (fun n:ℕ=>(n:ℝ)^(θ/2)*(conjugateProbability n).toReal) ∧
    PositiveOrder (fun n:ℕ=>((2*n:ℕ):ℝ)^(θ/2)*(graphicalProbability (2*n)).toReal):=by
  have E:=physical_conjugate_order θ H
  refine ⟨E,?_⟩
  let G:=fun n:ℕ=>(graphicalProbability (2*n)).toReal
  let F:=fun n:ℕ=>(conjugateProbability (2*n)).toReal
  have R:Tendsto (fun n=>G n/F n) atTop (𝓝 1):=graphical_among_conjugate
  have twice:Tendsto (fun n:ℕ=>2*n) atTop atTop:=by
    apply tendsto_atTop.mpr;intro b;filter_upwards [eventually_ge_atTop b] with n hn;omega
  obtain ⟨l,lp,u,up,B⟩:=E
  have T:PositiveOrder (fun n:ℕ=>((2*n:ℕ):ℝ)^(θ/2)*F n):=⟨l,lp,u,up,twice.eventually B⟩
  apply order_congr (order_mul_poslimit T zero_lt_one R)
  filter_upwards [R.eventually_ne one_ne_zero] with n nz
  have nonzero: F n≠0:=(div_ne_zero_iff.mp nz).2
  change (((2*n:ℕ):ℝ)^(θ/2)*F n)*(G n/F n)=((2*n:ℕ):ℝ)^(θ/2)*G n
  field_simp [nonzero]
#print axioms first_two_fixed_size_order
end KiwiLean.R007.PartitionSmooth
