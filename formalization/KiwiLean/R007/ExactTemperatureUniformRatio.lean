import KiwiLean.R007.ExactTemperatureScale
import KiwiLean.R007.ExactTemperaturePolynomialFloor
import KiwiLean.R007.ExactTemperatureFeeLimits
import KiwiLean.R007.ExactTemperatureRatio
/-! Genuine all-cut sign survival is multiplicatively insensitive to a
central-limit scale temperature tilt. The events here are the original
two independent finite Boltzmann wings, not Gaussian proxy events. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.BlockFourier.Temperature
open Real MeasureTheory ProbabilityTheory Filter Set KiwiLean.R007.Switch
open scoped ENNReal NNReal Topology

theorem scalar_scale_floor {M B:ℝ} {d R K:ℕ}(p:0<M)(pb:0<B)(pr:0<R)(pk:0<K)
    (kb:6*B^2≤K)(du:(d:ℝ)≤B*(R:ℝ)^12)(mu:M≤B*(R:ℝ)^12):
    1/(2*(1+(K:ℝ)*(R:ℝ)^24))≤signPrice p d:=by
  let L:=K*R^24
  have lp:0<L:=Nat.mul_pos pk (Nat.pow_pos pr)
  have f:2*((d:ℝ)^2+2*d*M)≤(L:ℝ):=by
    have A:=mul_le_mul du du (Nat.cast_nonneg (α:=ℝ) d) (by positivity)
    have D:=mul_le_mul du mu p.le (by positivity)
    have B':=mul_le_mul_of_nonneg_right kb (show (0:ℝ)≤(R:ℝ)^24 by positivity)
    dsimp only [L];push_cast
    nlinarith only[A,D,B']
  have T:=quadratic_price_floor p lp f
  change 1/2≤(1+(L:ℝ))*signPrice p d at T
  apply (div_le_iff₀ (by positivity)).mpr
  dsimp only [L] at T;push_cast at T
  linarith only[T]

theorem actual_ratio_at_scale {ι:Type*} {l:Filter ι}
    (M a:ι→ℝ) (d R:ι→ℕ)(p:∀i,0<M i)(pa:∀i,0<a i)(ht:Tendsto R l atTop)
    {A B b c:ℝ}(pA:0≤A)(pB:0<B)(pc:0<c)
    (geometry:∀ᶠ i in l, 1/2≤a i ∧ a i≤2 ∧ (d i:ℝ)/M i≤b ∧ (d i:ℝ)/(a i*M i)≤b ∧
      (d i:ℝ)≤B*(R i:ℝ)^12 ∧ c*(R i:ℝ)^12≤d i ∧ M i≤B*(R i:ℝ)^12 ∧ |a i-1|≤A/(R i:ℝ)^6):
    Tendsto (fun i=>signPrice (mul_pos (pa i) (p i)) (d i)/signPrice (p i) (d i)) l (𝓝 1):=by
  obtain ⟨K,hK⟩:=exists_nat_gt (6*B^2)
  have kp:0<K:=by
    have q:=lt_of_le_of_lt (by positivity:0≤6*B^2) hK
    exact_mod_cast q
  let r:=fun i:ι=>(R i:ℝ)
  let f:=fun i=>1/(2*(1+(K:ℝ)*(r i)^24))
  let C:=8*(exp b+1)*A*B
  have rt:Tendsto r l atTop:=tendsto_natCast_atTop_atTop.comp ht
  have v (F:ℝ→ℝ) (v0:Tendsto F atTop (𝓝 0)) (v24:Tendsto (fun z:ℝ=>z^(24:ℕ)*F z) atTop (𝓝 0)):
      Tendsto (fun i=>F (r i)/f i) l (𝓝 0):=by
    have h:=(v0.comp rt).add ((v24.comp rt).const_mul (K:ℝ))
    have q:=h.const_mul (2:ℝ)
    simp only [mul_zero,add_zero] at q
    refine q.congr (fun i=>?_ )
    dsimp only [f,Function.comp_def]
    simp only [div_eq_mul_inv,one_mul,inv_inv];ring
  have t0:Tendsto (polyError A B b) atTop (𝓝 0):=by
    unfold polyError
    simpa only [C,rpow_zero,one_mul] using log_chernoff_flat pB C 0
  have t24:Tendsto (fun z:ℝ=>z^(24:ℕ)*polyError A B b z) atTop (𝓝 0):=by
    simpa only[C,show (24:ℝ)=((24:ℕ):ℝ) by norm_num,rpow_natCast,polyError] using log_chernoff_flat pB C 24
  have u0:Tendsto (occupationError B) atTop (𝓝 0):=by
    unfold occupationError
    simpa only[rpow_zero,one_mul] using occupation_flat pB 0
  have u24:Tendsto (fun z:ℝ=>z^(24:ℕ)*occupationError B z) atTop (𝓝 0):=by
    simpa only[show (24:ℝ)=((24:ℕ):ℝ) by norm_num,rpow_natCast,occupationError] using occupation_flat pB 24
  apply relative_from_additive (f:=f) (A:=fun i=>insertionFactor c b (r i))
    (D:=fun i=>polyError A B b (r i)) (R:=fun i=>occupationError B (r i)) ?_
    ((dilation_vanishes c b).comp rt) (v _ t0 t24) (v _ u0 u24)
  filter_upwards [geometry, ht.eventually (eventually_ge_atTop 4)] with i hi ri
  rcases hi with ⟨a1,a2,db,da,du,dl,mu,hsmall⟩
  have H:=scalar_scale_bills (p i) ri a1 a2 pc pB pA db da du dl mu hsmall
  have F:=scalar_scale_floor (p i) pB (by omega:0<R i) kp hK.le du mu
  exact ⟨by dsimp only[f,r];positivity,F, exp_pos _,by unfold polyError;positivity,
    by unfold occupationError;positivity,H⟩

#print axioms actual_ratio_at_scale
end KiwiLean.R007.BlockFourier.Temperature

