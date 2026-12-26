import KiwiLean.R007.DurfeeStepDensity
/-! Full-mass L¹ limit (hence total variation after dequantization) of
the original Durfee side, not a local unnormalized profile. This is
convenient when extracting the exact-area price with moving side tests. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.SideCLT
open MeasureTheory ProbabilityTheory Filter Real Set
open scoped ENNReal Topology

def sideDensity (x:ℝ):ℝ:=exp (-2*x^2)/sqrt (Real.pi/2)
theorem sideDensity_nonneg (x:ℝ):0≤sideDensity x:=by unfold sideDensity;positivity
theorem sideDensity_integral:(∫x:ℝ,sideDensity x)=1:=by
  simp only [sideDensity,integral_div,integral_gaussian]
  apply div_self;positivity
theorem dequantized_pointwise (M:ℕ→ℝ) (P:∀n,0<M n) (large:Tendsto M atTop atTop) (x:ℝ):
    Tendsto (fun n=>dequantized (M n) (P n) x) atTop (𝓝 (sideDensity x)):=by
  let s n:=sqrt (M n);let y n:=(x+b*s n)*s n;let d n:=⌊y n⌋₊
  have B:0<b:=Real.log_pos (by norm_num)
  have st:Tendsto s atTop atTop:=Real.tendsto_sqrt_atTop.comp large
  have sp(n):0<s n:=Real.sqrt_pos.mpr (P n)
  have ok:∀ᶠ n in atTop,0≤x+b*s n:=by
    filter_upwards [st.eventually_ge_atTop ((-x)/b)] with n hn
    have H: -x≤s n*b:=(div_le_iff₀ B).mp hn
    linarith only [H]
  have inv:Tendsto (fun n=>1/s n) atTop (𝓝 0):=tendsto_const_nhds.div_atTop st
  have D:Tendsto (fun n=>loc (M n) (d n)) atTop (𝓝 x):=by
    apply tends_of_error inv;filter_upwards [ok] with n hn
    have pos:0≤y n:=mul_nonneg hn (sp n).le
    have h1:(d n:ℝ)≤y n:=Nat.floor_le pos
    have h2:y n<(d n:ℝ)+1:=Nat.lt_floor_add_one _
    have ss:(s n)^2=M n:=Real.sq_sqrt (P n).le
    have E:loc (M n) (d n)-x=((d n:ℝ)-y n)/s n:=by
      change ((d n:ℝ)-M n*b)/s n-x=((d n:ℝ)-(x+b*s n)*s n)/s n
      rw [←ss];field_simp [(sp n).ne'];ring
    rw [E,abs_div,abs_of_pos (sp n)]
    exact div_le_div_of_nonneg_right (abs_le.mpr ⟨by linarith only [h2],by linarith only [h1]⟩) (sp n).le
  apply (durfee_local_gaussian M P large d D).congr'
  filter_upwards [ok] with n hn
  change s n*(sideLaw (expTilt (M n) (P n))).real {d n}=
    (Ici (0:ℝ)).indicator (fun z:ℝ=>s n*(sideLaw (expTilt (M n) (P n))).real {⌊z*s n⌋₊}) (x+b*s n)
  rw [Set.indicator_of_mem (show x+b*s n∈Set.Ici (0:ℝ) from hn)]

theorem normalized_density_L1 {Ω:Type*} [MeasurableSpace Ω] {μ:Measure Ω} (F:ℕ→Ω→ℝ) (g:Ω→ℝ)
    (FI:∀n,Integrable (F n) μ) (GI:Integrable g μ) (F0:∀n x,0≤F n x) (G0:∀x,0≤g x)
    (FC:∀n,(∫x,F n x ∂μ)=1) (GC:(∫x,g x ∂μ)=1) (lim:∀ᵐx ∂μ,Tendsto (fun n=>F n x) atTop (𝓝 (g x))):
    Tendsto (fun n=>∫x,|F n x-g x| ∂μ) atTop (𝓝 0):=by
  let h:=fun n x=>min (F n x) (g x)
  have H (n:ℕ):∀x,‖h n x‖≤g x:=fun x=>by
    rw [Real.norm_of_nonneg (le_min (F0 n x) (G0 x))];exact min_le_right _ _
  have M(n:ℕ):AEStronglyMeasurable (h n) μ:=((FI n).aemeasurable.min GI.aemeasurable).aestronglyMeasurable
  have I(n:ℕ):Integrable (h n) μ:=GI.mono' (M n) (ae_of_all _ (H n))
  have C:Tendsto (fun n=>∫x,h n x ∂μ) atTop (𝓝 (∫x,g x ∂μ)):=by
    apply tendsto_integral_filter_of_dominated_convergence g
    · exact .of_forall M
    · exact .of_forall fun n=>ae_of_all _ (H n)
    · exact GI
    · filter_upwards [lim] with x hx;simpa only [h,min_self] using hx.min (tendsto_const_nhds (x:=g x))
  rw [GC] at C
  have T:=tendsto_const_nhds (x:=(2:ℝ)) |>.sub ((tendsto_const_nhds (x:=(2:ℝ))).mul C)
  rw [show (2:ℝ)-2*1=0 by norm_num] at T
  apply T.congr';filter_upwards with n
  have E(x:Ω):|F n x-g x|=F n x+g x-2*h n x:=by
    dsimp only [h];rcases le_total (F n x) (g x) with l|l
    · rw [min_eq_left l,abs_of_nonpos (sub_nonpos.mpr l)];ring
    · rw [min_eq_right l,abs_of_nonneg (sub_nonneg.mpr l)];ring
  have ia:Integrable (fun x=>F n x+g x) μ:=(FI n).add GI
  have ih:Integrable (fun x=>2*h n x) μ:=(I n).const_mul 2
  simp_rw [E];rw [integral_sub ia ih,integral_add (FI n) GI,integral_const_mul,FC n,GC]
  ring

theorem actual_durfee_L1 (M:ℕ→ℝ) (P:∀n,0<M n) (large:Tendsto M atTop atTop):
    Tendsto (fun n=>∫x:ℝ,|dequantized (M n) (P n) x-sideDensity x|) atTop (𝓝 0):=
  normalized_density_L1 _ _ (fun n=>dequantized_integrable (P n))
    (Integrable.of_integral_ne_zero (by rw [sideDensity_integral];norm_num)) (fun n=>dequantized_nonneg (P n))
    sideDensity_nonneg (fun n=>dequantized_integral (P n)) sideDensity_integral
    (ae_of_all _ fun x=>dequantized_pointwise M P large x)

#print axioms actual_durfee_L1
end KiwiLean.R007.SideCLT
