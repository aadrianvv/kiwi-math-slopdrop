import KiwiLean.R033.CltGroup
import KiwiLean.R033.QuantileTransport
/-! An effective quantile coupling for an actual standardized iid sum.
The dyadic choice of the smoothing bandwidth and the quantile grid
turns the estimates into a polynomial rate, without Berry--Esseen. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R033
open Set ProbabilityTheory MeasureTheory Filter Real
open scoped ENNReal MeasureTheory
theorem smooth_dyadic_arithmetic {u K C m:ℝ} (up:0<u)(kp:0<K) (C0:0≤C)
    (size:K^48≤u) (moment:m≤C*K^24):
    u^2*(((4/3:ℝ)*|-1/((1/K^6)*u)|^3)*m)+3*(1/K^6) ≤ ((4/3:ℝ)*C+3)/K^6:=by
  have K0:=kp.ne'
  have U0:=up.ne'
  have eq:u^2*(((4/3:ℝ)*|-1/((1/K^6)*u)|^3)*m)=(4/3:ℝ)*K^18*m/u:=by
    rw [abs_of_nonpos (by have p:0<(1/K^6)*u:=mul_pos (one_div_pos.mpr (pow_pos kp _)) up;exact div_nonpos_of_nonpos_of_nonneg (by norm_num) p.le)]
    field_simp [K0,U0]
  have cap:((4/3:ℝ)*C)*K^48 ≤ ((4/3:ℝ)*C)*u:=mul_le_mul_of_nonneg_left size (by positivity)
  have a:(4/3:ℝ)*K^18*m/u ≤ ((4/3:ℝ)*C)/K^6:=by
    rw [div_le_div_iff₀ up (pow_pos kp _)]
    calc ((4/3:ℝ)*K^18*m)*K^6 = ((4/3:ℝ)*K^24)*m:=by ring
         _ ≤ ((4/3:ℝ)*K^24)*(C*K^24):=mul_le_mul_of_nonneg_left moment (by positivity)
         _ = ((4/3:ℝ)*C)*K^48:=by ring
         _ ≤ _ :=cap
  rw [eq]
  calc _ ≤ ((4/3:ℝ)*C)/K^6+3*(1/K^6):=add_le_add a le_rfl
       _ = _ :=by ring

theorem iid_dyadic_quantile (ν:Measure ℝ) [IsProbabilityMeasure ν] {n K:ℕ} (hn:0<n)(hk:0<K)
    (H:MemLp (fun z:ℝ=>z) 2 ν) (J:Integrable (fun z:ℝ=>|z|^3) ν)
    (m1:(∫z,z ∂ν)=0) (m2:(∫z,z^2 ∂ν)=1) {C M:ℝ} (C0:0≤C)
    (size:(K:ℝ)^48≤√(n:ℝ)) (bm:(∫z,|z|^3 ∂ν)+(∫z,|z|^3 ∂gaussianReal 0 1)≤C*(K:ℝ)^24)
    (N2:MemLp (fun x:ℝ=>x) 2 (normalizedSum ν n)) (N4:Integrable (fun x:ℝ=>x^4) (normalizedSum ν n))
    (b4:(∫x,x^4 ∂normalizedSum ν n)+(∫x,x^4 ∂gaussianReal 0 1)≤M):
    (∫u,(quantVal (normalizedSum ν n) u-quantVal (gaussianReal 0 1) u)^2 ∂quantUniform)
    ≤ (1+9*M+6*((4/3:ℝ)*C+3))/(K:ℝ)^2:=by
  have kp:0<(K:ℝ):=by exact_mod_cast hk
  have np:0<(n:ℝ):=by exact_mod_cast hn
  have d(x:ℝ):|cdf (normalizedSum ν n) x-cdf (gaussianReal 0 1) x|≤((4/3:ℝ)*C+3)/(K:ℝ)^6:=by
    have H':=iid_normal_kolmogorov ν hn H J m1 m2 (one_div_pos.mpr (pow_pos kp 6)) x
    have a:=smooth_dyadic_arithmetic (sqrt_pos.mpr np) kp C0 size bm
    rw [sq_sqrt np.le] at a
    exact H'.trans a
  let G:=gaussianReal 0 1
  have g2:MemLp (fun z:ℝ=>z) 2 G:=memLp_id_gaussianReal' 2 (by norm_num)
  have g4:MemLp (fun z:ℝ=>z) (4:ℕ) G:=memLp_id_gaussianReal' 4 (by norm_num)
  have ig4:Integrable (fun z:ℝ=>z^4) G:=by
    simpa only [Real.norm_eq_abs,(show Even (4:ℕ) by decide).pow_abs] using g4.integrable_norm_pow'
  have GQ:=quantile_grid_transport (normalizedSum ν n) G K hk d N2 g2 N4 ig4
  apply GQ.trans
  calc _ ≤ (1+9*M)/(K:ℝ)^2+6*(K:ℝ)^4*(((4/3:ℝ)*C+3)/(K:ℝ)^6):=by gcongr
       _ = _ :=by field_simp [kp.ne']
#print axioms iid_dyadic_quantile
end KiwiLean.R033
