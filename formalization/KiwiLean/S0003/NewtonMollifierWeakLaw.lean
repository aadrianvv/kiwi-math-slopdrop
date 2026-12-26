import KiwiLean.S0003.NewtonMollifier
import Mathlib.MeasureTheory.Integral.PeakFunction
/-! Genuine weak convergence of the normalized, positive regularized
Newtonian source on any fixed coordinate ball. Tests may be Banach-valued
and only integrable on the ball and continuous at the pole. In particular
one may put the genuine continuous chart density into the test: its
value *at the moving center* multiplies the charge. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.S0003
open Metric MeasureTheory Real Set Filter
open scoped ENNReal Topology
variable {H V:Type*} [NormedAddCommGroup H] [NormedSpace ℝ H] [FiniteDimensional ℝ H]
  [MeasurableSpace H] [BorelSpace H] [Nontrivial H]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]

set_option backward.isDefEq.respectTransparency false in
theorem actual_positive_newton_unit (μ:Measure H) [μ.IsAddHaarMeasure] {R:ℝ} (rp:0<R)
    (F:H→V) (fi:IntegrableOn F (closedBall 0 R) μ) (fc:ContinuousAt F 0):
    let d:=Module.finrank ℝ H
    let S:=μ.toSphere.real univ
    Tendsto (fun s:ℝ=>∫x in closedBall 0 R,(S⁻¹*newtonMollifier d s ‖x‖) • F x ∂μ)
      (𝓝[>]0) (𝓝 (F 0)):=by
  intro d S
  let n:=fun s:ℝ=>fun x:H=>S⁻¹*newtonMollifier d s ‖x‖
  let B:=closedBall (0:H) R
  let : NeZero μ.toSphere:=⟨μ.toSphere_ne_zero⟩
  have sp:0<S:=measureReal_univ_pos
  have posS:∀ᶠs in 𝓝[>](0:ℝ),0<s:=self_mem_nhdsWithin
  have cont {s:ℝ} (ss:0<s):Continuous (n s):=by
    exact continuous_const.mul ((newton_mollifier_continuous d ss).comp continuous_norm)
  have hit:Tendsto (fun s:ℝ=>∫x in B,n s x ∂μ) (𝓝[>]0) (𝓝 1):=by
    apply (newton_mass_fraction_limit (d:=d) rp).mono_left nhdsWithin_le_nhds |>.congr'
    filter_upwards [posS] with s h
    change newtonMassFraction d s R=∫x in closedBall 0 R,S⁻¹*newtonMollifier d s ‖x‖ ∂μ
    rw [integral_const_mul,actual_newton_mollifier_ball μ h rp.le]
    change _=S⁻¹*(S*_);rw [←mul_assoc,inv_mul_cancel₀ sp.ne',one_mul]
  have dry:∀ U:Set H,IsOpen U→(0:H)∈U→TendstoUniformlyOn n 0 (𝓝[>](0:ℝ)) (B\U):=by
    intro U uo uz
    obtain ⟨b,bp,bin⟩:=Metric.mem_nhds_iff.mp (uo.mem_nhds uz)
    let q:ℝ:=-(d:ℝ)/2-1
    let K:=S⁻¹*(d:ℝ)*(b^2)^q
    have qn:q≤0:=by dsimp only [q];have hd:0≤(d:ℝ):=Nat.cast_nonneg _;linarith
    have lim:Tendsto (fun s:ℝ=>K*s^2) (𝓝[>]0) (𝓝 0):=by
      have h:Tendsto (fun s:ℝ=>K*s^2) (𝓝 0) (𝓝 (K*(0:ℝ)^2)):=tendsto_const_nhds.mul (tendsto_id.pow _)
      simpa only [zero_pow (by decide : (2:ℕ)≠0),mul_zero] using h.mono_left nhdsWithin_le_nhds
    refine tendstoUniformlyOn_iff.mpr (fun δ δp=>?_)
    filter_upwards [lim.eventually (Iio_mem_nhds δp)] with s hs
    intro x hx
    have xb:b≤‖x‖:=by
      by_contra! h
      exact hx.2 (bin (by simpa only [mem_ball,dist_zero_right] using h))
    have rb:(‖x‖^2+s^2)^q≤(b^2)^q:=Real.rpow_le_rpow_of_nonpos (sq_pos_of_pos bp)
      ((sq_le_sq₀ bp.le (norm_nonneg x)).mpr xb |>.trans (le_add_of_nonneg_right (sq_nonneg _))) qn
    have cap:n s x≤K*s^2:=by
      change S⁻¹*((d:ℝ)*s^2*(‖x‖^2+s^2)^q)≤_
      calc
        _ ≤ S⁻¹*((d:ℝ)*s^2*(b^2)^q):=by gcongr
        _ = _ :=by dsimp only [K];ring
    have n0:0≤n s x:=mul_nonneg (inv_nonneg.mpr sp.le) (newton_mollifier_nonneg ..)
    simpa only [Pi.zero_apply,dist_zero_left,Real.norm_eq_abs,abs_of_nonneg n0] using cap.trans_lt hs
  have nh:B∈𝓝[B] (0:H):=self_mem_nhdsWithin
  exact tendsto_setIntegral_peak_smul_of_integrableOn_of_tendsto
    (μ:=μ) (φ:=n) (s:=B) (t:=B) measurableSet_closedBall measurableSet_closedBall (fun _ hx=>hx) nh
    (isCompact_closedBall (0:H) R).measure_lt_top.ne
    (Filter.Eventually.of_forall (fun s x _=>mul_nonneg (inv_nonneg.mpr sp.le) (newton_mollifier_nonneg ..)))
    dry hit (posS.mono (fun _ h=>(cont h).aestronglyMeasurable)) fi (fc.tendsto.mono_left nhdsWithin_le_nhds)

#print axioms actual_positive_newton_unit
end KiwiLean.S0003
