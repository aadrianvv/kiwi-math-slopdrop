import KiwiLean.S0003.SharpStarGradient
import KiwiLean.S0003.StarDirectionRead
import KiwiLean.S0003.StarTrialProfile
/-! Raw derivative and exact squared-gradient bound for the actual smooth
compact competitor. The smoothing and truncation pay once; the angular
derivative enters quadratically, even before averaging over the sphere. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.S0003
open Real Set Filter Metric
open scoped RealInnerProductSpace ContDiff Topology
variable {H:Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

theorem starTrial_gradient_ray {β:ℕ} {R:H→ℝ} {a:ℝ} {χ:ℝ→ℝ}
    (a1:a<1) (cs:ContDiff ℝ ∞ χ) (rs:ContDiff ℝ ∞ R) {L:ℝ}
    (sl:∀t,0≤deriv χ t ∧ deriv χ t≤L) {r:ℝ} (rp:0<r) {e:H} (unit:‖e‖=1)
    {g:ℝ} (R0:0≤R e) (grad:‖fderiv ℝ R e‖≤g) :
    ‖fderiv ℝ (starTrial R β χ a) (r • e)‖^2≤
      ((L/(1-a))*((β:ℝ)*(R e/r)^(β-1)/r^2))^2*(g^2+(R e)^2):=by
  let x:=r • e
  have nr:‖x‖=r:=by dsimp only [x];rw [norm_smul,Real.norm_eq_abs,abs_of_pos rp,unit,mul_one]
  have xz:x≠0:=norm_ne_zero_iff.mp (by rw [nr]; exact rp.ne')
  have dr:starDirection x=e:=starDirection_ray rp unit
  let U:=((R e/r)^β-a)/(1-a)
  let F:=starTrial R β χ a
  let b:ℝ:=(β:ℝ)*(R e/r)^(β-1)/r^2
  have dn:0≤1-a:=(sub_pos.mpr a1).le
  have bn:0≤b:=div_nonneg (mul_nonneg (Nat.cast_nonneg β) (pow_nonneg (div_nonneg R0 rp.le) _)) (sq_nonneg _)
  have fraw:ContDiffAt ℝ ∞ (starTargetRaw R β) x:=
    ((rs.contDiffAt.comp x (star_direction_contDiffAt xz)).div (contDiffAt_norm ℝ xz) (nr ▸ rp.ne')).pow β
  have fs:ContDiffAt ℝ ∞ F x:=by
    apply (cs.contDiffAt.comp x ((fraw.sub contDiffAt_const).div_const (1-a))).congr_of_eventuallyEq
    filter_upwards [compl_singleton_mem_nhds xz] with y hy
    exact ite_eq_right hy
  have read (v:H): fderiv ℝ F x v=(deriv χ U/(1-a)*b)*
      (fderiv ℝ R e (starTangent e v)-R e*⟪e,v⟫):=by
    let ℓ:=starLine x v
    have dℓ:HasDerivAt ℓ v 0:=star_line_hasDerivAt _ _
    have z:ℓ 0=x:=starLine_zero _ _
    have n:HasDerivAt (fun t=>‖ℓ t‖) ⟪e,v⟫ 0:=
      (star_ray_norm_fderiv rp unit).comp_hasDerivAt_of_eq 0 dℓ z.symm
    have dE:HasDerivAt (fun t=>starDirection (ℓ t)) (r⁻¹ • starTangent e v) 0:=star_ray_direction_read rp unit v
    have en:starDirection (ℓ 0)=e:=z ▸ dr
    have hR:=((rs.differentiable (by norm_num)) e).hasFDerivAt.comp_hasDerivAt_of_eq 0 dE en.symm
    have hq:=hR.div n (by change ‖ℓ 0‖≠0;rw [z,nr];exact rp.ne')
    let q:=fun t:ℝ=>R (starDirection (ℓ t))/‖ℓ t‖
    have qq:HasDerivAt q ((fderiv ℝ R e (starTangent e v)-R e*⟪e,v⟫)/r^2) 0:=by
      convert hq using 1
      · rfl
      change _=(fderiv ℝ R e (r⁻¹ • starTangent e v)*‖ℓ 0‖-R (starDirection (ℓ 0))*⟪e,v⟫)/‖ℓ 0‖^2
      rw [en,z,nr,map_smul,smul_eq_mul]
      field_simp [rp.ne']
    have phase:(q 0^β-a)/(1-a)=U:=by dsimp only [q,U];rw [z,nr,dr]
    have w:=((((qq.pow β).sub_const a).div_const (1-a)))
    have derivχ:HasDerivAt χ (deriv χ U) ((q 0^β-a)/(1-a)):=phase.symm ▸ (cs.differentiable (by norm_num) U).hasDerivAt
    have final:=derivχ.comp 0 w
    have fact:HasDerivAt (F ∘ ℓ) (fderiv ℝ F x v) 0:=
      (fs.differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt_of_eq 0 dℓ z.symm
    have rep:(F ∘ ℓ)=ᶠ[𝓝 0] fun t=>χ ((q t^β-a)/(1-a)):=by
      have inside:∀ᶠ t in 𝓝 0,ℓ t≠0:=dℓ.continuousAt.eventually_ne (z ▸ xz)
      filter_upwards [inside] with t ht
      exact ite_eq_right ht
    have same:=(fact.congr_of_eventuallyEq rep.symm).unique final
    dsimp only [q,Function.comp_apply,Pi.pow_apply] at same
    rw [z,nr,dr] at same
    rw [same]
    dsimp only [b]
    ring
  have bound:=star_gradient_norm_sq unit (fderiv ℝ F x) (fderiv ℝ R e)
    (mul_nonneg (div_nonneg (sl U).1 dn) bn) R0 grad read
  apply bound.trans
  apply mul_le_mul_of_nonneg_right _ (add_nonneg (sq_nonneg _) (sq_nonneg _))
  apply (sq_le_sq₀ (mul_nonneg (div_nonneg (sl U).1 dn) bn)
    (mul_nonneg (div_nonneg ((sl U).1.trans (sl U).2) dn) bn)).mpr
  exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (sl U).2 dn) bn

theorem starTrial_zero_gradient_inside {R:H→ℝ} (rs:Continuous R) {β:ℕ} {χ:ℝ→ℝ}
    {a:ℝ} (a1:a<1) (right:∀t,1≤t→χ t=1) {r:ℝ} (rp:0<r) {e:H}
    (unit:‖e‖=1) (inside:r<R e):
    fderiv ℝ (starTrial R β χ a) (r • e)=0:=by
  have nr:‖r • e‖=r:=by rw [norm_smul,Real.norm_eq_abs,abs_of_pos rp,unit,mul_one]
  have nz:r • e≠0:=norm_ne_zero_iff.mp (by rw [nr]; exact rp.ne')
  have W:∀ᶠ z in 𝓝 (r • e),‖z‖<R (starDirection z):=
    (continuous_norm.continuousAt).eventually_lt
      (rs.continuousAt.comp (star_direction_contDiffAt nz).continuousAt)
      (by rw [nr,starDirection_ray rp unit];exact inside)
  have eq:starTrial R β χ a =ᶠ[𝓝 (r • e)] (fun _=>1):=by
    filter_upwards [W] with z hz
    exact starTrial_one a1 right (Or.inr hz.le)
  rw [eq.fderiv_eq,fderiv_const_apply]

#print axioms starTrial_gradient_ray
#print axioms starTrial_zero_gradient_inside
end KiwiLean.S0003
