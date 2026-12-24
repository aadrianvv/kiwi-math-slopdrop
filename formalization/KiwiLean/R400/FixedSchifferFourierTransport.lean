import KiwiLean.R400.FixedSchifferWirtinger
import KiwiLean.R400.FixedSchifferSmallSourceChange
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Exact holomorphic transport by the small source solve

The same Beltrami coefficient makes the two real differentials
complex multiples. Subtract the multiple of the source map and
pull the zero first-order remainder through its Lipschitz inverse.
The result is complex differentiable on the available disk, with
its exact derivative at transported marks. Safe radius rescaling
needs no circle-preserving normalization.
-/

namespace KiwiLean.R400.FixedSchifferFourierTransport

open Complex Set Metric Filter Asymptotics
open scoped Topology NNReal
open FixedSchifferWirtinger FixedSchifferStraighteningControl FixedSchifferSmallSourceChange
noncomputable section

private theorem wirtinger_opNorm_le (D : ℂ→L[ℝ]ℂ) : ‖wirtinger D‖≤‖D‖ := by
  have h₁ : ‖D 1‖≤‖D‖ := by simpa only [norm_one,mul_one] using D.le_opNorm (1:ℂ)
  have h₂ : ‖I*D I‖≤‖D‖ := by
    simpa only [norm_mul,norm_I,one_mul,mul_one] using D.le_opNorm I
  have two : ‖(2:ℂ)‖=2 := by norm_num
  rw [wirtinger,norm_div,two,div_le_iff₀ (by norm_num : (0:ℝ)<2)]
  exact (norm_sub_le _ _).trans (by linarith)

theorem bent_wirtinger_nonzero {h : ℂ→ℂ} {k : ℝ≥0} (hk : k<1)
    (lip : LipschitzWith k h) {z : ℂ} (dh : DifferentiableAt ℝ h z) :
    wirtinger (fderiv ℝ (bend h) z)≠0 := by
  have dd : HasFDerivAt (bend h) (ContinuousLinearMap.id ℝ ℂ+fderiv ℝ h z) z :=
    (hasFDerivAt_id z).add dh.hasFDerivAt
  have idEq : ContinuousLinearMap.id ℝ ℂ=fromWirtinger 1 0 := by
    apply ContinuousLinearMap.ext
    intro u
    simp only [ContinuousLinearMap.id_apply,fromWirtinger_apply,one_mul,zero_mul,add_zero]
  have idW : wirtinger (ContinuousLinearMap.id ℝ ℂ)=1 := by rw [idEq,wirtinger_fromWirtinger]
  have wEq : wirtinger (fderiv ℝ (bend h) z)=1+wirtinger (fderiv ℝ h z) := by
    rw [dd.fderiv,← wirtingerCLM_apply,map_add,wirtingerCLM_apply,wirtingerCLM_apply,idW]
  intro zero
  rw [wEq] at zero
  have eq : wirtinger (fderiv ℝ h z)=-(1:ℂ) := by linear_combination zero
  have bound := (wirtinger_opNorm_le (fderiv ℝ h z)).trans (norm_fderiv_le_of_lipschitz ℝ lip)
  rw [eq,norm_neg,norm_one] at bound
  exact (not_le_of_gt (show (k:ℝ)<1 by exact_mod_cast hk)) bound

/-- Exact derivative without requiring a twice-differentiable inverse.
Lipschitz control of the inverse preserves the little-o remainder. -/
theorem straightened_hasDerivAt {g h : ℂ→ℂ} {k : ℝ≥0} (hk : k<1)
    (lip : LipschitzWith k h) {z : ℂ} {G X : ℂ→L[ℝ]ℂ}
    (dg : HasFDerivAt g G z) (dx : HasFDerivAt (bend h) X z) (xnz : wirtinger X≠0)
    (same : wirtingerBar G*wirtinger X=wirtinger G*wirtingerBar X) :
    HasDerivAt (fun w => g (unbend hk lip w)) (wirtinger G/wirtinger X) (bend h z) := by
  let s := wirtinger G/wirtinger X
  let e : ℂ→ℂ := fun u => g u-g z-s*(bend h u-bend h z)
  have factor : G=s • X := scalar_factor_of_matching_beltrami X G xnz same
  have d := dg.sub (dx.const_mul s)
  rw [← factor,sub_self] at d
  have little : e =o[nhds z] (fun u => u-z) := by
    refine d.isLittleO.congr' (Eventually.of_forall (fun u => ?_)) EventuallyEq.rfl
    change (g u-s*bend h u)-(g z-s*bend h z)-(0:ℂ→L[ℝ]ℂ) (u-z)=e u
    simp only [zero_apply,e]
    ring
  have limInv : Tendsto (unbend hk lip) (nhds (bend h z)) (nhds z) := by
    have c : ContinuousAt (unbend hk lip) (bend h z) :=
      (unbend_lipschitz hk lip).continuous.continuousAt
    simpa only [unbend_bend] using c.tendsto
  have invB : (fun w => unbend hk lip w-z) =O[nhds (bend h z)] (fun w => w-bend h z) := by
    refine IsBigO.of_bound (1-(k:ℝ))⁻¹ (Eventually.of_forall (fun w => ?_))
    have L := (unbend_lipschitz hk lip).dist_le_mul w (bend h z)
    rw [dist_eq_norm,dist_eq_norm,unbend_bend] at L
    exact L
  have composed := (little.comp_tendsto limInv).trans_isBigO invB
  rw [hasDerivAt_iff_isLittleO]
  refine composed.congr' (Eventually.of_forall (fun w => ?_)) EventuallyEq.rfl
  change g (unbend hk lip w)-g z-s*(bend h (unbend hk lip w)-bend h z) =
    g (unbend hk lip w)-g (unbend hk lip (bend h z))-(w-bend h z)*s
  rw [bend_unbend,unbend_bend,mul_comm s]

def roundStraighten {h : ℂ→ℂ} {k : ℝ≥0} (hk : k<1)
    (lip : LipschitzWith k h) (g : ℂ→ℂ) (w : ℂ) : ℂ :=
  g (unbend hk lip (((1-(k:ℝ):ℝ):ℂ)*w))

theorem round_straightening_analytic {g h μ : ℂ→ℂ} {R : ℝ} {k : ℝ≥0}
    (hk : k<1) (lip : LipschitzWith k h) (h0 : h 0=0)
    (dg : DifferentiableOn ℝ g (ball (0:ℂ) R)) (dh : Differentiable ℝ h)
    (raw : ∀ z∈ball (0:ℂ) R, wirtingerBar (fderiv ℝ g z)=μ z*wirtinger (fderiv ℝ g z))
    (solve : ∀ z, wirtingerBar (fderiv ℝ (bend h) z)=μ z*wirtinger (fderiv ℝ (bend h) z)) :
    AnalyticOnNhd ℂ (roundStraighten hk lip g) (ball (0:ℂ) R) := by
  apply DifferentiableOn.analyticOnNhd _ isOpen_ball
  intro w hw
  let scale : ℂ := ((1-(k:ℝ):ℝ):ℂ)
  let z := unbend hk lip (scale*w)
  have zIn : z∈ball (0:ℂ) R := unbend_scaled_disk hk lip h0 hw
  have hg : HasFDerivAt g (fderiv ℝ g z) z :=
    ((dg z zIn).differentiableAt (isOpen_ball.mem_nhds zIn)).hasFDerivAt
  have hx : DifferentiableAt ℝ (bend h) z := differentiableAt_id.add (dh z)
  have eq : wirtingerBar (fderiv ℝ g z)*wirtinger (fderiv ℝ (bend h) z) =
      wirtinger (fderiv ℝ g z)*wirtingerBar (fderiv ℝ (bend h) z) := by
    rw [raw z zIn,solve z]
    ring
  have D := straightened_hasDerivAt hk lip hg hx.hasFDerivAt
    (bent_wirtinger_nonzero hk lip (dh z)) eq
  rw [show bend h z=scale*w from bend_unbend hk lip _] at D
  exact (D.comp w ((hasDerivAt_id w).const_mul scale)).differentiableAt.differentiableWithinAt

theorem round_straightening_mark_value {g h : ℂ→ℂ} {k : ℝ≥0}
    (hk : k<1) (lip : LipschitzWith k h) (z : ℂ) :
    roundStraighten hk lip g (bend h z / ((1-(k:ℝ):ℝ):ℂ))=g z := by
  have scale : ((1-(k:ℝ):ℝ):ℂ)≠0 :=
    Complex.ofReal_ne_zero.2 ((sub_pos.mpr (by exact_mod_cast hk)).ne')
  have cancel : ((1-(k:ℝ):ℝ):ℂ)*(bend h z / ((1-(k:ℝ):ℝ):ℂ))=bend h z := by
    field_simp [scale]
  unfold roundStraighten
  rw [cancel,unbend_bend]

/-- A raw mark where the splice is actually holomorphic and simple remains simple
after straightening and the safe round-disk rescaling. -/
theorem round_straightening_mark_simple {g h μ : ℂ→ℂ} {k : ℝ≥0} {z : ℂ}
    (hk : k<1) (lip : LipschitzWith k h) (dh : DifferentiableAt ℝ h z)
    (dg : DifferentiableAt ℂ g z) (simple : deriv g z≠0)
    (raw : wirtingerBar (fderiv ℝ g z)=μ z*wirtinger (fderiv ℝ g z))
    (solve : wirtingerBar (fderiv ℝ (bend h) z)=μ z*wirtinger (fderiv ℝ (bend h) z)) :
    deriv (roundStraighten hk lip g) (bend h z / ((1-(k:ℝ):ℝ):ℂ))≠0 := by
  let scale : ℂ := ((1-(k:ℝ):ℝ):ℂ)
  let point := bend h z / scale
  have scaleNZ : scale≠0 := Complex.ofReal_ne_zero.2 ((sub_pos.mpr (by exact_mod_cast hk)).ne')
  have pointEq : scale*point=bend h z := by dsimp [point]; field_simp [scaleNZ]
  have gReal : HasFDerivAt g (fromWirtinger (deriv g z) 0) z := by
    apply (dg.hasDerivAt.hasFDerivAt.restrictScalars ℝ).congr_fderiv
    apply ContinuousLinearMap.ext
    intro u
    rw [fromWirtinger_apply,zero_mul,add_zero]
    change u*deriv g z=deriv g z*u
    exact mul_comm _ _
  have Xnz := bent_wirtinger_nonzero hk lip dh
  have dx : DifferentiableAt ℝ (bend h) z := differentiableAt_id.add dh
  have eq : wirtingerBar (fderiv ℝ g z)*wirtinger (fderiv ℝ (bend h) z) =
      wirtinger (fderiv ℝ g z)*wirtingerBar (fderiv ℝ (bend h) z) := by
    rw [raw,solve]
    ring
  have D := straightened_hasDerivAt hk lip gReal.differentiableAt.hasFDerivAt dx.hasFDerivAt Xnz eq
  rw [← pointEq] at D
  have final := D.comp point ((hasDerivAt_id point).const_mul scale)
  change HasDerivAt (roundStraighten hk lip g) _ point at final
  change deriv (roundStraighten hk lip g) point≠0
  rw [final.deriv,gReal.fderiv,wirtinger_fromWirtinger]
  simpa only [mul_one] using mul_ne_zero (div_ne_zero simple Xnz) scaleNZ

end
end KiwiLean.R400.FixedSchifferFourierTransport
