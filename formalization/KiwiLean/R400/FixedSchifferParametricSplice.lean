import KiwiLean.R400.FixedSchifferRawSplice
import Mathlib.Analysis.Calculus.ContDiff.Comp

/-!
# The raw splice has a jointly smooth Wirtinger denominator

Work at real time and complex position jointly. At time zero the
denominator is the actual f′, so it is continuous and nonzero
near every noncritical transition point. The quotient factor
uses the genuine cutoff derivative, not a prescribed derivative bound.
-/

namespace KiwiLean.R400.FixedSchifferParametricSplice

open Complex Set Filter Metric
open scoped Topology ContDiff
open FixedSchifferRawSplice FixedSchifferExterior FixedSchifferStraighteningControl FixedSchifferCollarMatch

noncomputable section

def spliceFamily {x : ℂ} (bump : ContDiffBump x) (C : ℝ) (f v E : ℂ→ℂ) :
    ℝ × ℂ → ℂ := fun q => rawSplice bump C f v E q.1 q.2

def parametricWirtinger (g : ℝ × ℂ→ℂ) (p : ℝ × ℂ) : ℂ :=
  (fderiv ℝ g p (0,1)-I*fderiv ℝ g p (0,I))/2

def cutoffBar {x : ℂ} (bump : ContDiffBump x) (z : ℂ) : ℂ :=
  wirtingerBar (fderiv ℝ (outsideCutoff bump) z)

def quotientFactor {x : ℂ} (bump : ContDiffBump x) (C : ℝ) (f v E : ℂ→ℂ) :
    ℝ × ℂ → ℂ := fun p =>
  cutoffBar bump p.2 / parametricWirtinger (spliceFamily bump C f v E) p

theorem parametricWirtinger_eq {g : ℝ × ℂ→ℂ} {t : ℝ} {z : ℂ}
    (d : DifferentiableAt ℝ g (t,z)) :
    parametricWirtinger g (t,z)=wirtinger (fderiv ℝ (fun u => g (t,u)) z) := by
  have part : HasFDerivAt (fun u : ℂ => (t,u))
      ((0 : ℂ→L[ℝ]ℝ).prod (ContinuousLinearMap.id ℝ ℂ)) z :=
    (hasFDerivAt_const (𝕜:=ℝ) t z).prodMk (hasFDerivAt_id z)
  have hd := d.hasFDerivAt.comp z part
  change HasFDerivAt (fun u : ℂ => g (t,u)) _ z at hd
  rw [parametricWirtinger,wirtinger,hd.fderiv]
  rfl

theorem rawSplice_zero {x : ℂ} (bump : ContDiffBump x) (C : ℝ) (f v E : ℂ→ℂ) :
    rawSplice bump C f v E 0=f := by
  funext z
  simp [rawSplice,collarBlend,adjustedMotion]

theorem spliceFamily_smooth {x z : ℂ} {t : ℝ} (bump : ContDiffBump x)
    (C : ℝ) {f v E : ℂ→ℂ} (af : AnalyticAt ℂ f z)
    (av : AnalyticAt ℂ v z) (ae : AnalyticAt ℂ E z)
    (dnz : 1+(C:ℂ)*(t:ℂ)^2≠0) (am : AnalyticAt ℂ f (adjustedMotion C v t z)) :
    ContDiffAt ℝ 3 (spliceFamily bump C f v E) (t,z) := by
  let P : ℝ × ℂ→ℂ := fun q => adjustedMotion C v q.1 q.2
  have V : ContDiffAt ℝ 3 (fun q : ℝ × ℂ => v q.2) (t,z) :=
    ((av.contDiffAt (n:=3)).restrict_scalars ℝ).comp (t,z) contDiffAt_snd
  have EF : ContDiffAt ℝ 3 (fun q : ℝ × ℂ => E q.2) (t,z) :=
    ((ae.contDiffAt (n:=3)).restrict_scalars ℝ).comp (t,z) contDiffAt_snd
  have U : ContDiffAt ℝ 3 (fun q : ℝ × ℂ => (q.1:ℂ)) (t,z) :=
    Complex.ofRealCLM.contDiff.contDiffAt.comp (t,z) contDiffAt_fst
  have Z : ContDiffAt ℝ 3 (fun q : ℝ × ℂ => q.2) (t,z) := contDiffAt_snd
  let denominator : ℝ × ℂ→ℂ := fun q => 1+(C:ℂ)*(q.1:ℂ)^2
  have W : ContDiffAt ℝ 3 denominator (t,z) :=
    contDiffAt_const.add (contDiffAt_const.mul (U.pow 2))
  have legal : denominator (t,z)≠0 := dnz
  have DP : ContDiffAt ℝ 3 P (t,z) := by
    unfold P adjustedMotion
    push_cast
    simpa only [div_eq_mul_inv] using (Z.add (U.mul V)).mul (W.fun_inv legal)
  have out : ContDiffAt ℝ 3 (fun q : ℝ × ℂ => f (P q)) (t,z) :=
    ((am.contDiffAt (n:=3)).restrict_scalars ℝ).comp (t,z) DP
  have inn : ContDiffAt ℝ 3 (fun q : ℝ × ℂ => f q.2+(q.1:ℂ)*E q.2) (t,z) :=
    (((af.contDiffAt (n:=3)).restrict_scalars ℝ).comp (t,z) Z).add (U.mul EF)
  have chi : ContDiffAt ℝ 3 (fun q : ℝ × ℂ => outsideCutoff bump q.2) (t,z) :=
    ((cutoff_smooth bump).contDiffAt.of_le (show (3:WithTop ℕ∞)≤∞ by simp)).comp (t,z) Z
  exact inn.add (chi.mul (out.sub inn))

theorem spliceFamily_initial_smooth {x z : ℂ} (bump : ContDiffBump x)
    (C : ℝ) {f v E : ℂ→ℂ} (af : AnalyticAt ℂ f z)
    (av : AnalyticAt ℂ v z) (ae : AnalyticAt ℂ E z) :
    ContDiffAt ℝ 3 (spliceFamily bump C f v E) (0,z) :=
  spliceFamily_smooth bump C af av ae (by simp) (by simpa [adjustedMotion] using af)

theorem parametricWirtinger_initial {x z : ℂ} (bump : ContDiffBump x)
    (C : ℝ) {f v E : ℂ→ℂ} (af : AnalyticAt ℂ f z)
    (av : AnalyticAt ℂ v z) (ae : AnalyticAt ℂ E z) :
    parametricWirtinger (spliceFamily bump C f v E) (0,z)=deriv f z := by
  rw [parametricWirtinger_eq ((spliceFamily_initial_smooth bump C af av ae).differentiableAt (by norm_num))]
  change wirtinger (fderiv ℝ (rawSplice bump C f v E 0) z)=_
  rw [rawSplice_zero]
  let A := deriv f z
  let T := (ContinuousLinearMap.toSpanSingleton ℂ A).restrictScalars ℝ
  have df : HasFDerivAt f T z := af.differentiableAt.hasDerivAt.hasFDerivAt.restrictScalars ℝ
  have lin (u : ℂ) : T u=u*A := rfl
  rw [df.fderiv]
  simp only [wirtinger,lin,one_mul]
  ring_nf
  rw [I_sq]
  ring

theorem quotientFactor_initial_smooth {x z : ℂ} (bump : ContDiffBump x)
    (C : ℝ) {f v E : ℂ→ℂ} (af : AnalyticAt ℂ f z)
    (av : AnalyticAt ℂ v z) (ae : AnalyticAt ℂ E z) (nz : deriv f z≠0) :
    ContDiffAt ℝ 2 (quotientFactor bump C f v E) (0,z) := by
  have D := (spliceFamily_initial_smooth bump C af av ae).fderiv_right (by norm_num :
    (2:WithTop ℕ∞)+1≤3)
  have P₁ := (ContinuousLinearMap.apply ℝ ℂ ((0:ℝ),(1:ℂ))).contDiff.contDiffAt.comp (0,z) D
  have P₂ := (ContinuousLinearMap.apply ℝ ℂ ((0:ℝ),I)).contDiff.contDiffAt.comp (0,z) D
  have P : ContDiffAt ℝ 2 (parametricWirtinger (spliceFamily bump C f v E)) (0,z) :=
    (P₁.sub (contDiffAt_const.mul P₂)).div_const 2
  have BC : ContDiffAt ℝ ∞ (outsideCutoff bump) z := (cutoff_smooth bump).contDiffAt
  have Cdif := BC.fderiv_right (show (2:WithTop ℕ∞)+1≤∞ by simp)
  have B₁ := (ContinuousLinearMap.apply ℝ ℂ (1:ℂ)).contDiff.contDiffAt.comp z Cdif
  have B₂ := (ContinuousLinearMap.apply ℝ ℂ I).contDiff.contDiffAt.comp z Cdif
  have B : ContDiffAt ℝ 2 (cutoffBar bump) z :=
    (B₁.add (contDiffAt_const.mul B₂)).div_const 2
  have BP : ContDiffAt ℝ 2 (fun p : ℝ × ℂ => cutoffBar bump p.2) (0,z) :=
    B.fun_comp ((0:ℝ),z) (contDiffAt_snd : ContDiffAt ℝ 2 (fun p : ℝ × ℂ => p.2) (0,z))
  have pnz : parametricWirtinger (spliceFamily bump C f v E) (0,z)≠0 := by
    rw [parametricWirtinger_initial bump C af av ae]
    exact nz
  unfold quotientFactor
  simp_rw [div_eq_mul_inv]
  exact BP.mul (P.fun_inv pnz)

theorem cutoffBar_zero_off_transition {x z : ℂ} (bump : ContDiffBump x)
    (hz : z∉transition bump) : cutoffBar bump z=0 := by
  by_cases inner : z∈ball x bump.rIn
  · have equal : outsideCutoff bump =ᶠ[nhds z] (fun _ : ℂ => (0:ℂ)) := by
      filter_upwards [isOpen_ball.mem_nhds inner] with u hu
      simp [outsideCutoff,bump.one_of_mem_closedBall (ball_subset_closedBall hu)]
    rw [cutoffBar,equal.fderiv_eq (𝕜:=ℝ)]
    simp [wirtingerBar]
  · have outer : z∈(closedBall x bump.rOut)ᶜ := fun hc => hz ⟨hc,inner⟩
    have equal : outsideCutoff bump =ᶠ[nhds z] (fun _ : ℂ => (1:ℂ)) := by
      filter_upwards [isClosed_closedBall.isOpen_compl.mem_nhds outer] with u hu
      have leD : bump.rOut≤dist u x :=
        le_of_lt (lt_of_not_ge (fun h => hu (mem_closedBall.mpr h)))
      simp [outsideCutoff,bump.zero_of_le_dist leD]
    rw [cutoffBar,equal.fderiv_eq (𝕜:=ℝ)]
    simp [wirtingerBar]

/-- The supported coefficient is the genuine product of the analytic mismatch
and the smooth cutoff/denominator factor, including off the transition. -/
theorem supportedBeltrami_as_product {x z : ℂ} {C t : ℝ} {f v E : ℂ→ℂ}
    (bump : ContDiffBump x) (cp : 0≤C)
    (af : AnalyticAt ℂ f z) (av : AnalyticAt ℂ v z) (ae : AnalyticAt ℂ E z)
    (am : AnalyticAt ℂ f (adjustedMotion C v t z)) (eValue : E z=deriv f z*v z) :
    supportedBeltrami (transition bump) (rawSplice bump C f v E t) z =
      quotientFactor bump C f v E (t,z)*(f (adjustedMotion C v t z)-innerFamily f v t z) := by
  classical
  by_cases hz : z∈transition bump
  · let outer : ℂ→ℂ := fun u => f (adjustedMotion C v t u)
    let inner : ℂ→ℂ := fun u => f u+(t:ℂ)*E u
    have od : HasDerivAt outer (deriv outer z) z :=
      (am.comp (adjustedMotion_analytic cp av)).differentiableAt.hasDerivAt
    have ider : HasDerivAt inner (deriv inner z) z :=
      (af.add (analyticAt_const.mul ae)).differentiableAt.hasDerivAt
    have cd := ((cutoff_smooth bump).differentiable (by simp) z).hasFDerivAt
    have bar := wirtingerBar_collarBlend cd od ider
    change wirtingerBar (fderiv ℝ (rawSplice bump C f v E t) z)=_ at bar
    have dnz : 1+(C:ℂ)*(t:ℂ)^2≠0 := by
      exact_mod_cast (show 1+C*t^2≠0 by positivity)
    have d := (spliceFamily_smooth bump C af av ae dnz am).differentiableAt (by norm_num)
    rw [supportedBeltrami,ite_eq_left hz,bar,quotientFactor,parametricWirtinger_eq d]
    change cutoffBar bump z*(outer z-inner z)/wirtinger (fderiv ℝ (rawSplice bump C f v E t) z)=_
    simp only [outer,inner,innerFamily,eValue,div_eq_mul_inv,spliceFamily]
    ring
  · simp [supportedBeltrami,hz,quotientFactor,cutoffBar_zero_off_transition bump hz]

end
end KiwiLean.R400.FixedSchifferParametricSplice
