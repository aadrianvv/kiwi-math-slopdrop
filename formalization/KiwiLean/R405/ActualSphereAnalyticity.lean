import KiwiLean.R405.OriginalRationalNeighborhoods
import RiemannDynamics.Uniformization.SphereManifold
import Mathlib.Geometry.Manifold.ContMDiff.Atlas
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import Mathlib.Analysis.Complex.Basic

/-! # The finite and pole readings are exactly intrinsic sphere holomorphy
The actual two-chart sphere atlas is due to Will (Ziang) Li (Apache-2.0,
RiemannDynamics b3fa37cc0f18a23ea66b654ea3f73eb472129010). Kiwi identifies
these germs, including poles at the basepoint, with the original projective
polynomial presentation. No additional rational smoothness axiom is used.
-/
namespace KiwiLean.R405
open Set Filter Function Topology Polynomial RiemannDynamics
open scoped OnePoint Polynomial Manifold ContDiff
noncomputable section

theorem finiteChart_max : sphereChartFinite ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω (OnePoint ℂ) :=
  IsManifold.chart_mem_maximalAtlas (I:=𝓘(ℂ)) (n:=ω) ((0:ℂ):OnePoint ℂ)
theorem inverseChart_max : sphereChartInfty ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω (OnePoint ℂ) :=
  IsManifold.chart_mem_maximalAtlas (I:=𝓘(ℂ)) (n:=ω) (∞:OnePoint ℂ)

theorem inverse_chart_param (w:ℂ): sphereChartInfty.symm w=inverseParameter w := by
  simp only [sphereChartInfty_symm_apply,inversionGL_smul_coe,inverseParameter]

theorem finite_chart_target (w:ℂ) : w∈sphereChartFinite.target := by
  have h : (w:OnePoint ℂ)∈sphereChartFinite.source := by rw [sphereChartFinite_source];exact OnePoint.coe_ne_infty _
  simpa only [sphereChartFinite_coe] using sphereChartFinite.map_source h

theorem inverse_chart_target (w:ℂ) : w∈sphereChartInfty.target := by
  have m : inverseParameter w∈sphereChartInfty.source := by
    rw [sphereChartInfty_source]
    change inverseParameter w≠((0:ℂ):OnePoint ℂ)
    by_cases hw:w=0
    · simp [inverseParameter,hw]
    · simp [inverseParameter,hw,inv_ne_zero hw]
  have ev : sphereChartInfty (inverseParameter w)=w := by
    rw [sphereChartInfty_eqOn (sphereChartInfty_source ▸ m)]
    by_cases hw:w=0
    · subst w;simp [inverseParameter,chartInftyMap]
    · simp [inverseParameter,hw,chartInftyMap]
  exact ev ▸ sphereChartInfty.map_source m

theorem finite_param_intrinsic : ContMDiff 𝓘(ℂ) 𝓘(ℂ) ω ((↑):ℂ→OnePoint ℂ) := by
  intro w
  exact contMDiffAt_symm_of_mem_maximalAtlas (I:=𝓘(ℂ)) (n:=ω) finiteChart_max (finite_chart_target w)

theorem inverse_param_intrinsic : ContMDiff 𝓘(ℂ) 𝓘(ℂ) ω inverseParameter := by
  rw [←show (sphereChartInfty.symm:ℂ→OnePoint ℂ)=inverseParameter from funext inverse_chart_param]
  exact fun w=>contMDiffAt_symm_of_mem_maximalAtlas (I:=𝓘(ℂ)) (n:=ω) inverseChart_max (inverse_chart_target w)

theorem intrinsic_iff_spherical_lift (D:ℂ→OnePoint ℂ) :
    ContMDiffAt 𝓘(ℂ) 𝓘(ℂ) ω D 0 ↔ SphericalAnalyticLift D := by
  constructor
  · intro h
    let e:=chartAt ℂ (D 0)
    have mem:D 0∈e.source:=mem_chart_source _ _
    have an:=((contMDiffAt_of_mem_maximalAtlas (I:=𝓘(ℂ)) (n:=ω)
      (IsManifold.chart_mem_maximalAtlas (D 0)) mem).comp 0 h).contDiffAt.analyticAt
    refine ⟨e ∘ D,an,?_⟩
    have H:D=ᶠ[𝓝 0] e.symm ∘ (e ∘ D):=(h.continuousAt.eventually (e.open_source.mem_nhds mem)).mono
      fun t ht=>(e.left_inv ht).symm
    cases v:D 0 using OnePoint.rec with
    | infty=>
      right
      have eI:e=sphereChartInfty:=by simpa only [e,v] using (show chartAt ℂ (∞:OnePoint ℂ)=sphereChartInfty from rfl)
      simpa only [eI,Function.comp_def,inverse_chart_param] using H
    | coe w=>
      left
      have eF:e=sphereChartFinite:=by simpa only [e,v] using (show chartAt ℂ (w:OnePoint ℂ)=sphereChartFinite from rfl)
      simpa only [eF,Function.comp_def,sphereChartFinite_symm_apply] using H
  · rintro ⟨u,hu,H|H⟩
    · exact ((finite_param_intrinsic (u 0)).comp 0 hu.contDiffAt.contMDiffAt).congr_of_eventuallyEq H
    · exact ((inverse_param_intrinsic (u 0)).comp 0 hu.contDiffAt.contMDiffAt).congr_of_eventuallyEq H

/-- Holomorphy across every affine pole and infinity of the original sphere
map. No Euclidean coordinate domain has been silently identified with all of
the Riemann sphere. -/
theorem sphere_rational_intrinsic (n:ℕ) (P Q:ℂ[X]) (hP:P.natDegree≤n) (hQ:Q.natDegree≤n)
    (hno:∀ z:ℂ,P.eval z≠0 ∨ Q.eval z≠0) (htop:P.coeff n≠0 ∨ Q.coeff n≠0) :
    ContMDiff 𝓘(ℂ) 𝓘(ℂ) ω (sphereRational n P Q) := by
  intro z
  let F:=sphereRational n P Q
  have H := (intrinsic_iff_spherical_lift _).mpr (rational_on_spherical_lift n P Q hP hQ hno htop (sphereSource_hol z))
  cases z using OnePoint.rec with
  | infty=>
    have m:(∞:OnePoint ℂ)∈sphereChartInfty.source:=by rw [sphereChartInfty_source];exact OnePoint.infty_ne_coe 0
    have c0:sphereChartInfty (∞:OnePoint ℂ)=0:=by rw [sphereChartInfty_apply,inversionGL_smul_infty,sphereChartFinite_coe]
    have h:ContMDiffAt 𝓘(ℂ) 𝓘(ℂ) ω (F ∘ inverseParameter) (sphereChartInfty (∞:OnePoint ℂ)):=c0 ▸ H
    have T:=h.comp (∞:OnePoint ℂ) (contMDiffAt_of_mem_maximalAtlas (I:=𝓘(ℂ)) (n:=ω) inverseChart_max m)
    apply T.congr_of_eventuallyEq
    filter_upwards [sphereChartInfty.open_source.mem_nhds m] with u hu
    change F u=F (inverseParameter (sphereChartInfty u))
    rw [←inverse_chart_param,sphereChartInfty.left_inv hu]
  | coe w=>
    let L:=fun p:OnePoint ℂ=>sphereChartFinite p-w
    have m:(w:OnePoint ℂ)∈sphereChartFinite.source:=by rw [sphereChartFinite_source];exact OnePoint.coe_ne_infty w
    have L0:L w=0:=by simp [L]
    have h:ContMDiffAt 𝓘(ℂ) 𝓘(ℂ) ω (F ∘ sphereSource (w:OnePoint ℂ)) (L w):=L0 ▸ H
    have la : ContMDiffAt 𝓘(ℂ) 𝓘(ℂ) ω L (w:OnePoint ℂ) := by
      have lin : ContDiff ℂ ω (fun u:ℂ=>u-w) := contDiff_id.sub contDiff_const
      exact lin.contMDiff.contMDiffAt.comp _ (contMDiffAt_of_mem_maximalAtlas (I:=𝓘(ℂ)) (n:=ω) finiteChart_max m)
    apply (h.comp (w:OnePoint ℂ) la).congr_of_eventuallyEq
    filter_upwards [sphereChartFinite.open_source.mem_nhds m] with u hu
    change F u=F ((sphereChartFinite u-w+w:ℂ):OnePoint ℂ)
    rw [sub_add_cancel,← sphereChartFinite_symm_apply,sphereChartFinite.left_inv hu]

#print axioms intrinsic_iff_spherical_lift
#print axioms sphere_rational_intrinsic
end
end KiwiLean.R405
