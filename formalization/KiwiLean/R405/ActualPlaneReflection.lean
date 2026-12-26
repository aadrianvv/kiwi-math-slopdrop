import KiwiLean.R405.ActualPlaneDeck
import KiwiLean.R405.IntrinsicStageReflection

/-! # The real structure lifts *antiholomorphically* to the genuine plane cover
In a local complex chart the reflected read of a holomorphic plane map is a
Schwarz mirror. This checks the sign and removes the last analytic assumption
in the real-affine involution on a plane cover of the germ surface. -/
namespace KiwiLean.R405
open Set Filter Function Topology Complex ParabolicCertificate
open scoped Manifold ContDiff ComplexConjugate
noncomputable section

theorem holomorphic_anti_read_with_conjugate {Y:Type*} [TopologicalSpace Y] [ChartedSpace ℂ Y]
    [IsManifold 𝓘(ℂ) ω Y] {p:ℂ→Y} (hp:ContMDiff 𝓘(ℂ) 𝓘(ℂ) ω p)
    {j:Y→Y} (cj:Continuous j) (hj:OriginalAntiholomorphic j) :
    ContMDiff 𝓘(ℂ) 𝓘(ℂ) ω (fun w:ℂ=>j (p (conj w))) := by
  intro z
  let x:=p (conj z)
  let e:=chartAt ℂ x
  let d:=chartAt ℂ (j x)
  let L:=conj ∘ d ∘ j ∘ e.symm
  have hL:AnalyticAt ℂ L (e x):=hj x
  have he:=contMDiffAt_of_mem_maximalAtlas (I:=𝓘(ℂ)) (n:=ω) (IsManifold.chart_mem_maximalAtlas x)
    (mem_chart_source ℂ x)
  have H:AnalyticAt ℂ (L ∘ (e ∘ p)) (conj z):=
    hL.comp (f:=e ∘ p) (he.comp (conj z) (hp (conj z))).contDiffAt.analyticAt
  have M:AnalyticAt ℂ (mirror (L ∘ (e ∘ p))) z:= by
    simpa only [conj_conj] using analytic_mirror H
  let F:=fun w:ℂ=>j (p (conj w))
  have C:Continuous F:=cj.comp (hp.continuous.comp continuous_conj)
  have read:AnalyticAt ℂ (d ∘ F) z := by
    apply M.congr
    filter_upwards [(hp.continuous.comp continuous_conj).continuousAt.eventually
      (e.open_source.mem_nhds (mem_chart_source ℂ x))] with w hw
    change conj (conj (d (j (e.symm (e (p (conj w)))))))=d (j (p (conj w)))
    change p (conj w)∈e.source at hw
    rw [conj_conj,e.left_inv hw]
  have hw:F z∈d.source:=mem_chart_source ℂ (j x)
  have di:=contMDiffAt_symm_of_mem_maximalAtlas (I:=𝓘(ℂ)) (n:=ω) (IsManifold.chart_mem_maximalAtlas (j x)) (d.map_source hw)
  apply (di.comp z read.contDiffAt.contMDiffAt).congr_of_eventuallyEq
  filter_upwards [C.continuousAt.eventually (d.open_source.mem_nhds hw)] with w hw'
  exact (d.left_inv hw').symm

theorem actual_plane_real_affine_lift {Y:Type*} [TopologicalSpace Y] [ChartedSpace ℂ Y]
    [IsManifold 𝓘(ℂ) ω Y] {p:ℂ→Y} (hp:IsCoveringMap p) (chart:ProjectionChartReads p)
    {j:Y→Y} (cj:Continuous j) (hi:Involutive j) (hj:OriginalAntiholomorphic j)
    (o:ℂ) (fix:j (p o)=p o) :
    ∃(J:ℂ→ℂ) (a b:ℂ),Continuous J ∧ Involutive J ∧ J o=o ∧
      (∀z,p (J z)=j (p z)) ∧ ∀z,J z=a*conj z+b := by
  obtain ⟨J,cJ,ji,Jo,jp⟩:=actual_involution_lift hp cj hi o fix
  have H:ContMDiff 𝓘(ℂ) 𝓘(ℂ) ω (p ∘ (fun w:ℂ=>J (conj w))) := by
    have eq:p ∘ (fun w:ℂ=>J (conj w))=(fun w:ℂ=>j (p (conj w))):=funext fun w=>jp _
    rw [eq]
    exact holomorphic_anti_read_with_conjugate (projection_genuinely_holomorphic chart) cj hj
  have L:=continuous_lift_is_holomorphic chart (cJ.comp continuous_conj) H
  have A:∀z:ℂ,AnalyticAt ℂ (fun w=>conj (J w)) z := by
    intro z
    have m:=analytic_mirror ((L (conj z)).contDiffAt.analyticAt)
    simpa only [mirror,Function.comp_def,conj_conj] using m
  obtain ⟨a,b,eq⟩:=plane_anti_involution_affine ji A
  exact ⟨J,a,b,cJ,ji,Jo,jp,eq⟩

#print axioms holomorphic_anti_read_with_conjugate
#print axioms actual_plane_real_affine_lift
end
end KiwiLean.R405
