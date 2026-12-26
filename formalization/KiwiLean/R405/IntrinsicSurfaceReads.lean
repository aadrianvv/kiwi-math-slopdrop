import KiwiLean.R405.TrueFatouAutomorphism
import Mathlib.Geometry.Manifold.ContMDiff.Atlas
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic

/-! # The Fatou compactness theorem really gives holomorphic maps of Riemann surfaces
The neighborhood readers used in the compact-open proof can be chosen from the
actual Mathlib atlas, without assuming independent chart data or separate
analyticity of the iterates. We prove both directions of the equivalence.
-/
namespace KiwiLean.R405.DynamicsCertificate
open Set Filter Function Metric Topology Complex
open scoped Manifold ContDiff
noncomputable section

variable {X Y:Type*} [TopologicalSpace X] [TopologicalSpace Y] [ChartedSpace ℂ X] [ChartedSpace ℂ Y]

theorem exists_chart_radius (x:X) : ∃ r:ℝ,0<r ∧ ball ((chartAt ℂ x) x) r ⊆ (chartAt ℂ x).target :=
  Metric.mem_nhds_iff.mp ((chartAt ℂ x).open_target.mem_nhds ((chartAt ℂ x).map_source (mem_chart_source _ _)))

def chartRadius (x:X) := (exists_chart_radius x).choose
theorem chartRadius_pos (x:X) : 0<chartRadius x := (exists_chart_radius x).choose_spec.1
theorem chartRadius_ball (x:X) : ball ((chartAt ℂ x) x) (chartRadius x) ⊆ (chartAt ℂ x).target :=
  (exists_chart_radius x).choose_spec.2

def chartAffine (x:X) (t:ℂ) : ℂ := chartAt ℂ x x + (chartRadius x:ℂ)*t
theorem chartAffine_zero (x:X) : chartAffine x 0=chartAt ℂ x x := by simp [chartAffine]
theorem chartAffine_mem (x:X) {t:ℂ} (ht:t∈ball (0:ℂ) 1) :
    chartAffine x t ∈ (chartAt ℂ x).target := by
  apply chartRadius_ball x
  rw [mem_ball,dist_eq_norm]
  have hnorm := mem_ball_zero_iff.mp ht
  simp only [chartAffine,add_sub_cancel_left,norm_mul,Complex.norm_real,Real.norm_eq_abs,
    abs_of_pos (chartRadius_pos x)]
  nlinarith [mul_lt_mul_of_pos_left hnorm (chartRadius_pos x)]
theorem chartAffine_map (x:X) : Filter.map (chartAffine x) (𝓝 0)=𝓝 (chartAt ℂ x x) := by
  let e : ℂ≃ₜℂ := (Homeomorph.mulLeft₀ (chartRadius x:ℂ)
    (Complex.ofReal_ne_zero.mpr (chartRadius_pos x).ne')).trans (Homeomorph.addLeft (chartAt ℂ x x))
  have H := e.map_nhds_eq (0:ℂ)
  change Filter.map (chartAffine x) (𝓝 0)=𝓝 (chartAffine x 0) at H
  simpa only [chartAffine_zero] using H

def manifoldSources (X:Type*) [TopologicalSpace X] [ChartedSpace ℂ X] : ComplexSources X where
  read x := (chartAt ℂ x).symm ∘ chartAffine x
  center x := by simp only [Function.comp_apply,chartAffine_zero];exact (chartAt ℂ x).left_inv (mem_chart_source _ _)
  ontoGerm x := by rw [← Filter.map_map,chartAffine_map,(chartAt ℂ x).symm_map_nhds_eq (mem_chart_source _ _)]
  cont x := (chartAt ℂ x).continuousOn_symm.comp (by unfold chartAffine; fun_prop) (fun _ hz => chartAffine_mem x hz)

def manifoldTargets (Y:Type*) [TopologicalSpace Y] [ChartedSpace ℂ Y] : ComplexTargets Y where
  patch y := (chartAt ℂ y).source
  center y := mem_chart_source ℂ y
  opens y := (chartAt ℂ y).open_source
  read y := chartAt ℂ y
  cont y := (chartAt ℂ y).continuousOn
  inj y := (chartAt ℂ y).injOn

variable [IsManifold 𝓘(ℂ) ω X] [IsManifold 𝓘(ℂ) ω Y]

theorem manifold_holomorphic_reads {f:X→Y} (hf:ContMDiff 𝓘(ℂ) 𝓘(ℂ) ω f) :
    HolomorphicReads (manifoldSources X) (manifoldTargets Y) f := by
  intro x y t ht hit
  have ha : ContMDiffAt 𝓘(ℂ) 𝓘(ℂ) ω (chartAffine x) t := by
    apply ContDiffAt.contMDiffAt
    unfold chartAffine
    fun_prop
  have hd := (contMDiffAt_symm_of_mem_maximalAtlas (I:=𝓘(ℂ)) (n:=ω) (IsManifold.chart_mem_maximalAtlas x)
    (chartAffine_mem x ht)).comp t ha
  have hh := (contMDiffAt_of_mem_maximalAtlas (I:=𝓘(ℂ)) (n:=ω) (IsManifold.chart_mem_maximalAtlas y) hit).comp t
    ((hf.contMDiffAt (x:=(manifoldSources X).read x t)).comp t hd)
  exact hh.contDiffAt.analyticAt

/-- An intrinsic analytic inverse, not just analyticity of selected scalar
readings. Only continuity is assumed in the converse. -/
theorem manifold_reads_genuine {f:X→Y} (hc:Continuous f)
    (hf:HolomorphicReads (manifoldSources X) (manifoldTargets Y) f) :
    ContMDiff 𝓘(ℂ) 𝓘(ℂ) ω f := by
  intro x
  let e := chartAt ℂ x
  let h := chartAt ℂ (f x)
  let a := (chartRadius x:ℂ)
  have han : a≠0 := Complex.ofReal_ne_zero.mpr (chartRadius_pos x).ne'
  let u := fun z:ℂ => (z-e x)/a
  have hu : u (e x)=0 := by simp [u]
  have hz : (manifoldSources X).read x 0=x := (manifoldSources X).center x
  have at0 := hf x (f x) 0 (mem_ball_self zero_lt_one) (by rw [hz]; exact mem_chart_source _ _)
  let L : ℂ→ℂ := h ∘ f ∘ e.symm
  have eL : AnalyticAt ℂ L (e x) := by
    have huA : AnalyticAt ℂ u (e x) := (analyticAt_id.fun_sub analyticAt_const).fun_div analyticAt_const han
    have hub := (show AnalyticAt ℂ (h ∘ f ∘ (e.symm ∘ chartAffine x)) (u (e x)) from hu ▸ at0).comp huA
    apply hub.congr
    filter_upwards with z
    change h (f (e.symm (e x+a*((z-e x)/a)))) = h (f (e.symm z))
    have H : e x+a*((z-e x)/a)=z := by field_simp [han]; ring
    rw [H]
  have he := contMDiffAt_of_mem_maximalAtlas (I:=𝓘(ℂ)) (n:=ω) (IsManifold.chart_mem_maximalAtlas x)
    (mem_chart_source ℂ x)
  have h1 := (eL.contDiffAt.contMDiffAt).comp x he
  have Hx : L (e x)=h (f x) := by change h (f (e.symm (e x)))=h (f x);rw [e.left_inv (mem_chart_source _ _)]
  have htar : L (e x)∈h.target := Hx ▸ h.map_source (mem_chart_source _ _)
  have h2 := (contMDiffAt_symm_of_mem_maximalAtlas (I:=𝓘(ℂ)) (n:=ω) (IsManifold.chart_mem_maximalAtlas (f x)) htar).comp x h1
  apply h2.congr_of_eventuallyEq
  filter_upwards [e.open_source.mem_nhds (mem_chart_source ℂ x),
    hc.continuousAt.eventually (h.open_source.mem_nhds (mem_chart_source ℂ (f x)))] with w hw hf'
  change f w=h.symm (h (f (e.symm (e w))))
  rw [e.left_inv hw,h.left_inv hf']

theorem manifold_reads_iff {f:X→Y} (hc:Continuous f) :
    HolomorphicReads (manifoldSources X) (manifoldTargets Y) f ↔ ContMDiff 𝓘(ℂ) 𝓘(ℂ) ω f :=
  ⟨manifold_reads_genuine hc,manifold_holomorphic_reads⟩

#print axioms manifold_reads_iff
end
end KiwiLean.R405.DynamicsCertificate
