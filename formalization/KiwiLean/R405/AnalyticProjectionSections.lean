import KiwiLean.R405.PrescribedCoverBiholomorph
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace

/-! # Holomorphic descent along actual locally biholomorphic projections
A quotient coordinate is a biholomorphism, and not only a continuous chart,
when it intertwines two surjective genuine holomorphic local projections.
The two inverses used below are genuine local sections in the maximal
atlases; no holomorphicity assumption about either descended map is needed. -/
namespace KiwiLean.R405
open Set Filter Function Topology
open scoped Manifold ContDiff
noncomputable section

def HasAnalyticSections {E X:Type*} [TopologicalSpace E] [ChartedSpace ℂ E]
    [TopologicalSpace X] [ChartedSpace ℂ X] (p:E→X) : Prop :=
  ∀x,∃s:X→E, ContMDiffAt 𝓘(ℂ) 𝓘(ℂ) ω s x ∧ (p ∘ s) =ᶠ[𝓝 x] id

theorem actual_projection_sections {E X:Type*} [TopologicalSpace E] [ChartedSpace ℂ E]
    [TopologicalSpace X] [ChartedSpace ℂ X] {p:E→X} (ps:Surjective p) (chart:ProjectionChartReads p) :
    HasAnalyticSections p := by
  intro x
  obtain ⟨u,rfl⟩:=ps x
  obtain ⟨e,he,d,hd,hu,hv,mp,r⟩:=chart u
  have ht:d (p u)∈e.target:=(r u hu) ▸ e.map_source hu
  have di:=contMDiffAt_of_mem_maximalAtlas (I:=𝓘(ℂ)) (n:=ω) hd hv
  have ei:=contMDiffAt_symm_of_mem_maximalAtlas (I:=𝓘(ℂ)) (n:=ω) he ht
  refine ⟨e.symm ∘ d,ei.comp _ di,?_⟩
  filter_upwards [d.open_source.mem_nhds hv,di.continuousAt.eventually (e.open_target.mem_nhds ht)] with y hy hey
  change p (e.symm (d y))=y
  apply d.injOn (mp (e.map_target hey)) hy
  rw [r _ (e.map_target hey),e.right_inv hey]

theorem analytic_section_descent {E X Y:Type*} [TopologicalSpace E] [ChartedSpace ℂ E]
    [TopologicalSpace X] [ChartedSpace ℂ X] [TopologicalSpace Y] [ChartedSpace ℂ Y]
    {p:E→X} (sections:HasAnalyticSections p) (f:X→Y) (h:ContMDiff 𝓘(ℂ) 𝓘(ℂ) ω (f∘p)) :
    ContMDiff 𝓘(ℂ) 𝓘(ℂ) ω f := by
  intro x
  obtain ⟨s,hs,eq⟩:=sections x
  apply ((h (s x)).comp x hs).congr_of_eventuallyEq
  exact eq.mono (fun _ hx=>(congrArg f hx).symm)

/-- Promote the *same* prescribed topological quotient chart and inverse
to analytic maps. -/
theorem analytic_equiv_of_two_projections {E X Y:Type*} [TopologicalSpace E] [ChartedSpace ℂ E]
    [TopologicalSpace X] [ChartedSpace ℂ X] [TopologicalSpace Y] [ChartedSpace ℂ Y]
    {p:E→X} {q:E→Y} (pa:ContMDiff 𝓘(ℂ) 𝓘(ℂ) ω p) (ps:HasAnalyticSections p)
    (qa:ContMDiff 𝓘(ℂ) 𝓘(ℂ) ω q) (qs:HasAnalyticSections q)
    (e:X≃ₜY) (read:∀z,e (p z)=q z) : ∃F:X ≃ₘ^ω⟮𝓘(ℂ), 𝓘(ℂ)⟯ Y,∀x,F x=e x := by
  have front:(e:X→Y) ∘ p=q:=funext read
  have back:(e.symm:Y→X) ∘ q=p:=funext fun z=>by
    change e.symm (q z)=p z;rw [←read,e.symm_apply_apply]
  exact ⟨{e.toEquiv with
    contMDiff_toFun:=analytic_section_descent ps e (front.symm ▸ qa)
    contMDiff_invFun:=analytic_section_descent qs e.symm (back.symm ▸ pa)},fun _=>rfl⟩

#print axioms actual_projection_sections
#print axioms analytic_equiv_of_two_projections
end
end KiwiLean.R405
