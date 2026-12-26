import Mathlib.Geometry.Manifold.ContMDiff.Atlas
import Mathlib.Geometry.Manifold.MFDeriv.NormedSpace
import Mathlib.Topology.Algebra.Support
/-! Transplant an actual compact Euclidean obstacle test into the original
manifold chart, extending it by zero. The chart and its inverse are never
treated as globally continuous functions. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.S0003
open Bundle Set Metric Filter Manifold
open scoped Bundle ContDiff Topology Manifold
variable {E H M:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
    {I:ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]

def chartTrial (I:ModelWithCorners ℝ E H) (o:M) (F:E→ℝ):M→ℝ:=
  ((extChartAt I o).source).indicator (F ∘ (extChartAt I o))

theorem chartTrial_near (o:M) (F:E→ℝ) {p:M} (hp:p∈(extChartAt I o).source):
    chartTrial I o F =ᶠ[𝓝 p] F ∘ (extChartAt I o):=by
  filter_upwards [(isOpen_extChartAt_source (I:=I) o).mem_nhds hp] with x hx
  exact indicator_of_mem hx _

theorem chartTrial_vanishes (o:M) (F:E→ℝ) {C:Set E}
    (outside:∀x∉C,F x=0) {p:M} (np:p∉(extChartAt I o).symm '' C):chartTrial I o F p=0:=by
  let e:=extChartAt I o
  by_cases hp:p∈e.source
  · have no:e p∉C:=fun h=>np ⟨e p,h,e.left_inv hp⟩
    exact (chartTrial_near o F hp).self_of_nhds.trans (outside _ no)
  · exact indicator_of_notMem hp _

theorem chartTrial_continuous [T2Space M] (o:M) {F:E→ℝ} (fc:Continuous F) {C:Set E}
    (cc:IsCompact C) (ct:C⊆(extChartAt I o).target) (outside:∀x∉C,F x=0):
    Continuous (chartTrial I o F):=by
  let e:=extChartAt I o
  have K:IsCompact (e.symm '' C):=cc.image_of_continuousOn ((continuousOn_extChartAt_symm o).mono ct)
  apply continuous_iff_continuousAt.mpr
  intro p
  by_cases hs:p∈e.source
  · exact (fc.continuousAt.comp (continuousAt_extChartAt' hs)).congr
      (chartTrial_near o F hs).symm
  · have np:p∉e.symm '' C:=by rintro ⟨x,hx,rfl⟩;exact hs (e.map_target (ct hx))
    apply continuousAt_const.congr
    filter_upwards [K.isClosed.isOpen_compl.mem_nhds np] with x hx
    exact (chartTrial_vanishes o F outside hx).symm

theorem chartTrial_smooth [T2Space M] [IsManifold I 1 M] (o:M) {F:E→ℝ} (fc:ContDiff ℝ 1 F)
    {C:Set E} (cc:IsCompact C) (ct:C⊆(extChartAt I o).target) (outside:∀x∉C,F x=0):
    ContMDiff I 𝓘(ℝ,ℝ) 1 (chartTrial I o F):=by
  let e:=extChartAt I o
  have K:IsCompact (e.symm '' C):=cc.image_of_continuousOn ((continuousOn_extChartAt_symm o).mono ct)
  intro p
  by_cases hs:p∈e.source
  · have m:ContMDiffAt I 𝓘(ℝ,E) 1 e p:=contMDiffAt_extChartAt' (by rwa [←extChartAt_source I o])
    exact ((contMDiffAt_iff_contDiffAt.mpr fc.contDiffAt).comp p m).congr_of_eventuallyEq (chartTrial_near o F hs)
  · have np:p∉e.symm '' C:=by rintro ⟨x,hx,rfl⟩;exact hs (e.map_target (ct hx))
    apply contMDiffAt_const.congr_of_eventuallyEq
    filter_upwards [K.isClosed.isOpen_compl.mem_nhds np] with x hx
    exact chartTrial_vanishes o F outside hx

theorem chartTrial_exact (o:M) (F:E→ℝ) {x:E} (xt:x∈(extChartAt I o).target):
    chartTrial I o F ((extChartAt I o).symm x)=F x:=by
  let e:=extChartAt I o
  rw [(chartTrial_near o F (e.map_target xt)).self_of_nhds,Function.comp_apply,e.right_inv xt]

#print axioms chartTrial_smooth
#print axioms chartTrial_exact
end KiwiLean.S0003
