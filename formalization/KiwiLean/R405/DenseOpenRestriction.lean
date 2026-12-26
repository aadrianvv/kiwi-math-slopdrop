import Mathlib.Topology.Separation.Hausdorff
import Mathlib.Topology.Compactification.OnePoint.Basic
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic

/-! # A one-to-one open component of a folded global map omits an entire open disk
The argument uses no Julia-set nonemptiness, Picard theorem, topological
dimension, or dynamical classification. Both sheets at any double point
map two disjoint open sets onto a common open set.
-/
namespace KiwiLean.R405
open Set Filter Function Topology Metric
open scoped OnePoint

theorem injective_of_dense_open_restriction {X Y:Type*} [TopologicalSpace X] [T2Space X]
    [TopologicalSpace Y] (f:X→Y) (c:Continuous f) (op:IsOpenMap f) {V:Set X}
    (ov:IsOpen V) (den:Dense V) (inj:InjOn f V) : Injective f := by
  intro x y he
  by_contra ne
  obtain ⟨U,W,oU,oW,xU,yW,apart⟩:=t2_separation ne
  have meet: (U ∩ f ⁻¹' (f '' W)).Nonempty:=⟨x,xU,y,yW,he.symm⟩
  obtain ⟨u,vu,uu,w,ww,ew⟩:=den.exists_mem_open (oU.inter ((op W oW).preimage c)) meet
  let S:=f '' (U∩V)
  have so:IsOpen S:=op _ (oU.inter ov)
  have vv: (W∩f ⁻¹' S).Nonempty:=⟨w,ww,u,⟨uu,vu⟩,ew.symm⟩
  obtain ⟨v,vv,wv,s,⟨su,sv⟩,es⟩:=den.exists_mem_open (oW.inter (so.preimage c)) vv
  exact Set.disjoint_left.mp apart su ((inj sv vv es).symm ▸ wv)

theorem nondense_sphere_omits_disk {U:Set (OnePoint ℂ)} (notDense:¬Dense U) :
    ∃a:ℂ,∃r:ℝ,0<r ∧ ∀z∈ball a r,(z:OnePoint ℂ)∉closure U := by
  have miss:∃y:OnePoint ℂ,y∉closure U:=by simpa only [Dense,not_forall] using notDense
  obtain ⟨y,hy⟩:=miss
  obtain ⟨a,ha⟩:=OnePoint.denseRange_coe.exists_mem_open isClosed_closure.isOpen_compl
    (show (closure U)ᶜ.Nonempty from ⟨y,hy⟩)
  obtain ⟨r,hr,inO⟩:=Metric.mem_nhds_iff.mp
    ((isClosed_closure.isOpen_compl.preimage OnePoint.continuous_coe).mem_nhds ha)
  exact ⟨a,r,hr,inO⟩

theorem injective_component_misses_disk (f:OnePoint ℂ→OnePoint ℂ) (c:Continuous f) (op:IsOpenMap f)
    (non:¬Injective f) {V:Set (OnePoint ℂ)} (o:IsOpen V) (inj:InjOn f V) :
    ∃a:ℂ,∃r:ℝ,0<r ∧ ∀z∈ball a r,(z:OnePoint ℂ)∉closure V :=
  nondense_sphere_omits_disk fun d=>non (injective_of_dense_open_restriction f c op o d inj)

#print axioms injective_of_dense_open_restriction
#print axioms injective_component_misses_disk
end KiwiLean.R405
