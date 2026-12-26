import Mathlib.Topology.Sets.VietorisTopology
import Mathlib.Topology.Connected.Clopen
import Mathlib.Topology.MetricSpace.HausdorffDistance
import Mathlib.Topology.Separation.Regular

/-! Continuum structure is not an extra premise on the limiting cluster
list: the collection of preconnected compact sets is closed in the
literal Vietoris/Hausdorff topology, including at the mesh limit. -/
noncomputable section
namespace KiwiLean.R404.OrdinaryListLimit
open Set TopologicalSpace Topology

theorem closed_preconnected_cloud {Y:Type*} [TopologicalSpace Y] [T2Space Y] [NormalSpace Y] :
    IsClosed {K:NonemptyCompacts Y | IsPreconnected (K:Set Y)} := by
  apply isOpen_compl_iff.mp
  apply isOpen_iff_mem_nhds.mpr
  intro K hK
  change ¬ IsPreconnected (K:Set Y) at hK
  rw [isPreconnected_iff_subset_of_fully_disjoint_closed K.isCompact.isClosed] at hK
  push Not at hK
  obtain ⟨A,B,a,b,cov,dis,x,nx⟩:=hK
  obtain ⟨U,V,u,v,au,bv,uv⟩:=normal_separation a b dis
  have lu : ((K:Set Y) ∩ U).Nonempty := by
    obtain ⟨p,hp,pb⟩:=Set.not_subset.mp nx
    exact ⟨p,hp,au ((cov hp).resolve_right pb)⟩
  have lv : ((K:Set Y) ∩ V).Nonempty := by
    obtain ⟨p,hp,pa⟩:=Set.not_subset.mp x
    exact ⟨p,hp,bv ((cov hp).resolve_left pa)⟩
  have contain : (K:Set Y)⊆U∪V := cov.trans (union_subset_union au bv)
  have hc := (NonemptyCompacts.isOpen_subsets_of_isOpen (u.union v)).mem_nhds contain
  have hu := (NonemptyCompacts.isOpen_inter_nonempty_of_isOpen u).mem_nhds lu
  have hv := (NonemptyCompacts.isOpen_inter_nonempty_of_isOpen v).mem_nhds lv
  filter_upwards [hc,hu,hv] with F inside fu fv
  change ¬ IsPreconnected (F:Set Y)
  intro pr
  obtain ⟨p,_,pu,pv⟩:=pr U V u v inside fu fv
  exact Set.disjoint_left.mp uv pu pv

#print axioms closed_preconnected_cloud
end KiwiLean.R404.OrdinaryListLimit
end

