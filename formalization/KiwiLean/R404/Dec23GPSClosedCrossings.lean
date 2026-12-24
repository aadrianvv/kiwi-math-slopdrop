import Mathlib.Topology.Sets.VietorisTopology
import Mathlib.Topology.Maps.Proper.Basic
import Mathlib.Topology.Separation.Regular
import Mathlib.Topology.Connected.Clopen
import Mathlib.Tactic

/-! Compact-witness stability: in a compact Hausdorff ambient space the
three moving compact tests (quad rectangle and its two marked sides) have
a closed crossing set for a fixed closed colored region. This is literal
compact connected crossing, not a surrogate path connectedness test.
One may compactify the plane first; finite rectangles exclude infinity. -/
noncomputable section
open Set TopologicalSpace
namespace KiwiLean.R404.GPSClosedCrossing

variable {Y : Type*} [TopologicalSpace Y] [T2Space Y] [CompactSpace Y]

omit [CompactSpace Y] in
theorem closed_inclusion : IsClosed {k : Compacts Y × Compacts Y | (k.1 : Set Y) ⊆ k.2} := by
  apply isOpen_compl_iff.mp
  rw [isOpen_iff_forall_mem_open]
  rintro ⟨A,B⟩ h
  obtain ⟨x,hx,notB⟩ := Set.not_subset.mp h
  obtain ⟨U,V,hU,hV,hxU,hBV,dis⟩ := SeparatedNhds.of_isCompact_isCompact
    (isCompact_singleton (x:=x)) B.isCompact (show Disjoint ({x}:Set Y) B by simpa using notB)
  refine ⟨{K : Compacts Y | ((K:Set Y) ∩ U).Nonempty} ×ˢ {K : Compacts Y | (K:Set Y) ⊆ V},
    ?_,(Compacts.isOpen_inter_nonempty_of_isOpen hU).prod (Compacts.isOpen_subsets_of_isOpen hV),
    ⟨x,hx,hxU (mem_singleton x)⟩,hBV⟩
  rintro ⟨a,b⟩ ⟨⟨z,hza,hzu⟩,hb⟩ sub
  exact Set.disjoint_left.mp dis hzu (hb (sub hza))

omit [CompactSpace Y] in
theorem closed_meeting : IsClosed {k : Compacts Y × Compacts Y | ((k.1:Set Y) ∩ k.2).Nonempty} := by
  simpa only [← Set.not_disjoint_iff_nonempty_inter,Set.compl_ofPred] using
    (Compacts.isOpen_setOfPred_disjoint_coe (α:=Y)).isClosed_compl

theorem closed_connected_compacts : IsClosed {K : Compacts Y | IsPreconnected (K:Set Y)} := by
  apply isOpen_compl_iff.mp
  rw [isOpen_iff_forall_mem_open]
  intro K h
  change ¬ IsPreconnected (K:Set Y) at h
  rw [isPreconnected_iff_subset_of_fully_disjoint_closed K.isCompact.isClosed] at h
  push Not at h
  obtain ⟨u,v,cu,cv,cover,sep,nu,nv⟩ := h
  obtain ⟨U,V,ou,ov,uU,vV,UV⟩ := normal_separation cu cv sep
  let region := {L : Compacts Y | (L:Set Y) ⊆ U ∪ V} ∩
    {L : Compacts Y | ((L:Set Y) ∩ U).Nonempty} ∩ {L : Compacts Y | ((L:Set Y) ∩ V).Nonempty}
  refine ⟨region,?_,((Compacts.isOpen_subsets_of_isOpen (ou.union ov)).inter
    (Compacts.isOpen_inter_nonempty_of_isOpen ou)).inter (Compacts.isOpen_inter_nonempty_of_isOpen ov),?_⟩
  · intro L hh conn
    obtain ⟨z,_,uz,vz⟩ := conn U V ou ov hh.1.1 hh.1.2 hh.2
    exact Set.disjoint_left.mp UV uz vz
  · obtain ⟨x,hx,nxu⟩ := Set.not_subset.mp nu
    obtain ⟨y,hy,nyv⟩ := Set.not_subset.mp nv
    exact ⟨⟨cover.trans (Set.union_subset_union uU vV),⟨y,hy,uU ((cover hy).resolve_right nyv)⟩⟩,
      x,hx,vV ((cover hx).resolve_left nxu)⟩

abbrev Test (Y : Type*) [TopologicalSpace Y] := Compacts Y × Compacts Y × Compacts Y

def crossed (V : Set Y) (q : Test Y) : Prop :=
  ∃ K : Compacts Y, IsPreconnected (K:Set Y) ∧ (K:Set Y) ⊆ V ∧ (K:Set Y) ⊆ q.1 ∧
    ((K:Set Y) ∩ q.2.1).Nonempty ∧ ((K:Set Y) ∩ q.2.2).Nonempty

theorem closed_crossed {V : Set Y} (cv : IsClosed V) : IsClosed {q : Test Y | crossed V q} := by
  let W := {p : Test Y × Compacts Y | IsPreconnected (p.2:Set Y) ∧ (p.2:Set Y) ⊆ V ∧
    (p.2:Set Y) ⊆ p.1.1 ∧ ((p.2:Set Y) ∩ p.1.2.1).Nonempty ∧ ((p.2:Set Y) ∩ p.1.2.2).Nonempty}
  have cw : IsClosed W := (closed_connected_compacts.preimage continuous_snd).inter
    (((Compacts.isClosed_subsets_of_isClosed cv).preimage continuous_snd).inter
      ((closed_inclusion.preimage (continuous_snd.prodMk (continuous_fst.comp continuous_fst))).inter
        ((closed_meeting.preimage (continuous_snd.prodMk (by fun_prop))).inter
          (closed_meeting.preimage (continuous_snd.prodMk (by fun_prop))))))
  have E : {q : Test Y | crossed V q} = Prod.fst '' W := by
    ext q
    exact ⟨fun ⟨K,h⟩ => ⟨⟨q,K⟩,h,rfl⟩,fun ⟨⟨_,K⟩,h,rfl⟩ => ⟨K,h⟩⟩
  rw [E]
  exact isClosedMap_fst_of_compactSpace _ cw

#print axioms closed_connected_compacts
#print axioms closed_crossed
end KiwiLean.R404.GPSClosedCrossing
