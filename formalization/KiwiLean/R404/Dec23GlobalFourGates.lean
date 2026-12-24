import KiwiLean.R404.Dec23DefectScaleSplit
/-! Global ends of the original four-ray event survive at a local
pivotal site. This is safe even if the original pivotal bit was false:
all witnesses used below omit that site's color. -/
noncomputable section
namespace KiwiLean.R404.Triangular.ArmMenger
open Set Function Pivotal RectPivotal GPSLocal
open scoped Classical

theorem inner_gate {c y:Site}{T u:ℕ}{w:Config}(yes:FourBox (update w y true) c T)
    (u1:1≤u)(small:u<T)(dist:u<latticeDist c y):FourBox w c u:=by
  obtain ⟨W⟩:=yes
  have cut(i:Fin 2⊕Fin 2):∃b,latticeDist c b=u ∧ Walk (W.region i∩boxAround c u) (W.source i) b:=by
    apply walk_first_hit_radius_prefix (W.walk i)
    · exact (show latticeDist c (W.source i)≤1 from W.starts i).trans u1
    · intro h
      have hh:latticeDist c (W.target i)≤u:=h
      rw [W.ends] at hh
      omega
  choose b far path using cut
  refine ⟨⟨fun i=>W.region i∩boxAround c u,W.source,b,?_,?_,W.starts,far,path⟩⟩
  · intro i j ne;exact (W.disjoint ne).mono inter_subset_left inter_subset_left
  · have eq {z:Site}(h:z∈boxAround c u):z≠y:=by intro e;rw [e] at h;exact dist.not_ge h
    rintro (i|i) z hz
    · exact ⟨by simpa only [pivotalColors,Sum.elim_inl,openSites,mem_ofPred_eq,Function.update_of_ne (eq hz.2)] using (W.colored (Sum.inl i) hz.1).1,hz.2⟩
    · exact ⟨by simpa only [pivotalColors,Sum.elim_inr,mem_ofPred_eq,Function.update_of_ne (eq hz.2)] using (W.colored (Sum.inr i) hz.1).1,hz.2⟩

theorem outer_gate {c y:Site}{T s:ℕ}{w:Config}(yes:FourBox (update w y true) c T)
    (s2:2≤s)(small:s≤T)(dist:latticeDist c y<s):shellArms 2 w c s T:=by
  obtain ⟨W⟩:=yes
  let Q:=recut W (by omega:1<s) small
  refine ⟨{Q with colored:=?_}⟩
  have eq {z:Site}(out:z∉boxAround c (s-1)):z≠y:=by intro e;apply out;rw [e];change latticeDist c y≤s-1;omega
  rintro (i|i) z hz
  · have h:=Q.colored (Sum.inl i) hz
    exact ⟨⟨by simpa only [pivotalColors,Sum.elim_inl,openSites,mem_ofPred_eq,Function.update_of_ne (eq h.1.2)] using h.1.1,h.1.2⟩,h.2⟩
  · have h:=Q.colored (Sum.inr i) hz
    exact ⟨⟨by simpa only [pivotalColors,Sum.elim_inr,mem_ofPred_eq,Function.update_of_ne (eq h.1.2)] using h.1.1,h.1.2⟩,h.2⟩

#print axioms inner_gate
#print axioms outer_gate
end KiwiLean.R404.Triangular.ArmMenger